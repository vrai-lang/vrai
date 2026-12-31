use std::fs::File;
use std::io::{self, BufWriter, Write};
use std::os::fd::AsFd;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Args, Parser};
use serde::Serialize;
use sha2::{Digest, Sha256};
use vrai_audit::records::{Component, Name, Records};
use vrai_audit::stage::{Artifact, Checked, Failure, Inputs};
use vrai_audit::{Comparison, Inventory, compare};

#[derive(Parser)]
enum Cli {
    /// Experimental comparison only. No proof replay or axiom check.
    Audit {
        /// Externally retained SpecFreeze records.
        #[arg(long)]
        baseline: PathBuf,
        /// External JSON inventory with exact module and theorem names.
        #[arg(long)]
        inventory: PathBuf,
        /// Candidate SpecFreeze records.
        #[arg(long)]
        records: Option<PathBuf>,
        #[command(flatten)]
        staging: Staging,
        #[arg(long)]
        json: bool,
    },
}

#[derive(Args)]
struct Staging {
    /// Stage an object directory without attributing it to any revision.
    #[arg(long)]
    objects: Option<PathBuf>,
    /// Prepare sources for a clean build of this full Git commit.
    #[arg(long)]
    revision: Option<String>,
    #[arg(long)]
    repository: Option<PathBuf>,
    /// Externally retained module, import, axiom and input pins.
    #[arg(long)]
    policy: Option<PathBuf>,
    /// Reviewer-supplied SHA-256 of the policy.
    #[arg(long)]
    policy_sha256: Option<String>,
    /// Pinned toolchain archive (never unpacked by this stage).
    #[arg(long)]
    toolchain: Option<PathBuf>,
    #[arg(long)]
    extractor: Option<PathBuf>,
    /// Requested replay modules. This stage still compares the full inventory.
    modules: Vec<String>,
}

impl Staging {
    fn requested(&self) -> bool {
        self.objects.is_some()
            || self.revision.is_some()
            || self.repository.is_some()
            || self.policy.is_some()
            || self.policy_sha256.is_some()
            || self.toolchain.is_some()
            || self.extractor.is_some()
            || !self.modules.is_empty()
    }
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum Stage {
    Input,
    Pins,
    Objects,
    Sources,
    Build,
    Extraction,
    Baseline,
    Inventory,
    Candidate,
    Comparison,
    Replay,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum Status {
    Rejected,
    Incomplete,
}

#[derive(Serialize)]
struct Report {
    version: u32,
    mode: &'static str,
    status: Status,
    stage: Stage,
    reason: String,
    omissions: Vec<&'static str>,
    // External expected pin, even when the supplied file does not match.
    policy_sha256: Option<String>,
    toolchain_sha256: Option<String>,
    extractor_sha256: Option<String>,
    requested_modules: Vec<Name>,
    artifacts: Vec<Artifact>,
    #[serde(skip_serializing_if = "Option::is_none")]
    commit: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tree: Option<String>,
    baseline_sha256: Option<String>,
    inventory_sha256: Option<String>,
    records_sha256: Option<String>,
    inventory: Option<Inventory>,
    comparison: Option<Comparison>,
}

fn read(path: &Path, hash: &mut Option<String>) -> Result<Vec<u8>, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    *hash = Some(format!("{:x}", Sha256::digest(&bytes)));
    Ok(bytes)
}

fn parse(bytes: &[u8]) -> Result<Records, String> {
    Records::parse(std::str::from_utf8(bytes).map_err(|e| e.to_string())?)
}

fn required<'a, T: ?Sized>(value: Option<&'a T>, flag: &str) -> Result<&'a T, Failure> {
    value.ok_or_else(|| Failure::Missing(format!("missing {flag}")))
}

impl Report {
    fn stage(
        &mut self,
        baseline: &Path,
        inventory: &Path,
        records: Option<&Path>,
        args: &Staging,
    ) -> Result<(), Failure> {
        let revision = args.revision.is_some();
        self.mode = if revision { "revision" } else { "objects" };
        let digest = required(args.policy_sha256.as_deref(), "--policy-sha256")?;
        let inputs = Inputs {
            baseline,
            inventory,
            policy: required(args.policy.as_deref(), "--policy")?,
            digest,
            toolchain: required(args.toolchain.as_deref(), "--toolchain")?,
            extractor: required(args.extractor.as_deref(), "--extractor")?,
        };
        if !revision && args.objects.is_none() {
            return Err(Failure::Missing("missing --objects or --revision".into()));
        }
        if revision && (args.objects.is_some() || records.is_some())
            || !revision && args.repository.is_some()
        {
            return Err(Failure::Missing("cannot mix revision and object evidence".into()));
        }
        self.stage = Stage::Pins;
        self.policy_sha256 = Some(inputs.policy_pin()?.into());
        let checked = Checked::load(inputs)?;
        self.toolchain_sha256 = Some(checked.toolchain_sha256.clone());
        self.extractor_sha256 = Some(checked.extractor_sha256.clone());
        self.baseline_sha256 = Some(checked.baseline_sha256.clone());
        self.inventory_sha256 = Some(checked.inventory_sha256.clone());
        self.inventory = Some(checked.inventory().clone());
        self.omissions = vec!["isolated extraction", "fresh and targeted replay", "axiom check"];
        let mut targets = std::collections::BTreeSet::new();
        for module in &args.modules {
            let parts: Vec<_> = module.split('.').map(|s| Component::Text(s.into())).collect();
            if !targets.insert(module)
                || !checked.inventory().roots.iter().any(|r| r.module == parts)
            {
                return Err(Failure::Missing(format!("unknown or duplicate target {module}")));
            }
            self.requested_modules.push(parts);
        }
        if let Some(commit) = &args.revision {
            self.stage = Stage::Sources;
            self.omissions.insert(0, "clean isolated build");
            let repo = match args.repository.as_deref() {
                Some(path) => path,
                None => Path::new("."),
            };
            let prepared = checked.revision(repo, commit)?;
            self.commit = Some(prepared.commit().into());
            self.tree = Some(prepared.tree().into());
            self.artifacts = prepared.sources().artifacts().to_vec();
            self.stage = Stage::Build;
            self.reason = "clean sources staged only, no build or object attribution".into();
        } else {
            self.stage = Stage::Objects;
            let dir = required(args.objects.as_deref(), "--objects")?;
            let objects = checked.inspect(dir)?.copy()?;
            self.artifacts = objects.artifacts().to_vec();
            if let Some(path) = records {
                self.stage = Stage::Comparison;
                let check = checked.check_records(path)?;
                self.records_sha256 = Some(check.sha256);
                let result = check.comparison?;
                let reason = result.first.as_ref().map(|diff| format!("{diff:?}"));
                self.comparison = Some(result);
                if let Some(diff) = reason {
                    return Err(Failure::Rejected(diff));
                }
            }
            self.stage = Stage::Extraction;
            self.reason = "objects staged only, imports still require isolated extraction".into();
        }
        Ok(())
    }

    fn run(&mut self, baseline: &Path, inventory: &Path, records: &Path) -> Result<(), String> {
        let retained = read(baseline, &mut self.baseline_sha256)?;
        let roots = read(inventory, &mut self.inventory_sha256)?;
        self.stage = Stage::Baseline;
        let base = parse(&retained)?;
        drop(retained);
        self.stage = Stage::Inventory;
        let selection = serde_json::from_slice(&roots).map_err(|e| e.to_string())?;
        drop(roots);
        compare(&base, &selection, &base)?;
        self.stage = Stage::Candidate;
        let submitted = read(records, &mut self.records_sha256)?;
        let candidate = parse(&submitted).inspect_err(|_| self.status = Status::Rejected)?;
        drop(submitted);
        self.stage = Stage::Comparison;
        let comparison = compare(&base, &selection, &candidate)?;
        self.inventory = Some(selection);
        self.reason = if let Some(diff) = &comparison.first {
            self.status = Status::Rejected;
            format!("{diff:?}")
        } else {
            self.stage = Stage::Replay;
            "statement records match within the selected scope".into()
        };
        self.comparison = Some(comparison);
        Ok(())
    }
}

fn main() -> ExitCode {
    let Cli::Audit { baseline, inventory, records, staging, json } = match Cli::try_parse() {
        Ok(cli) => cli,
        Err(error) => {
            let _ = error.print();
            return ExitCode::from(2);
        }
    };
    let mut report = Report {
        version: 1,
        mode: "records",
        status: Status::Incomplete,
        stage: Stage::Input,
        reason: String::new(),
        omissions: vec!["trusted pin verification", "fresh and targeted replay", "axiom check"],
        artifacts: Vec::new(),
        policy_sha256: None,
        toolchain_sha256: None,
        extractor_sha256: None,
        requested_modules: Vec::new(),
        commit: None,
        tree: None,
        baseline_sha256: None,
        inventory_sha256: None,
        records_sha256: None,
        inventory: None,
        comparison: None,
    };
    if staging.requested() {
        match report.stage(&baseline, &inventory, records.as_deref(), &staging) {
            Ok(()) => {}
            Err(Failure::Missing(reason)) => report.reason = reason,
            Err(Failure::Rejected(reason)) => {
                report.status = Status::Rejected;
                report.reason = reason;
            }
        }
    } else if let Some(records) = records {
        if let Err(reason) = report.run(&baseline, &inventory, &records) {
            report.reason = reason;
        }
    } else {
        report.reason = "missing --objects, --revision or --records".into();
    }
    report.omissions.extend(["theorem proof bodies absent from records", "P1 source drift check"]);
    // Stdout treats EBADF as a successful write. A File on a duplicate
    // descriptor reports that error and leaves the original descriptor owned by std.
    let Ok(fd) = io::stdout().as_fd().try_clone_to_owned() else {
        return ExitCode::from(2);
    };
    if emit(&report, json, BufWriter::new(File::from(fd))).is_err() {
        return ExitCode::from(2);
    }
    match report.status {
        Status::Rejected => ExitCode::from(1),
        Status::Incomplete => ExitCode::from(2),
    }
}

fn emit(report: &Report, json: bool, mut out: impl Write) -> io::Result<()> {
    if json {
        serde_json::to_writer(&mut out, report)?;
        writeln!(out)?;
    } else {
        writeln!(out, "{:?} at {:?}: {}", report.status, report.stage, report.reason)?;
        if let (Some(commit), Some(tree)) = (&report.commit, &report.tree) {
            writeln!(out, "Source commit {commit}, tree {tree}")?;
        }
        for (label, digest) in [
            ("expected policy", &report.policy_sha256),
            ("baseline", &report.baseline_sha256),
            ("inventory", &report.inventory_sha256),
            ("extractor", &report.extractor_sha256),
            ("toolchain", &report.toolchain_sha256),
            ("records", &report.records_sha256),
        ] {
            if let Some(hash) = digest {
                writeln!(out, "{hash}  {label}")?;
            }
        }
        if !report.requested_modules.is_empty() {
            writeln!(out, "Requested (full comparison) {:?}", report.requested_modules)?;
        }
        for artifact in &report.artifacts {
            writeln!(out, "{}  {}", artifact.sha256, artifact.path.display())?;
        }
        if let Some(result) = &report.comparison
            && !result.unreachable_changes.is_empty()
        {
            writeln!(out, "Outside root closure: {:?}", result.unreachable_changes)?;
        }
        writeln!(out, "Missing: {}", report.omissions.join(", "))?;
    }
    out.flush()
}
