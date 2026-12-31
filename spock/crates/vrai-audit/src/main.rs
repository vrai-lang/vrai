use std::fs::File;
use std::io::{self, BufWriter, Write};
use std::os::fd::AsFd;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::Parser;
use serde::Serialize;
use sha2::{Digest, Sha256};
use vrai_audit::records::Records;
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
        #[arg(long)]
        json: bool,
    },
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum Stage {
    Input,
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

impl Report {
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
    let Cli::Audit { baseline, inventory, records, json } = match Cli::try_parse() {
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
        baseline_sha256: None,
        inventory_sha256: None,
        records_sha256: None,
        inventory: None,
        comparison: None,
    };
    if let Some(records) = records {
        if let Err(reason) = report.run(&baseline, &inventory, &records) {
            report.reason = reason;
        }
    } else {
        report.reason = "missing --records".into();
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
        for (label, digest) in [
            ("baseline", &report.baseline_sha256),
            ("inventory", &report.inventory_sha256),
            ("records", &report.records_sha256),
        ] {
            if let Some(hash) = digest {
                writeln!(out, "{hash}  {label}")?;
            }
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
