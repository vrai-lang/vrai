//! Opt-in #557 installation. The seal identifies a local build of the #577
//! inputs, not a signature on the compiler, exporter or transport.
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

const SEAL: Option<&str> = option_env!("VRAI_PROOF_SOURCE_SEAL");
const REVIEW: &str = "0d7a6075e46e363b41575ab05a563f479bc1e8ef";
const ALLOW: &str = "995be470da3b093acc4939e6ee76e8b60be05a6197336dc8c2416e036bf8797b";
const TAG: &str = "vrai.proof-source/2";

#[derive(clap::Args)]
pub(crate) struct Args {
    /// Exact reviewed source bytes.
    file: PathBuf,
    #[arg(long)]
    model: String,
    /// New directory for this invocation. Existing output is never reused.
    #[arg(long)]
    out: PathBuf,
    /// Independently supplied packet to check twice instead of proposing one.
    #[arg(long)]
    packet: Option<PathBuf>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    entry: PathBuf,
    model: String,
    source: String,
    graph: String,
    // The weak preservation control has no authorization to issue.
    packet: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    revision: String,
    allowlist: String,
    cases: Vec<Case>,
    python: PathBuf,
    lane: PathBuf,
    lean: PathBuf,
    tools: BTreeMap<PathBuf, String>,
    files: BTreeMap<PathBuf, String>,
}

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn regular(path: &Path) -> Result<Vec<u8>> {
    ensure!(path.symlink_metadata()?.is_file(), "indirect input {}", path.display());
    Ok(fs::read(path)?)
}

// Only copies of the exact bytes checked here can enter the Lean workspace.
// Ignore other installation paths entirely, including any stale .olean files.
fn snapshot(work: &Path, seal: &str) -> Result<Manifest> {
    let exe = std::env::current_exe()?;
    let root = exe.parent().context("missing installation")?.join("proof-source");
    ensure!(root.symlink_metadata()?.is_dir(), "invalid checker root");
    let bytes = regular(&root.join("manifest.json"))?;
    ensure!(digest(&bytes) == seal, "checker manifest mismatch");
    let m: Manifest = serde_json::from_slice(&bytes)?;
    ensure!(m.revision == REVIEW && m.allowlist == ALLOW, "review scope mismatch");
    ensure!(
        m.files.get(Path::new("statement.modules")).is_some_and(|h| h == ALLOW),
        "allowlist mismatch"
    );
    for tool in [&m.python, &m.lane, &m.lean, &m.lane.with_file_name("lean_guard.py")] {
        ensure!(
            tool.is_absolute() && m.tools.get(tool) == Some(&digest(&regular(tool)?)),
            "host tool changed: {}",
            tool.display()
        );
    }
    for (name, expected) in &m.files {
        let data = regular(&root.join(name))?;
        ensure!(digest(&data) == *expected, "checker input changed: {}", name.display());
        let dst = work.join(name);
        fs::create_dir_all(dst.parent().context("checker layout")?)?;
        fs::write(dst, data)?;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(work.join("ast_dump"), fs::Permissions::from_mode(0o700))?;
    }
    Ok(m)
}

fn isolated(program: &Path, work: &Path) -> Command {
    let mut cmd = Command::new(program);
    cmd.current_dir(work).env_clear().env("PATH", "/usr/bin:/bin:/usr/sbin:/sbin");
    cmd
}

impl Manifest {
    fn compile(&self, work: &Path, module: &str) -> Result<bool> {
        let output = isolated(&self.python, work)
            .args(["-I", "-B"])
            .arg(&self.lane)
            .arg("--lean-path")
            .arg(work)
            .arg(&self.lean)
            .args(["-j1", "-M4096", "-s65536", "-DwarningAsError=true", "-o"])
            .arg(format!("{module}.olean"))
            .arg(format!("./{module}.lean"))
            .output()?;
        let log = [output.stdout, output.stderr].concat();
        fs::write(work.join(format!("{module}.log")), &log)?;
        Ok(output.status.success())
    }

    fn require(&self, work: &Path, module: &str) -> Result<()> {
        ensure!(self.compile(work, module)?, "{module} failed");
        Ok(())
    }
}

#[derive(Serialize)]
struct Receipt<'a> {
    status: &'static str,
    theorem: &'static str,
    packet: serde_json::Value,
    packet_sha256: String,
    source_sha256: &'a str,
    checker_sha256: &'a str,
    reviewed: &'static str,
    allowlist_sha256: &'static str,
}

enum Verdict {
    Safe,
    Unresolved,
}

fn certify(args: &Args) -> Result<Verdict> {
    let seal = SEAL.context("missing installed checker seal")?;
    fs::create_dir(&args.out).context("require a fresh output directory")?;
    let out = args.out.canonicalize()?;
    ensure!(!out.as_os_str().as_encoded_bytes().contains(&b':'), "invalid Lean path");
    let private = tempfile::tempdir_in(&out)?;
    let work = private.path();
    let m = snapshot(work, seal)?;
    let source = regular(&args.file)?;
    let sha = digest(&source);
    let case = m
        .cases
        .iter()
        .find(|c| c.model == args.model && c.source == sha)
        .context("outside reviewed source and model scope")?;
    let path = work.join(&case.entry);
    fs::create_dir_all(path.parent().context("entry path")?)?;
    fs::write(path, source)?;
    let export = isolated(&work.join("ast_dump"), work).arg(&case.entry).output()?;
    let graph = String::from_utf8(export.stdout)?;
    ensure!(
        export.status.success() && digest(graph.trim_end_matches('\n').as_bytes()) == case.graph,
        "graph mismatch"
    );
    fs::write(work.join("graph.json"), &graph)?;
    fs::write(work.join("model"), &case.model)?;
    let packet = work.join("packet.json");
    if let Some(path) = &args.packet {
        fs::write(&packet, regular(path)?)?;
    } else {
        m.require(work, "ProofPropose")?;
    }
    let first = regular(&packet)?;
    m.require(work, "ProofInput")?;
    m.require(work, "ProofAdmission")?;
    if !m.compile(work, "ProofKernel")? {
        let log = fs::read_to_string(work.join("ProofKernel.log"))?;
        ensure!(
            case.packet.is_none() && log.contains("error: omega could not prove the goal"),
            "ProofKernel failed"
        );
        m.require(work, "ProofWeak")?;
        fs::copy(work.join("ProofWeak.log"), out.join("ProofWeak.log"))?;
        return Ok(Verdict::Unresolved);
    }
    let pin = case.packet.as_ref().context("unapproved proof")?;
    if let Some(path) = &args.packet {
        fs::write(&packet, regular(path)?)?;
    }
    for module in ["ProofCapture", "ProofVerify", "ProofAudit"] {
        m.require(work, module)?;
    }
    ensure!(regular(&work.join("audit.ok"))? == b"verified sourceReading", "audit failed");
    for name in ["ProofAdmission.packet", "ProofCapture.packet", "packet.json"] {
        ensure!(regular(&work.join(name))? == first, "packet changed between reads");
    }
    ensure!(digest(&first) == *pin, "unsigned packet");
    let obj: serde_json::Value = serde_json::from_slice(&first)?;
    ensure!(
        obj["graph"] == graph && obj["model"] == case.model && obj["tag"] == TAG,
        "transport mismatch"
    );
    for root in ["verified", "reading"] {
        let modules = format!("{root}.modules");
        ensure!(digest(&regular(&work.join(&modules))?) == ALLOW, "statement drift");
        for suffix in [".modules", "-constants.json", "-imports.json"] {
            let name = format!("{root}{suffix}");
            fs::copy(work.join(&name), out.join(&name))?;
        }
    }
    for name in ["ProofKernel.log", "ProofAudit.log", "ProofVerify.log", "packet.json"] {
        fs::copy(work.join(name), out.join(name))?;
    }
    let receipt = Receipt {
        status: "safe",
        theorem: "ProofSource.Run.verified",
        packet: obj,
        packet_sha256: digest(&first),
        source_sha256: &sha,
        checker_sha256: seal,
        reviewed: REVIEW,
        allowlist_sha256: ALLOW,
    };
    let mut tmp = tempfile::NamedTempFile::new_in(&out)?;
    serde_json::to_writer(&mut tmp, &receipt)?;
    tmp.persist_noclobber(out.join("verified.json"))?;
    Ok(Verdict::Safe)
}

pub(crate) fn run(args: Args) -> ExitCode {
    match certify(&args) {
        Ok(Verdict::Safe) => {
            println!("verified {TAG} ProofSource.Run.verified");
            ExitCode::SUCCESS
        }
        Ok(Verdict::Unresolved) => {
            println!("unresolved");
            ExitCode::from(2)
        }
        Err(e) => {
            eprintln!("proof-source refused: {e:#}");
            ExitCode::FAILURE
        }
    }
}
