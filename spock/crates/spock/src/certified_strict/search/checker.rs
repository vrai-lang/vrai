//! Installed verifier identity and one-shot process boundary for #585.
use crate::certified_strict::search::{Captured, decode, failure, packet::Staged};
use crate::certified_strict::{search::deadline, sha256};
use anyhow::{Result, ensure};
use serde::Deserialize;
use spock_report::evidence::{CheckerVerdict, Digest};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

// Only the dedicated installation embeds a verifier. Removing it cannot
// downgrade that installation to the capture-only profile.
pub(super) const HALT_GRAPH: &str =
    "04c854c50fc54ac70ed7711118fe5342227097e23e703e29516217c8eda63e00";
const SEAL: Option<&str> = option_env!("VRAI_B3_SEAL");

mod b1;

#[cfg(test)]
pub(super) mod tests;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    python: PathBuf,
    hashes: BTreeMap<PathBuf, Digest>,
    // Absent on closure-only installations. The compiled seal binds this opt-in.
    deadlock_replay: Option<Digest>,
}

pub(super) struct Checker {
    root: PathBuf,
    python: PathBuf,
    pub seal: Digest,
    pub deadlock_replay: bool,
    b1: Option<b1::Runtime>,
}

fn files(root: &Path, paths: &mut BTreeSet<PathBuf>) -> Result<()> {
    for item in fs::read_dir(root)? {
        let item = item?;
        let kind = item.file_type()?;
        if kind.is_dir() {
            files(&item.path(), paths)?;
        } else {
            ensure!(kind.is_file() && paths.insert(item.path()), "indirect verifier input");
        }
    }
    Ok(())
}

// On the private Ops host, lean_guard's real parent owns the shared
// admission locks. A byte-identical copy reached via a parent symlink
// would use a different pool. Apply this check at load and every reseal.
fn verified_input(root: &Path, name: &Path, hash: &Digest, b1: bool) -> Result<PathBuf> {
    let file = root.join(name);
    if b1 && name.is_absolute() {
        ensure!(
            file.canonicalize()?.as_os_str() == name.as_os_str(),
            "indirect B1 prerequisite: {}",
            name.display()
        );
    }
    ensure!(
        file.symlink_metadata()?.is_file() && &sha256(&fs::read(&file)?).map_err(failure)? == hash,
        "checker input changed: {}",
        name.display()
    );
    Ok(file)
}

impl Checker {
    pub fn load(directory: &Path) -> Result<Option<Self>> {
        let root = directory.join("checker");
        let Some(seal) = SEAL else {
            ensure!(!root.try_exists()?, "checker without a compiled installation pin");
            return Ok(None);
        };
        ensure!(root.symlink_metadata()?.is_dir(), "invalid checker directory");
        let path = root.join("manifest.json");
        let bytes = fs::read(&path)?;
        let digest = sha256(&bytes).map_err(failure)?;
        ensure!(digest.as_str() == seal, "checker manifest differs from installed CLI");
        decode(&bytes)?;
        let manifest: Manifest = serde_json::from_slice(&bytes)?;
        ensure!(
            manifest.python.is_absolute() && manifest.hashes.contains_key(&manifest.python),
            "missing interpreter pin"
        );
        let b1 = b1::Runtime::load(&manifest)?;
        let mut expected = BTreeSet::from([path]);
        for (name, hash) in manifest.hashes {
            let file = verified_input(&root, &name, &hash, b1.is_some())?;
            if name.is_relative() {
                expected.insert(file);
            }
        }
        let mut actual = BTreeSet::new();
        files(&root, &mut actual)?;
        ensure!(expected == actual, "verifier file set changed");
        if let Some(graph) = &manifest.deadlock_replay {
            ensure!(graph.as_str() == HALT_GRAPH, "unexpected deadlock replay pin");
        }
        Ok(Some(Self {
            root,
            python: manifest.python,
            seal: digest,
            b1,
            deadlock_replay: manifest.deadlock_replay.is_some(),
        }))
    }

    pub fn verify(
        &self,
        capture: &Captured,
        stage: &Staged,
        input: Digest,
    ) -> Result<(Claim, CheckerVerdict)> {
        if let Some(assignment) = &capture.scalar {
            return self.verify_b1(capture, assignment, stage, input);
        }
        ensure!(!capture.frozen.reserved_b1(), "unassigned B1 capture");
        let work = stage.directory.path();
        let reply = work.join("claim.json");
        ensure!(fs::read_dir(work)?.count() == 1 && !reply.try_exists()?, "unexpected prior reply");
        let mut command = Command::new(&self.python);
        command
            .current_dir(work)
            .env_clear()
            .env("PATH", "/usr/bin:/bin:/usr/sbin:/sbin")
            .args(["-I", "-B"])
            .arg(self.root.join("rust_search_check.py"));
        let output = deadline::output(&mut command, Instant::now() + Duration::from_secs(1200))
            .map_err(failure)?;
        let log = String::from_utf8_lossy(&output.stderr);
        ensure!(
            output.status.success() && output.stdout == b"certified\n",
            "B1/B2 verifier {:?}: {log}",
            output.status.code()
        );
        ensure!(reply.symlink_metadata()?.is_file(), "missing or indirect checked reply");
        let bytes = fs::read(reply)?;
        let hash = sha256(&bytes).map_err(failure)?;
        ensure!(
            log.lines().last().and_then(|s| s.strip_prefix("claim-sha256 ")) == Some(hash.as_str()),
            "reply differs from checker process"
        );
        let raw = decode(&bytes)?;
        ensure!(raw.get("contract").is_none(), "legacy reply carries contract");
        let claim: Claim = serde_json::from_value(raw)?;
        ensure!(
            claim.schema == claim.result.schema()
                && claim.input == input
                && claim.model == capture.frozen.selection.model
                && claim.run == capture.frozen.run,
            "reply identity differs"
        );
        let verdict = CheckerVerdict::from_process(input, output.status.code(), &output.stdout);
        Ok((claim, verdict))
    }
}

#[derive(Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Claim {
    schema: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) contract: Option<crate::certified_strict::search::b1::Issuer>,
    pub input: Digest,
    run: String,
    model: String,
    pub result: Answer,
}

#[derive(Deserialize, serde::Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Answer {
    Deadlock {
        #[serde(rename = "traceStates")]
        trace_states: usize,
    },
    Closure {
        entries: u64,
    },
    Invariant {
        name: String,
        occurrence: u32,
        slot: u32,
        #[serde(rename = "traceStates")]
        trace_states: usize,
    },
}

impl Answer {
    fn schema(&self) -> &'static str {
        match self {
            Self::Deadlock { .. } => "vrai.rust-search-claim/2",
            Self::Closure { .. } | Self::Invariant { .. } => "vrai.rust-search-claim/1",
        }
    }
}
