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
const SEAL: Option<&str> = option_env!("VRAI_B3_SEAL");

#[cfg(test)]
pub(super) mod tests;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    python: PathBuf,
    hashes: BTreeMap<PathBuf, Digest>,
}

pub(super) struct Checker {
    root: PathBuf,
    python: PathBuf,
    versioned: bool,
    pub seal: Digest,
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
        let manifest: Manifest = serde_json::from_slice(&bytes)?;
        ensure!(
            manifest.python.is_absolute() && manifest.hashes.contains_key(&manifest.python),
            "missing interpreter pin"
        );
        // Only the sealed isolated installation contains the source plan.
        // Neither the packet nor the reply selects the wire version.
        let versioned = manifest.hashes.contains_key(Path::new("front/source/plan.json"));
        let mut expected = BTreeSet::from([path]);
        for (name, hash) in manifest.hashes {
            let file = root.join(&name);
            if name.is_relative() {
                expected.insert(file.clone());
            }
            ensure!(
                file.symlink_metadata()?.is_file()
                    && sha256(&fs::read(&file)?).map_err(failure)? == hash,
                "checker input changed: {}",
                name.display()
            );
        }
        let mut actual = BTreeSet::new();
        files(&root, &mut actual)?;
        ensure!(expected == actual, "verifier file set changed");
        Ok(Some(Self { root, python: manifest.python, versioned, seal: digest }))
    }

    pub fn verify(
        &self,
        capture: &Captured,
        stage: &Staged,
        input: Digest,
    ) -> Result<(Claim, CheckerVerdict)> {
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
        let value = decode(&bytes)?;
        ensure!(value.get("contract").is_some() == self.versioned, "wrong contract presence");
        let claim: Claim = serde_json::from_value(value)?;
        let schema = if self.versioned {
            let issuer = log.lines().rev().nth(1).and_then(|s| s.strip_prefix("issuing-contract "));
            ensure!(
                claim.contract.is_some_and(|contract| Some(contract.id()) == issuer),
                "issuing contract differs from checker process"
            );
            "vrai.rust-search-claim/2"
        } else {
            "vrai.rust-search-claim/1"
        };
        ensure!(
            claim.schema == schema
                && claim.input == input
                && claim.model == capture.frozen.selection.model
                && claim.run == capture.frozen.run,
            "reply identity differs"
        );
        let verdict = CheckerVerdict::from_process(input, output.status.code(), &output.stdout);
        Ok((claim, verdict))
    }
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, serde::Serialize)]
pub(super) enum Contract {
    #[serde(rename = "vrai.b0-source/1")]
    Source,
    #[serde(rename = "vrai.recording/1")]
    Recording,
}

impl Contract {
    pub fn id(self) -> &'static str {
        match self {
            Self::Source => "vrai.b0-source/1",
            Self::Recording => "vrai.recording/1",
        }
    }
}

#[derive(Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Claim {
    schema: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contract: Option<Contract>,
    pub input: Digest,
    run: String,
    model: String,
    pub result: Answer,
}

#[derive(Deserialize, serde::Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Answer {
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
