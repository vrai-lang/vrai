//! Installed verifier identity and one-shot process boundary for #585.
use crate::certified_strict::search::{Captured, decode, failure, input::Frozen, packet::Staged};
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

#[cfg(test)]
pub(super) mod tests;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    python: PathBuf,
    hashes: BTreeMap<PathBuf, Digest>,
    // Absent on closure-only installations. The compiled seal binds this opt-in.
    deadlock_replay: Option<Digest>,
    #[serde(default)]
    source_profile: bool,
}

pub(super) struct Checker {
    root: PathBuf,
    python: PathBuf,
    pub seal: Digest,
    pub deadlock_replay: bool,
    source_profile: bool,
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
        ensure!(
            manifest.source_profile
                == manifest.hashes.contains_key(Path::new("front/source/plan.json")),
            "source profile disagrees with installed plan"
        );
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
        if let Some(graph) = &manifest.deadlock_replay {
            ensure!(graph.as_str() == HALT_GRAPH, "unexpected deadlock replay pin");
        }
        Ok(Some(Self {
            root,
            python: manifest.python,
            seal: digest,
            source_profile: manifest.source_profile,
            deadlock_replay: manifest.deadlock_replay.is_some(),
        }))
    }

    fn command(&self, work: &Path, script: &str) -> Command {
        let mut command = Command::new(&self.python);
        command
            .current_dir(work)
            .env_clear()
            .env("PATH", "/usr/bin:/bin:/usr/sbin:/sbin")
            .args(["-I", "-B"])
            .arg(self.root.join(script));
        command
    }

    #[cfg(feature = "experimental-multi-issuer")]
    pub(super) fn emissions(&self) -> Result<serde_json::Value> {
        let bytes = fs::read(self.root.join("tcommit/emissions.json"))?;
        ensure!(
            sha256(&bytes).map_err(failure)?.as_str()
                == "92b1437b2a68090311ceda171a372acebda33c5d852c3b68a7a648b49f2b2597",
            "tcommit emissions changed"
        );
        decode(&bytes)
    }

    // The sealed selector sees only retained source. A refusal has no alternate provider.
    pub fn select(&self, frozen: &Frozen) -> Result<Option<Contract>> {
        #[cfg(feature = "experimental-handshake-installed")]
        if crate::certified_strict::search::reviewed_closure(
            &frozen.selection.model,
            frozen.graph_digest(&frozen.selection.entry)?.as_str(),
        ) {
            ensure!(
                self.source_profile && frozen.inputs.program.model.deadlock,
                "handshake source provider required"
            );
            return Ok(Some(Contract::Handshake));
        }
        #[cfg(feature = "experimental-multi-issuer")]
        if frozen.reviewed_tcommit()? {
            ensure!(
                self.source_profile && !frozen.inputs.program.model.deadlock,
                "tcommit source provider required"
            );
            return Ok(Some(Contract::TCommit));
        }
        if !self.source_profile {
            return Ok(None);
        }
        let work = tempfile::tempdir()?;
        let input = serde_json::json!({
            "graph": frozen.inputs.graph,
            "model": frozen.selection.model,
        });
        fs::write(work.path().join("source.json"), serde_json::to_vec(&input)?)?;
        let output = deadline::output(
            self.command(work.path(), "rust_search_check.py").arg("--preflight"),
            Instant::now() + Duration::from_secs(1200),
        )
        .map_err(failure)?;
        ensure!(
            output.status.success(),
            "source selection failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        match output.stdout.as_slice() {
            b"source\n" if !frozen.inputs.program.model.deadlock => Ok(Some(Contract::Source)),
            b"recording\n" => Ok(Some(Contract::Recording)),
            _ => anyhow::bail!("unsupported source selection"),
        }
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
        let mut command = self.command(work, "rust_search_check.py");
        #[cfg(feature = "experimental-handshake-installed")]
        if capture.contract() == Some(Contract::Handshake) {
            command = self.command(work, "handshake/handshake.py");
            command.arg(input.as_str()).arg(serde_json::to_string(&capture.observed.identity)?);
        }
        #[cfg(feature = "experimental-multi-issuer")]
        if capture.contract() == Some(Contract::TCommit) {
            command = self.command(work, "tcommit/provider.py");
            command.arg(input.as_str()).arg(serde_json::to_string(&capture.observed.identity)?);
        }
        let output = deadline::output(&mut command, Instant::now() + Duration::from_secs(1200))
            .map_err(failure)?;
        let log = String::from_utf8_lossy(&output.stderr);
        #[cfg(feature = "experimental-p2-installed")]
        if std::env::var_os("VRAI_P2_AUDIT").is_some() {
            eprintln!("{log}");
            eprintln!("p2-packet {}", std::str::from_utf8(&fs::read(work.join("rust-run.json"))?)?);
        }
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
        ensure!(value.get("contract").is_some() == self.source_profile, "wrong contract presence");
        let claim: Claim = serde_json::from_value(value)?;
        let schema = match capture.contract() {
            Some(expected) => {
                ensure!(
                    self.source_profile
                        && claim.contract == Some(expected)
                        && log.lines().rev().nth(1).and_then(|s| s.strip_prefix("contract "))
                            == Some(expected.id()),
                    "issuing contract differs from preflight or checker process"
                );
                "vrai.rust-search-claim/3"
            }
            None => {
                ensure!(!self.source_profile, "missing preflight decision");
                claim.result.schema()
            }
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
    #[cfg(feature = "experimental-handshake-installed")]
    #[serde(rename = "vrai.handshake-source/1")]
    Handshake,
    #[cfg(feature = "experimental-multi-issuer")]
    #[serde(rename = "vrai.tcommit-source/1")]
    TCommit,
    #[serde(rename = "vrai.recording/1")]
    Recording,
    #[serde(rename = "vrai.deadlock/1")]
    Deadlock,
}

impl Contract {
    pub fn id(self) -> &'static str {
        match self {
            Self::Source => "vrai.b0-source/1",
            Self::Deadlock => "vrai.deadlock/1",
            #[cfg(feature = "experimental-handshake-installed")]
            Self::Handshake => "vrai.handshake-source/1",
            #[cfg(feature = "experimental-multi-issuer")]
            Self::TCommit => "vrai.tcommit-source/1",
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
