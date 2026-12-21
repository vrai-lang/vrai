//! Private /3 process boundary. The compiled manifest, never the caller,
//! supplies the complete checker identity and all executable locations.
use crate::certified_strict::search::{
    Captured,
    b1::{Assignment, Issuer},
    checker::{Answer, Checker, Claim, Manifest},
    deadline, decode, failure,
    packet::Staged,
};
use crate::certified_strict::sha256;
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use spock_report::evidence::{CheckerVerdict, Digest};
use std::{
    collections::BTreeMap,
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::{Duration, Instant},
};

const ADAPTER: &str = include_str!("phase.py");
const GUARD_SOURCE: &str = include_str!("guard_source.py");
const PROOF: &str = "B1Provider.olean";
const PROPOSAL: &str = "proposal.json";

// All /3 phases use the same source loader as the private /1 and /2
// launcher. The compiler and shared admission files remain Ops-owned.
// Retain digests from the sealed manifest, never from an execution-time read.
struct GuardedLean {
    lane: PathBuf,
    lane_pin: Digest,
    guard_pin: Digest,
    lean: PathBuf,
}

impl GuardedLean {
    fn from_manifest(manifest: &Manifest) -> Result<Self> {
        let tool = |name: &str| -> Result<(PathBuf, Digest)> {
            let mut matches = manifest
                .hashes
                .iter()
                .filter(|(path, _)| path.is_absolute() && path.ends_with(name));
            let (path, digest) = matches.next().context("missing B1 tool")?;
            ensure!(matches.next().is_none(), "ambiguous B1 tool");
            Ok((path.clone(), digest.clone()))
        };
        let (lane, lane_pin) = tool("lane_lean.py")?;
        let (guard, guard_pin) = tool("lean_guard.py")?;
        ensure!(lane.with_file_name("lean_guard.py") == guard, "wrong guard");
        let (lean, _) = tool("lean")?;
        Ok(Self { lane, lane_pin, guard_pin, lean })
    }

    fn adapter(&self, python: &Path) -> Command {
        let mut cmd = Command::new(python);
        cmd.env_clear()
            .env("PATH", "/usr/bin:/bin:/usr/sbin:/sbin")
            .args(["-IBS", "-c", ADAPTER, GUARD_SOURCE])
            .arg(&self.lane)
            .args([self.lane_pin.as_str(), self.guard_pin.as_str()])
            .arg(&self.lean);
        cmd
    }
}

pub(super) struct Runtime {
    tools: GuardedLean,
    leaves: BTreeMap<PathBuf, Digest>,
}

impl Runtime {
    pub(super) fn load(manifest: &Manifest) -> Result<Option<Self>> {
        let files = &manifest.hashes;
        if !files.keys().any(|name| name.starts_with("b1")) {
            return Ok(None);
        }
        // The private release verifies the reviewed hashes before embedding this
        // manifest. Require the whole isolated profile, even for selection.
        for name in [
            "b1/B1Select.lean",
            "b1/B1Provider.lean",
            "b1/B1Emit.lean",
            "b1/lib/SpockIR/Eval.olean",
            "b1/sources.json",
            "b1/release.json",
        ] {
            ensure!(files.contains_key(Path::new(name)), "incomplete B1 installation: {name}");
        }
        let mut library = BTreeMap::new();
        for (path, digest) in files {
            if let Ok(member) = path.strip_prefix("b1/lib") {
                library.insert(member.to_str().context("invalid B1 library path")?, digest);
            }
        }
        let mut fingerprint = String::new();
        for (name, digest) in &library {
            fingerprint.push_str(&format!("{}  {name}\n", digest.as_str()));
        }
        ensure!(
            library.len() == 419
                && sha256(fingerprint.as_bytes()).map_err(failure)?.as_str()
                    == "50f7d26860232f6ae48180fff3e791d59ea6192710a3418dd92e7b762cbce234",
            "unexpected B1 library"
        );
        let leaves = files
            .iter()
            .filter(|(name, _)| {
                name.starts_with("b1") && name.extension().is_some_and(|e| e == "lean")
            })
            .map(|(name, hash)| (name.clone(), hash.clone()))
            .collect();
        Ok(Some(Self { tools: GuardedLean::from_manifest(manifest)?, leaves }))
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Phase {
    Select,
    Prove,
    Emit,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Process {
    phase: String,
    files: BTreeMap<String, Digest>,
    audit: Option<String>,
    wall: f64,
    peak_bytes: u64,
}

// Keep the original inputs and every process digest across both exits.
// The only writable search directory is fresh and private to this attempt.
struct Job<'a> {
    root: &'a Path,
    files: BTreeMap<String, Digest>,
    end: Instant,
}

fn read(path: &Path) -> Result<Vec<u8>> {
    ensure!(path.symlink_metadata()?.is_file(), "indirect B1 file");
    Ok(fs::read(path)?)
}

impl<'a> Job<'a> {
    fn new(root: &'a Path) -> Self {
        Self { root, files: BTreeMap::new(), end: Instant::now() + Duration::from_secs(1200) }
    }

    fn write(&mut self, name: &str, bytes: &[u8]) -> Result<()> {
        fs::File::create_new(self.root.join(name))?.write_all(bytes)?;
        self.files.insert(name.into(), sha256(bytes).map_err(failure)?);
        Ok(())
    }

    fn retained(&self, name: &str) -> Result<Vec<u8>> {
        let bytes = read(&self.root.join(name))?;
        ensure!(
            !bytes.is_empty() && self.files.get(name) == Some(&sha256(&bytes).map_err(failure)?),
            "B1 digest mismatch: {name}"
        );
        Ok(bytes)
    }

    fn check(&self) -> Result<()> {
        ensure!(fs::read_dir(self.root)?.count() == self.files.len(), "unexpected B1 files");
        for name in self.files.keys() {
            self.retained(name)?;
        }
        Ok(())
    }

    fn phase(&mut self, checker: &Checker, phase: Phase) -> Result<Output> {
        let runtime = checker.b1.as_ref().context("B1 unavailable")?;
        let (name, outputs): (&str, &[&str]) = match phase {
            Phase::Select => ("B1Select", &[PROPOSAL]),
            Phase::Prove => ("B1Provider", &[PROOF]),
            Phase::Emit => ("B1Emit", &["checked.packet", PROPOSAL]),
        };
        let base = checker.root.join("b1");
        let leaf = format!("{name}.lean");
        let source = read(&base.join(&leaf))?;
        ensure!(
            runtime.leaves.get(&Path::new("b1").join(&leaf))
                == Some(&sha256(&source).map_err(failure)?),
            "unsealed B1 leaf"
        );
        self.write(&leaf, &source)?;
        self.check()?;
        checker.reseal()?;
        let library = base.join("lib");
        ensure!(
            !library.as_os_str().as_encoded_bytes().contains(&b':')
                && !self.root.as_os_str().as_encoded_bytes().contains(&b':'),
            "ambiguous Lean path"
        );
        let mut cmd = runtime.tools.adapter(&checker.python);
        cmd.current_dir(self.root).arg(library).arg(name).arg(serde_json::to_string(&self.files)?);
        let output = deadline::output(&mut cmd, self.end).map_err(failure)?;
        checker.reseal()?;
        ensure!(read(&base.join(&leaf))? == source, "B1 leaf changed");
        ensure!(
            output.status.success()
                && if phase == Phase::Emit {
                    output.stdout == b"certified\n"
                } else {
                    output.stdout.is_empty()
                },
            "{name} failed with status {:?}",
            output.status.code()
        );
        decode(&output.stderr)?;
        let process: Process = serde_json::from_slice(&output.stderr)?;
        ensure!(
            process.phase == name && process.audit.is_some() == (phase == Phase::Emit),
            "wrong B1 process"
        );
        for &file in outputs {
            let digest = process.files.get(file).context("missing process digest")?;
            ensure!(self.files.insert(file.into(), digest.clone()).is_none(), "reused B1 output");
        }
        ensure!(self.files == process.files, "B1 process inputs changed");
        self.check()?;
        writeln!(
            std::io::stderr(),
            "{name} exit=0 wall={} peak_bytes={} {}",
            process.wall,
            process.peak_bytes,
            process.audit.as_deref().unwrap_or_default()
        )?;
        Ok(output)
    }
}

impl Checker {
    pub(in crate::certified_strict::search) fn has_b1(&self) -> bool {
        self.b1.is_some()
    }

    fn reseal(&self) -> Result<()> {
        let installation = self.root.parent().context("invalid B1 root")?;
        ensure!(
            Self::load(installation)?.is_some_and(|c| c.seal == self.seal),
            "B1 installation changed"
        );
        Ok(())
    }

    pub(in crate::certified_strict::search) fn select_b1(&self, source: &[u8]) -> Result<Vec<u8>> {
        let directory = tempfile::tempdir()?;
        let mut job = Job::new(directory.path());
        job.write("packet.json", source)?;
        job.phase(self, Phase::Select)?;
        job.retained(PROPOSAL)
    }

    pub(super) fn verify_b1(
        &self,
        capture: &Captured,
        assignment: &Assignment,
        stage: &Staged,
        input: Digest,
    ) -> Result<(Claim, CheckerVerdict)> {
        let f = &capture.frozen;
        ensure!(
            self.has_b1()
                && f.pins.get("checker") == Some(&self.seal)
                && stage.check(capture)? == input
                && capture.check_order(&input)?,
            "unbound B1 attempt"
        );
        f.recheck()?;
        let mut job = Job::new(stage.directory.path());
        job.files.insert("packet.json".into(), input.clone());
        job.check()?;
        job.write("expected.json", &serde_json::to_vec(&f.expected_identity()?)?)?;
        job.write("input", input.as_str().as_bytes())?;
        assignment.begin()?;
        job.phase(self, Phase::Prove)?;
        let output = job.phase(self, Phase::Emit)?;
        ensure!(job.retained("checked.packet")? == stage.bytes, "wrong B1 packet echo");
        let reply = checked_reply(&job.retained(PROPOSAL)?, &input, &f.run, &f.selection.model)?;
        let process = CheckerVerdict::from_process(input, output.status.code(), &output.stdout);
        Ok((reply, process))
    }
}

fn checked_reply(bytes: &[u8], input: &Digest, run: &str, model: &str) -> Result<Claim> {
    let raw = decode(bytes)?;
    // Parse the original bytes so an unsigned -0 is never normalized.
    let claim: Claim = serde_json::from_slice(bytes)?;
    ensure!(
        raw == serde_json::to_value(&claim)?
            && claim.schema == "vrai.rust-search-claim/3"
            && claim.contract == Some(Issuer::Scalar)
            && claim.input == *input
            && claim.run == run
            && claim.model == model
            && !matches!(claim.result, Answer::Deadlock { .. }),
        "wrong B1 response"
    );
    Ok(claim)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn phase_receives_the_sealed_source_pair_and_isolated_interpreter() -> Result<()> {
        let lane = PathBuf::from("/shared/lane_lean.py");
        let guard = lane.with_file_name("lean_guard.py");
        let lean = PathBuf::from("/toolchain/bin/lean");
        let lane_pin = sha256(b"entry").map_err(failure)?;
        let guard_pin = sha256(b"admission").map_err(failure)?;
        let mut manifest = Manifest {
            python: PathBuf::from("/toolchain/python"),
            hashes: BTreeMap::from([
                (lane.clone(), lane_pin.clone()),
                (guard.clone(), guard_pin.clone()),
                (lean.clone(), sha256(b"compiler").map_err(failure)?),
            ]),
            deadlock_replay: None,
        };
        let cmd = GuardedLean::from_manifest(&manifest)?.adapter(&manifest.python);
        assert_eq!(cmd.get_program(), manifest.python.as_os_str());
        let expected = [
            "-IBS",
            "-c",
            ADAPTER,
            GUARD_SOURCE,
            lane.to_str().unwrap(),
            lane_pin.as_str(),
            guard_pin.as_str(),
            lean.to_str().unwrap(),
        ];
        assert!(cmd.get_args().eq(expected.map(std::ffi::OsStr::new)));
        manifest.hashes.insert(PathBuf::from("/other/lean_guard.py"), guard_pin);
        assert!(GuardedLean::from_manifest(&manifest).is_err());
        manifest.hashes.remove(&guard);
        assert!(GuardedLean::from_manifest(&manifest).is_err());
        manifest.hashes.remove(Path::new("/other/lean_guard.py"));
        assert!(GuardedLean::from_manifest(&manifest).is_err());
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn shared_guard_recheck_rejects_moved_pool_and_changed_or_missing_inputs() -> Result<()> {
        use crate::certified_strict::search::checker::verified_input;
        use std::os::unix::fs::symlink;

        let temp = tempfile::tempdir()?;
        let root = temp.path().canonicalize()?;
        let pool = root.join("shared");
        let other = root.join("other");
        fs::create_dir(&pool)?;
        fs::create_dir(&other)?;
        let lane = pool.join("lane_lean.py");
        let guard = pool.join("lean_guard.py");
        let lane_pin = sha256(b"lane").map_err(failure)?;
        let guard_pin = sha256(b"guard").map_err(failure)?;
        let check = || -> Result<()> {
            verified_input(&root, &lane, &lane_pin, true)?;
            verified_input(&root, &guard, &guard_pin, true)?;
            Ok(())
        };
        for dir in [&pool, &other] {
            fs::write(dir.join("lane_lean.py"), b"lane")?;
            fs::write(dir.join("lean_guard.py"), b"guard")?;
        }
        check()?;
        fs::rename(&pool, root.join("original"))?;
        symlink(&other, &pool)?;
        // The previous leaf-only check sees regular files and matching bytes.
        assert!(lane.symlink_metadata()?.is_file() && guard.symlink_metadata()?.is_file());
        assert_eq!(fs::read(&lane)?, b"lane");
        assert_eq!(fs::read(&guard)?, b"guard");
        assert!(check().unwrap_err().to_string().contains("indirect B1 prerequisite"));

        fs::remove_file(&pool)?;
        fs::rename(root.join("original"), &pool)?;
        check()?;
        fs::write(&guard, b"lane")?;
        assert!(check().unwrap_err().to_string().contains("checker input changed"));
        fs::remove_file(&guard)?;
        assert!(check().is_err());
        symlink(other.join("lean_guard.py"), &guard)?;
        assert!(check().unwrap_err().to_string().contains("indirect B1 prerequisite"));
        Ok(())
    }

    #[test]
    fn partial_profile_cannot_use_the_foundation() -> Result<()> {
        let mut manifest = Manifest {
            python: PathBuf::from("/bin/python"),
            hashes: BTreeMap::new(),
            deadlock_replay: None,
        };
        assert!(Runtime::load(&manifest)?.is_none());
        manifest.hashes.insert("b1/B1Emit.lean".into(), sha256(b"orphan").map_err(failure)?);
        assert!(Runtime::load(&manifest).is_err());
        Ok(())
    }

    #[test]
    fn only_exact_scalar_reply_identity_and_unsigned_fields() -> Result<()> {
        let input = sha256(b"one packet").map_err(failure)?;
        let mut claim = Claim {
            schema: "vrai.rust-search-claim/3".into(),
            contract: Some(Issuer::Scalar),
            input: input.clone(),
            run: "run".into(),
            model: "model".into(),
            result: Answer::Invariant {
                name: "State::p".into(),
                occurrence: 0,
                slot: 0,
                trace_states: 2,
            },
        };
        let check = |bytes: &[u8]| checked_reply(bytes, &input, "run", "model");
        let valid = serde_json::to_string(&claim)?;
        assert!(matches!(
            check(valid.as_bytes())?.result,
            Answer::Invariant { trace_states: 2, .. }
        ));
        for (from, to) in [
            ("vrai.b1-source/1", "vrai.b0-source/1"),
            ("vrai.rust-search-claim/3", "vrai.rust-search-claim/2"),
            (r#""slot":0"#, r#""slot":-0"#),
            (r#""occurrence":0"#, r#""occurrence":-0"#),
            (r#""slot":0"#, r#""slot":0,"slot":0"#),
            (r#""vrai.b1-source/1""#, r#"{"vrai.b1-source/1":null}"#),
        ] {
            let wrong = valid.replace(from, to);
            assert_ne!(wrong, valid);
            assert!(check(wrong.as_bytes()).is_err(), "{wrong}");
        }
        let mut bom = vec![0xef, 0xbb, 0xbf];
        bom.extend_from_slice(valid.as_bytes());
        assert!(check(&bom).is_err());
        claim.result = Answer::Deadlock { trace_states: 2 };
        assert!(check(&serde_json::to_vec(&claim)?).is_err());
        claim.result = Answer::Closure { entries: 3 };
        let bytes = serde_json::to_vec(&claim)?;
        assert!(matches!(check(&bytes)?.result, Answer::Closure { entries: 3 }));
        assert!(checked_reply(&bytes, &input, "other", "model").is_err());
        assert!(checked_reply(&bytes, &input, "run", "other").is_err());
        claim.contract = None;
        assert!(check(&serde_json::to_vec(&claim)?).is_err());
        claim.contract = Some(Issuer::Scalar);
        claim.input = sha256(b"other packet").map_err(failure)?;
        assert!(check(&serde_json::to_vec(&claim)?).is_err());
        Ok(())
    }

    #[test]
    fn private_workspace_rejects_prior_outputs_or_changed_proof() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let mut job = Job::new(temp.path());
        job.write("packet.json", b"original")?;
        job.check()?;
        fs::write(temp.path().join(PROOF), b"stale")?;
        assert!(job.check().is_err());
        assert!(job.write(PROOF, b"rewrite").is_err());

        let other = tempfile::tempdir()?;
        let mut next = Job::new(other.path());
        next.write(PROOF, b"fresh")?;
        next.check()?;
        fs::write(other.path().join(PROOF), b"changed")?;
        assert!(next.check().is_err());
        Ok(())
    }
}
