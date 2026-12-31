//! Custody of one fair-past observation. The reviewer controls the harness,
//! source root, private package during capture, and external record directory.
//! Retain the actual command's files before cleanup. Stop all writers before
//! hashing. Stamps detect changes, not hostile writers or a dishonest observer.
//! Verification authenticates bytes only. Never execute or reopen them on trust.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::os::unix::fs::{DirBuilderExt, MetadataExt};
use std::path::{Component, Path, PathBuf};

use serde::{Deserialize, Deserializer, Serialize, de::DeserializeOwned};
use sha2::{Digest, Sha256};
use tempfile::NamedTempFile;

use crate::stage::{
    self, Artifact, Failure,
    Failure::{Missing, Rejected},
    Origin, Result, Stamp, digest_syntax, full_id, open_path, open_regular, scan, stamp,
};

const MANIFEST: &str = "manifest.json";
const RECORD_LIMIT: u64 = 1 << 20;
const MEMBER_LIMIT: u64 = 4 << 30;

impl<'de> Deserialize<'de> for Artifact {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Fields {
            path: PathBuf,
            sha256: String,
        }
        let Fields { path, sha256 } = Fields::deserialize(deserializer)?;
        Ok(Self { path, sha256 })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Limits {
    pub work: u64,
    pub seconds: u32,
    pub memory_bytes: u64,
}

/// Paths are exact UTF-8 spellings. Entry and imports are relative to root.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Invocation {
    pub revision: String,
    pub tree: String,
    pub root: PathBuf,
    pub entry: PathBuf,
    pub imports: Vec<PathBuf>,
    pub model: String,
    pub flags: Vec<String>,
    pub limits: Limits,
    pub effective_settings: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Target {
    pub frozen_inputs: Invocation,
    pub sources: Vec<Artifact>,
}

/// Wire data has no authority by itself. The caller must independently
/// select the target and provide a reviewer-controlled external path.
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RequestRecord {
    pub target: Target,
    pub manifest_sha256: String,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub target: Target,
    pub tools: Vec<Artifact>,
    pub build_options: Vec<String>,
    pub executable: Artifact,
    pub stdin: Artifact,
    pub ordinary: Artifact,
    pub graph: Artifact,
    pub proposal: Artifact,
    pub generated_sources: Vec<Artifact>,
    pub confirmation_objects: Vec<Artifact>,
    pub audited: Artifact,
    pub stdout: Artifact,
    pub exit: Artifact,
}

/// The harness retains these files in the fresh package as they are used.
/// List paths relative to the package, under tools/, generated/ and objects/.
/// Fixed members are spock, stdin, engine.json, graph.json, fair.json and
/// audited.json. Only the outside observer supplies stdout and exit.
pub struct Observation {
    pub tools: Vec<PathBuf>,
    pub build_options: Vec<String>,
    pub generated_sources: Vec<PathBuf>,
    pub confirmation_objects: Vec<PathBuf>,
    pub stdout: Vec<u8>,
    pub exit: u8,
}

pub struct Frozen {
    package: PathBuf,
    target: Target,
    stamps: Vec<Stamp>,
}

pub struct Exited {
    package: PathBuf,
    manifest: Manifest,
}

pub struct Sealed {
    package: PathBuf,
    record: RequestRecord,
}

fn normal(path: &Path) -> bool {
    let raw = path.as_os_str().as_encoded_bytes();
    !raw.is_empty()
        && raw.len() <= 4096
        && !raw.contains(&0)
        && path.components().all(|p| matches!(p, Component::Normal(_)))
        && path.components().collect::<PathBuf>().as_os_str() == path.as_os_str()
}

fn populated(values: &[String]) -> bool {
    !values.is_empty() && values.iter().all(|v| !v.is_empty() && !v.contains('\0'))
}

impl Invocation {
    fn paths(&self) -> impl Iterator<Item = &PathBuf> {
        std::iter::once(&self.entry).chain(&self.imports)
    }

    fn validate(&self) -> Result<()> {
        let mut paths = BTreeSet::new();
        if !full_id(&self.revision)
            || !full_id(&self.tree)
            || !self.root.is_absolute()
            || self.root.as_os_str().as_encoded_bytes().contains(&0)
            || self.root.components().collect::<PathBuf>().as_os_str() != self.root.as_os_str()
            || self.root.components().any(|part| part == Component::ParentDir)
            || self.model.is_empty()
            || self.model.contains('\0')
            || !populated(&self.flags)
            || !populated(&self.effective_settings)
            || self.limits.work == 0
            || self.limits.seconds == 0
            || self.limits.memory_bytes == 0
            || self.paths().any(|p| !normal(p) || !paths.insert(p))
        {
            return Err(Missing("invalid invocation".into()));
        }
        Ok(())
    }
}

impl Target {
    fn validate(&self) -> Result<()> {
        self.frozen_inputs.validate()?;
        if self.sources.len() != self.frozen_inputs.paths().count() {
            return Err(Missing("incomplete source inventory".into()));
        }
        for (source, path) in self.sources.iter().zip(self.frozen_inputs.paths()) {
            if source.path.as_os_str() != Path::new("inputs").join(path).as_os_str() {
                return Err(Missing("source path mismatch".into()));
            }
            digest_syntax(&source.sha256, "source")?;
        }
        Ok(())
    }
}

fn encode(value: &impl Serialize) -> Result<Vec<u8>> {
    let bytes = serde_json::to_vec(value).map_err(|e| Missing(e.to_string()))?;
    if bytes.len() as u64 > RECORD_LIMIT {
        return Err(Missing("record too large".into()));
    }
    Ok(bytes)
}

fn decode<T: DeserializeOwned>(bytes: &[u8], origin: Origin, label: &str) -> Result<T> {
    let invalid = || origin.invalid(format!("invalid {label}"));
    let mut values = serde_json::Deserializer::from_slice(bytes).into_iter::<T>();
    let value = values.next().ok_or_else(invalid)?.map_err(|_| invalid())?;
    if bytes.first() != Some(&b'{') || values.byte_offset() != bytes.len() {
        return Err(invalid());
    }
    Ok(value)
}

fn read_record(file: File, origin: Origin, label: &str) -> Result<(Vec<u8>, Stamp)> {
    let before = stamp(file.metadata()?);
    let mut bytes = Vec::new();
    (&file).take(RECORD_LIMIT + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 > RECORD_LIMIT {
        return Err(origin.invalid(format!("{label} too large")));
    }
    if before != stamp(file.metadata()?) || before.2 != bytes.len() as u64 {
        return Err(origin.invalid(format!("{label} changed while reading")));
    }
    Ok((bytes, before))
}

fn hash_file(path: &Path, origin: Origin) -> Result<(String, Stamp)> {
    let file = open_regular(path, origin)?;
    let before = stamp(file.metadata()?);
    if before.2 > MEMBER_LIMIT {
        return Err(origin.invalid(format!("member too large: {}", path.display())));
    }
    let mut hash = Sha256::new();
    let n = io::copy(&mut (&file).take(before.2 + 1), &mut hash)?;
    if n != before.2 || stamp(file.metadata()?) != before {
        return Err(origin.invalid(format!("changed while hashing: {}", path.display())));
    }
    Ok((format!("{:x}", hash.finalize()), before))
}

fn write_new(path: &Path, bytes: &[u8]) -> Result<()> {
    let mut file = File::create_new(path)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    Ok(())
}

impl Frozen {
    /// Use a fresh private directory under a trusted parent. The harness owns
    /// cleanup of partial captures. An abandoned directory grants no authority.
    pub fn freeze(package: &Path, inputs: Invocation) -> Result<Self> {
        inputs.validate()?;
        fs::DirBuilder::new().mode(0o700).create(package)?;
        let mut sources = Vec::new();
        let mut stamps = Vec::new();
        for name in inputs.paths() {
            let file = open_regular(&inputs.root.join(name), Origin::Trusted)?;
            let before = stamp(file.metadata()?);
            let path = Path::new("inputs").join(name);
            let dest = package.join(&path);
            if let Some(parent) = dest.parent() {
                fs::create_dir_all(parent)?;
            }
            let mut copy = File::create_new(&dest)?;
            if before.2 > MEMBER_LIMIT
                || io::copy(&mut (&file).take(before.2 + 1), &mut copy)? != before.2
                || stamp(file.metadata()?) != before
            {
                return Err(Missing("unstable or oversized source".into()));
            }
            let (sha256, _) = hash_file(&dest, Origin::Trusted)?;
            sources.push(Artifact { path, sha256 });
            stamps.push(before);
        }
        Ok(Self {
            package: package.into(),
            target: Target { frozen_inputs: inputs, sources },
            stamps,
        })
    }

    /// Retain independently of the candidate for the later verify call.
    pub fn target(&self) -> &Target {
        &self.target
    }

    /// Report the invocation actually executed, including its resolved imports.
    pub fn after_exit(self, executed: &Invocation, run: Observation) -> Result<Exited> {
        executed.validate()?;
        if executed != &self.target.frozen_inputs {
            return Err(Rejected("executed invocation differs from frozen request".into()));
        }
        for ((name, source), before) in executed.paths().zip(&self.target.sources).zip(self.stamps)
        {
            let (sha, after) = hash_file(&executed.root.join(name), Origin::Trusted)?;
            if after != before || sha != source.sha256 {
                return Err(Rejected(format!("source changed: {}", name.display())));
            }
        }
        // Bind what the observer saw, even if the retained copy later changes.
        let retain = |name: &str, bytes: &[u8]| -> Result<Artifact> {
            write_new(&self.package.join(name), bytes)?;
            Ok(Artifact { path: name.into(), sha256: format!("{:x}", Sha256::digest(bytes)) })
        };
        let member = |path: &Path| -> Result<Artifact> {
            if !normal(path) {
                return Err(Rejected("unsafe retained path".into()));
            }
            let (sha256, _) = hash_file(&self.package.join(path), Origin::Member)?;
            Ok(Artifact { path: path.into(), sha256 })
        };
        let group = |paths: &[PathBuf]| paths.iter().map(|p| member(p)).collect::<Result<Vec<_>>>();
        let manifest = Manifest {
            target: self.target,
            tools: group(&run.tools)?,
            build_options: run.build_options,
            executable: member(Path::new("spock"))?,
            stdin: member(Path::new("stdin"))?,
            ordinary: member(Path::new("engine.json"))?,
            graph: member(Path::new("graph.json"))?,
            proposal: member(Path::new("fair.json"))?,
            generated_sources: group(&run.generated_sources)?,
            confirmation_objects: group(&run.confirmation_objects)?,
            audited: member(Path::new("audited.json"))?,
            stdout: retain("stdout", &run.stdout)?,
            exit: retain("exit", run.exit.to_string().as_bytes())?,
        };
        Ok(Exited { package: self.package, manifest })
    }
}

impl Manifest {
    fn inventory(&self) -> Result<BTreeMap<PathBuf, String>> {
        if self.target.validate().is_err()
            || !populated(&self.build_options)
            || self.tools.is_empty()
            || !self
                .generated_sources
                .iter()
                .any(|a| a.path == Path::new("generated/FairPastDecision.lean"))
            || !self
                .confirmation_objects
                .iter()
                .any(|a| a.path == Path::new("objects/FairPastDecision.olean"))
        {
            return Err(Rejected("incomplete manifest".into()));
        }
        let mut files = BTreeMap::new();
        let mut add = |a: &Artifact, valid: bool| {
            if !valid
                || !normal(&a.path)
                || digest_syntax(&a.sha256, "artifact").is_err()
                || files.insert(a.path.clone(), a.sha256.clone()).is_some()
            {
                return Err(Rejected(format!(
                    "invalid or duplicate artifact: {}",
                    a.path.display()
                )));
            }
            Ok(())
        };
        for (artifact, name) in [
            (&self.executable, "spock"),
            (&self.stdin, "stdin"),
            (&self.ordinary, "engine.json"),
            (&self.graph, "graph.json"),
            (&self.proposal, "fair.json"),
            (&self.audited, "audited.json"),
            (&self.stdout, "stdout"),
            (&self.exit, "exit"),
        ] {
            add(artifact, artifact.path == Path::new(name))?;
        }
        for (group, prefix) in [
            (&self.target.sources, "inputs"),
            (&self.tools, "tools"),
            (&self.generated_sources, "generated"),
            (&self.confirmation_objects, "objects"),
        ] {
            for artifact in group {
                add(
                    artifact,
                    artifact.path.starts_with(prefix) && artifact.path != Path::new(prefix),
                )?;
            }
        }
        Ok(files)
    }
}

fn compare_artifacts(
    package: &Path,
    manifest: &Manifest,
    authenticated: Option<Stamp>,
) -> Result<()> {
    let files = manifest.inventory()?;
    let mut expected: BTreeMap<_, _> = files.keys().map(|p| (p.clone(), PathBuf::new())).collect();
    if authenticated.is_some() {
        expected.insert(MANIFEST.into(), PathBuf::new());
    }
    // scan checks metadata only. The sole manifest decode uses the pinned buffer.
    let before = scan(package, &expected)?;
    if authenticated.as_ref() != before.get(Path::new(MANIFEST)) {
        return Err(Rejected("manifest changed".into()));
    }
    for (path, expected_hash) in files {
        let (actual, observed) = hash_file(&package.join(&path), Origin::Member)?;
        if before.get(&path) != Some(&observed) || actual != expected_hash {
            return Err(Rejected(format!("artifact digest mismatch: {}", path.display())));
        }
    }
    if scan(package, &expected)? != before {
        return Err(Rejected("package changed during verification".into()));
    }
    Ok(())
}

impl Exited {
    pub fn seal(self) -> Result<Sealed> {
        let bytes = encode(&self.manifest)?;
        compare_artifacts(&self.package, &self.manifest, None)?;
        write_new(&self.package.join(MANIFEST), &bytes)?;
        let record = RequestRecord {
            target: self.manifest.target,
            manifest_sha256: format!("{:x}", Sha256::digest(&bytes)),
        };
        Ok(Sealed { package: self.package, record })
    }
}

fn request_parent(path: &Path) -> &Path {
    match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    }
}

// Both the destination and the external input must be outside the package,
// including aliases on case-insensitive filesystems. Reject links on open.
fn outside(package: &Path, request: &Path) -> Result<()> {
    // Resolve aliases for classification only. Never open a resolved path
    // as authority. Check both the link's location and its destination.
    let root = fs::metadata(package)?;
    let parent = request_parent(request).canonicalize()?;
    let resolved = request.canonicalize().ok();
    for dir in std::iter::once(parent.as_path()).chain(resolved.as_deref().and_then(Path::parent)) {
        for path in dir.ancestors() {
            let meta = fs::metadata(path)?;
            if (meta.dev(), meta.ino()) == (root.dev(), root.ino()) {
                return Err(Rejected(format!("candidate-supplied request: {}", request.display())));
            }
        }
    }
    Ok(())
}

impl Sealed {
    /// Publish once in a reviewer-controlled directory. A crash before
    /// publication leaves no request, even if all package files survived.
    pub fn finalize(self, request: &Path) -> Result<()> {
        let parent = request_parent(request);
        open_path(&self.package, true, Origin::Candidate)?;
        outside(&self.package, request)?;
        let dir = open_path(parent, true, Origin::Trusted)?;
        let mut temp = NamedTempFile::new_in(parent)?;
        temp.write_all(&encode(&self.record)?)?;
        temp.as_file().sync_all()?;
        temp.persist_noclobber(request).map_err(|e| Missing(format!("publish request: {e}")))?;
        dir.sync_all()?;
        Ok(())
    }
}

fn authenticate_manifest(package: &Path, digest: &str) -> Result<(Manifest, Stamp)> {
    let (bytes, observed) = read_record(
        open_regular(&package.join(MANIFEST), Origin::Member)?,
        Origin::Member,
        "manifest",
    )?;
    stage::verify(&bytes, digest, "manifest")?;
    let manifest = decode(&bytes, Origin::Member, "manifest")?;
    Ok((manifest, observed))
}

/// An observation of intact bytes only. No model verdict or proof result.
#[derive(Debug)]
pub struct Custody(());

pub fn verify(expected: &Target, request: Option<&Path>, package: &Path) -> Result<Custody> {
    expected.validate()?;
    let expected = encode(expected)?;
    let path = request.ok_or_else(|| Missing("missing external request".into()))?;
    fs::symlink_metadata(path)?;
    outside(package, path)?;
    let file = open_regular(path, Origin::Trusted)?;
    let (bytes, _) = read_record(file, Origin::Trusted, "external request")?;
    let record: RequestRecord = decode(&bytes, Origin::Trusted, "external request")?;
    digest_syntax(&record.manifest_sha256, "manifest")?;
    record.target.validate()?;
    // Compare deterministic encodings of the typed records. This also
    // distinguishes different path spellings that Path equality normalizes.
    let target = encode(&record.target)?;
    if expected != target {
        return Err(Rejected("request target mismatch".into()));
    }
    open_path(package, true, Origin::Candidate)?;
    let (manifest, observed) = authenticate_manifest(package, &record.manifest_sha256)?;
    if encode(&manifest.target)? != target {
        return Err(Rejected("request target mismatch".into()));
    }
    compare_artifacts(package, &manifest, Some(observed))?;
    Ok(Custody(()))
}

/// Until independent reconstruction and replay exist, even intact custody
/// leaves the audit incomplete.
pub fn audit_exit(result: &Result<Custody>) -> u8 {
    match result {
        Err(Failure::Rejected(_)) => 1,
        Ok(_) | Err(Failure::Missing(_)) => 2,
    }
}
