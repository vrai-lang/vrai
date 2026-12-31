//! Pre-replay checks. The only trust anchor is the reviewer's external
//! SHA-256 of the policy. The policy pins every other input, including
//! the exact set of module rows (edges, flags and declared axioms).
//!
//! Toolchain and extractor digests describe bytes observed here. This
//! stage drops the handles. Authenticate the private mounted contents
//! again before executing either tool. Never reopen a checked path on trust.

pub mod request;

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::CString;
use std::fs::{self, File, Metadata, Permissions};
use std::io::{self, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use tempfile::TempDir;

use crate::records::{Component as Part, ModuleRow, Name, Records};
use crate::{Comparison, Inventory, compare};

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Missing(String),
    Rejected(String),
}

use crate::stage::Failure::{Missing, Rejected};

type Result<T> = std::result::Result<T, Failure>;

impl From<io::Error> for Failure {
    fn from(error: io::Error) -> Self {
        Missing(error.to_string())
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Source {
    pub module: Name,
    pub path: PathBuf,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    pub version: u32,
    pub baseline: String,
    pub inventory: String,
    pub toolchain: String,
    pub extractor: String,
    pub modules: Vec<ModuleRow>,
    /// Only these modules can be supplied by the project. All other
    /// module rows belong to the independently pinned toolchain.
    pub sources: Vec<Source>,
}

pub struct Inputs<'a> {
    pub policy: &'a Path,
    pub digest: &'a str,
    pub baseline: &'a Path,
    pub inventory: &'a Path,
    pub toolchain: &'a Path,
    pub extractor: &'a Path,
}

impl Inputs<'_> {
    pub fn policy_pin(&self) -> Result<&str> {
        digest_syntax(self.digest, "policy")?;
        Ok(self.digest)
    }
}

pub struct Checked {
    baseline: Records,
    inventory: Inventory,
    sources: BTreeMap<PathBuf, PathBuf>,
    pub baseline_sha256: String,
    pub inventory_sha256: String,
    pub toolchain_sha256: String,
    pub extractor_sha256: String,
}

fn digest_syntax(value: &str, label: &str) -> Result<()> {
    let lower_hex = |b: u8| b.is_ascii_hexdigit() && !b.is_ascii_uppercase();
    if value.len() != 64 || !value.bytes().all(lower_hex) {
        return Err(Missing(format!("invalid {label} digest")));
    }
    Ok(())
}

fn verify(bytes: &[u8], expected: &str, label: &str) -> Result<()> {
    if format!("{:x}", Sha256::digest(bytes)) != expected {
        return Err(Rejected(format!("{label} digest mismatch")));
    }
    Ok(())
}

fn pinned(path: &Path, expected: &str, label: &str) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    open_regular(path, Origin::Trusted)?.read_to_end(&mut bytes)?;
    verify(&bytes, expected, label)?;
    Ok(bytes)
}

fn object_path(name: &Name) -> Result<PathBuf> {
    let mut path = PathBuf::new();
    for part in name {
        let Part::Text(text) = part else {
            return Err(Missing(format!("numeric module component in {name:?}")));
        };
        if text.is_empty() || !text.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '\'') {
            return Err(Missing(format!("invalid module component in {name:?}")));
        }
        path.push(text);
    }
    if !path.set_extension("olean") {
        return Err(Missing("empty module".into()));
    }
    Ok(path)
}

fn sources(policy: &Policy, baseline: &Records) -> Result<BTreeMap<PathBuf, PathBuf>> {
    let mut names = BTreeSet::new();
    for row in &policy.modules {
        object_path(&row.0)?;
        if !names.insert(&row.0) {
            return Err(Missing(format!("duplicate module {:?}", row.0)));
        }
        if baseline.modules.get(&row.0) != Some(row) {
            return Err(Missing(format!("module, import or axiom mismatch {:?}", row.0)));
        }
        for (dep, ..) in &row.2 {
            if !baseline.modules.contains_key(dep) {
                return Err(Missing(format!("unexpected import {dep:?}")));
            }
        }
    }
    if names.len() != baseline.modules.len() {
        return Err(Missing("incomplete module inventory".into()));
    }
    let mut files = BTreeMap::new();
    let mut paths = BTreeSet::new();
    for Source { module, path } in &policy.sources {
        let object = object_path(module)?;
        if !names.contains(module)
            || path.as_os_str().as_encoded_bytes().contains(&0)
            || !path.ends_with(object.with_extension("lean"))
            || !path.components().all(|part| matches!(part, Component::Normal(_)))
            || path.components().collect::<PathBuf>().as_os_str() != path.as_os_str()
            || !paths.insert(path.clone())
            || files.insert(object, path.clone()).is_some()
        {
            return Err(Missing(format!("unexpected or duplicate project module {module:?}")));
        }
    }
    Ok(files)
}

impl Checked {
    pub fn load(input: Inputs<'_>) -> Result<Self> {
        let bytes = pinned(input.policy, input.policy_pin()?, "policy")?;
        let policy: Policy = serde_json::from_slice(&bytes).map_err(|e| Missing(e.to_string()))?;
        drop(bytes);
        if policy.version != 1 {
            return Err(Missing("unsupported policy version".into()));
        }
        digest_syntax(&policy.baseline, "baseline")?;
        digest_syntax(&policy.inventory, "inventory")?;
        digest_syntax(&policy.toolchain, "toolchain")?;
        digest_syntax(&policy.extractor, "extractor")?;
        let retained = pinned(input.baseline, &policy.baseline, "baseline")?;
        let selection = pinned(input.inventory, &policy.inventory, "inventory")?;
        pinned(input.extractor, &policy.extractor, "extractor")?;
        // The trusted toolchain archive can be much larger than the records.
        let mut hash = Sha256::new();
        io::copy(&mut open_regular(input.toolchain, Origin::Trusted)?, &mut hash)?;
        if format!("{:x}", hash.finalize()) != policy.toolchain {
            return Err(Rejected("toolchain digest mismatch".into()));
        }

        let text = std::str::from_utf8(&retained).map_err(|e| Missing(e.to_string()))?;
        let baseline = Records::parse(text).map_err(Missing)?;
        drop(retained);
        let inventory: Inventory =
            serde_json::from_slice(&selection).map_err(|e| Missing(e.to_string()))?;
        drop(selection);
        compare(&baseline, &inventory, &baseline).map_err(Missing)?;
        let sources = sources(&policy, &baseline)?;
        for root in &inventory.roots {
            if !sources.contains_key(&object_path(&root.module)?) {
                return Err(Missing(format!("missing project root {:?}", root.module)));
            }
        }
        Ok(Self {
            baseline,
            inventory,
            sources,
            baseline_sha256: policy.baseline,
            inventory_sha256: policy.inventory,
            toolchain_sha256: policy.toolchain,
            extractor_sha256: policy.extractor,
        })
    }

    pub fn inventory(&self) -> &Inventory {
        &self.inventory
    }

    /// These rows can reject a submission. Only an isolated extraction on
    /// the staged bytes could bind them to the actual objects.
    pub fn check_records(&self, path: &Path) -> Result<RecordCheck> {
        let mut bytes = Vec::new();
        open_regular(path, Origin::Candidate)?.read_to_end(&mut bytes)?;
        let sha256 = format!("{:x}", Sha256::digest(&bytes));
        let comparison = self.compare_bytes(bytes);
        Ok(RecordCheck { sha256, comparison })
    }

    fn compare_bytes(&self, bytes: Vec<u8>) -> Result<Comparison> {
        let text = std::str::from_utf8(&bytes).map_err(|e| Rejected(e.to_string()))?;
        let candidate = Records::parse(text).map_err(Rejected)?;
        drop(bytes);
        compare(&self.baseline, &self.inventory, &candidate).map_err(Rejected)
    }
}

/// A complete read has an identity even if decoding or comparison fails.
pub struct RecordCheck {
    pub sha256: String,
    pub comparison: Result<Comparison>,
}

#[derive(Clone, Copy)]
enum Origin {
    Trusted,
    Candidate,
    // Once a directory was supplied, a missing member violates its inventory.
    Member,
}

impl Origin {
    fn invalid(self, reason: String) -> Failure {
        match self {
            Self::Trusted => Missing(reason),
            Self::Candidate | Self::Member => Rejected(reason),
        }
    }
}

// Open each component relative to a retained directory descriptor. No
// intermediate symlink, trailing symlink or blocking FIFO is followed.
fn open_path(path: &Path, directory: bool, origin: Origin) -> Result<File> {
    let mut dir = File::open(if path.is_absolute() { "/" } else { "." })?;
    let mut parts = path.components().peekable();
    while let Some(part) = parts.next() {
        let name = match part {
            Component::RootDir | Component::CurDir => continue,
            Component::Normal(name) => name,
            _ => return Err(origin.invalid(format!("unsafe path {}", path.display()))),
        };
        let name =
            CString::new(name.as_encoded_bytes()).map_err(|e| origin.invalid(e.to_string()))?;
        let mut flags = libc::O_RDONLY | libc::O_CLOEXEC | libc::O_NOFOLLOW | libc::O_NONBLOCK;
        if directory || parts.peek().is_some() {
            flags |= libc::O_DIRECTORY;
        }
        // SAFETY: name is NUL-terminated, dir lives through the call, and
        // O_CREAT is absent. A successful openat gives us one owned fd.
        let fd = unsafe { libc::openat(dir.as_raw_fd(), name.as_ptr(), flags) };
        if fd < 0 {
            let e = io::Error::last_os_error();
            let message = format!("{}: {e}", path.display());
            return Err(match e.raw_os_error() {
                Some(libc::ELOOP | libc::ENOTDIR) => origin.invalid(message),
                Some(libc::ENOENT) if matches!(origin, Origin::Member) => Rejected(message),
                _ => Missing(message),
            });
        }
        // SAFETY: checked the return value above and transfer ownership once.
        dir = unsafe { File::from_raw_fd(fd) };
    }
    Ok(dir)
}

fn open_regular(path: &Path, origin: Origin) -> Result<File> {
    let file = open_path(path, false, origin)?;
    let meta = file.metadata()?;
    if !meta.is_file() || meta.nlink() != 1 {
        let reason = format!("expected a regular file with one link {}", path.display());
        return Err(origin.invalid(reason));
    }
    Ok(file)
}

#[derive(PartialEq, Eq)]
struct Stamp(u64, u64, u64, i64, i64, i64, i64);

fn stamp(m: Metadata) -> Stamp {
    Stamp(m.dev(), m.ino(), m.len(), m.mtime(), m.mtime_nsec(), m.ctime(), m.ctime_nsec())
}

type Snapshot = BTreeMap<PathBuf, Stamp>;

fn scan(root: &Path, expected: &BTreeMap<PathBuf, PathBuf>) -> Result<Snapshot> {
    let mut dirs = BTreeSet::new();
    for file in expected.keys() {
        dirs.extend(file.ancestors().skip(1));
    }
    let mut snapshot = Snapshot::new();
    for dir in &dirs {
        let path = root.join(dir);
        let opened = open_path(&path, true, Origin::Member)?;
        let before = stamp(opened.metadata()?);
        for entry in fs::read_dir(&path)? {
            let entry = entry?;
            let rel = dir.join(entry.file_name());
            if dirs.contains(rel.as_path()) && entry.file_type()?.is_dir() {
                continue;
            }
            if !expected.contains_key(&rel) || !entry.file_type()?.is_file() {
                return Err(Rejected(format!("unexpected object or link {}", rel.display())));
            }
            let file = open_regular(&entry.path(), Origin::Member)?;
            if snapshot.insert(rel, stamp(file.metadata()?)).is_some() {
                return Err(Rejected("duplicate object".into()));
            }
        }
        if stamp(open_path(&path, true, Origin::Member)?.metadata()?) != before {
            return Err(Rejected("object directory changed".into()));
        }
        snapshot.insert(dir.to_path_buf(), before);
    }
    for file in expected.keys() {
        if !snapshot.contains_key(file) {
            return Err(Rejected(format!("missing module {}", file.display())));
        }
    }
    Ok(snapshot)
}

pub struct ObjectPlan<'a> {
    checked: &'a Checked,
    root: PathBuf,
    before: Snapshot,
}

impl Checked {
    pub fn inspect<'a>(&'a self, root: &Path) -> Result<ObjectPlan<'a>> {
        // A missing input directory is incomplete. A supplied directory
        // lacking an expected module is a counterexample to the inventory.
        open_path(root, true, Origin::Candidate)?;
        let before = scan(root, &self.sources)?;
        Ok(ObjectPlan { checked: self, root: root.to_owned(), before })
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct Artifact {
    pub path: PathBuf,
    pub sha256: String,
}

/// Modes 0400/0500 do not stop the same UID or a live hostile writer.
/// Wait for all builder processes to exit before scanning. The checker
/// must use a separate namespace with OS-enforced read-only mounts.
pub struct Staged {
    root: TempDir,
    dirs: Vec<File>,
    artifacts: Vec<Artifact>,
}

impl Staged {
    fn new() -> Result<Self> {
        Ok(Self { root: tempfile::tempdir()?, dirs: Vec::new(), artifacts: Vec::new() })
    }

    pub fn path(&self) -> &Path {
        self.root.path()
    }

    pub fn artifacts(&self) -> &[Artifact] {
        &self.artifacts
    }

    fn put(&mut self, relative: &Path, mut input: impl Read) -> Result<String> {
        let path = self.path().join(relative);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        let mut output = File::create_new(&path)?;
        let mut hash = Sha256::new();
        let mut buffer = [0; 32768];
        loop {
            let n = input.read(&mut buffer)?;
            if n == 0 {
                break;
            }
            let chunk = buffer.get(..n).ok_or_else(|| Rejected("invalid read length".into()))?;
            hash.update(chunk);
            output.write_all(chunk)?;
        }
        output.set_permissions(Permissions::from_mode(0o400))?;
        let sha256 = format!("{:x}", hash.finalize());
        self.artifacts.push(Artifact { path: relative.to_owned(), sha256: sha256.clone() });
        Ok(sha256)
    }

    fn seal(mut self) -> Result<Self> {
        let mut dirs = BTreeSet::new();
        for artifact in &self.artifacts {
            dirs.extend(artifact.path.ancestors().skip(1));
        }
        for dir in dirs.into_iter().rev() {
            let handle = File::open(self.path().join(dir))?;
            handle.set_permissions(Permissions::from_mode(0o500))?;
            self.dirs.push(handle);
        }
        Ok(self)
    }
}

impl Drop for Staged {
    fn drop(&mut self) {
        // Restore directory access for TempDir cleanup by descriptor.
        for dir in &self.dirs {
            let _ = dir.set_permissions(Permissions::from_mode(0o700));
        }
    }
}

impl ObjectPlan<'_> {
    pub fn copy(self) -> Result<Staged> {
        let mut staged = Staged::new()?;
        for rel in self.checked.sources.keys() {
            let path = self.root.join(rel);
            let changed = || Rejected(format!("changed during copy: {}", rel.display()));
            let file = open_regular(&path, Origin::Member)?;
            let original = stamp(file.metadata()?);
            if self.before.get(rel) != Some(&original) {
                return Err(changed());
            }
            let digest = staged.put(rel, file.take(original.2))?;
            let again = open_regular(&path, Origin::Member)?;
            let mut hash = Sha256::new();
            let size = io::copy(&mut again.take(original.2.saturating_add(1)), &mut hash)?;
            if size != original.2 || digest != format!("{:x}", hash.finalize()) {
                return Err(changed());
            }
        }
        let changed = || Rejected("object set changed during copy".into());
        if scan(&self.root, &self.checked.sources)? != self.before {
            return Err(changed());
        }
        staged.seal()
    }
}

// Revision inputs are selected Git blobs, never a caller's build directory.
// Keep this type separate from staged objects until an isolated builder exists.
pub struct Revision {
    commit: String,
    tree: String,
    sources: Staged,
}

impl Revision {
    pub fn commit(&self) -> &str {
        &self.commit
    }

    pub fn tree(&self) -> &str {
        &self.tree
    }

    pub fn sources(&self) -> &Staged {
        &self.sources
    }
}

fn git(repo: &Path, args: &[&str]) -> Result<Vec<u8>> {
    let result = Command::new("git")
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_NO_LAZY_FETCH", "1")
        .env("GIT_TERMINAL_PROMPT", "0")
        .current_dir(repo)
        .arg("--no-pager")
        .args(["--git-dir=.git", "--no-replace-objects", "--literal-pathspecs"])
        .args(args)
        .output()?;
    if !result.status.success() {
        return Err(Missing(String::from_utf8_lossy(&result.stderr).into_owned()));
    }
    Ok(result.stdout)
}

fn full_id(id: &str) -> bool {
    id.len() == 40 && id.bytes().all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
}

impl Checked {
    /// The reviewer must control this repository, including local config,
    /// worktree gitfile destinations and object alternates. Git reads raw
    /// objects here without independently rehashing the object database.
    pub fn revision(&self, repo: &Path, commit: &str) -> Result<Revision> {
        if !full_id(commit) {
            return Err(Missing("expected a full commit id".into()));
        }
        open_path(repo, true, Origin::Trusted)?;
        let git_dir = fs::symlink_metadata(repo.join(".git"))?;
        if !git_dir.is_dir() && !git_dir.is_file() {
            return Err(Missing("expected a Git directory or worktree gitfile".into()));
        }
        if git(repo, &["cat-file", "-t", commit])? != b"commit\n" {
            return Err(Rejected("revision is not a commit".into()));
        }
        let raw = git(repo, &["cat-file", "commit", commit])?;
        let tree = raw
            .split(|b| *b == b'\n')
            .next()
            .and_then(|line| line.strip_prefix(b"tree "))
            .and_then(|id| std::str::from_utf8(id).ok())
            .filter(|id| full_id(id))
            .ok_or_else(|| Rejected("invalid commit tree".into()))?;
        let mut sources = Staged::new()?;
        for (object, path) in &self.sources {
            let path = path.to_str().ok_or_else(|| Missing("invalid source path".into()))?;
            let row = git(repo, &["ls-tree", "-z", "--full-tree", tree, "--", path])?;
            let row = std::str::from_utf8(&row).map_err(|e| Rejected(e.to_string()))?;
            let blob = row
                .strip_prefix("100644 blob ")
                .and_then(|s| s.strip_suffix(&format!("\t{path}\0")))
                .filter(|id| full_id(id))
                .ok_or_else(|| Rejected(format!("missing or nonregular source {path}")))?;
            let bytes = git(repo, &["cat-file", "blob", blob])?;
            sources.put(&object.with_extension("lean"), bytes.as_slice())?;
        }
        Ok(Revision { commit: commit.into(), tree: tree.into(), sources: sources.seal()? })
    }
}
