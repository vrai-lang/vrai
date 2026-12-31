//! F0031 release inputs, before isolation, extraction or replay. The reviewer
//! supplies the release digest and controls Git (including config and storage).
//! Never use the checkout or an inherited object directory as a Lean search path.
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, BufReader, Read, Seek, Write};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::records::Component as Part;
use crate::stage::Failure::{Missing, Rejected};
use crate::stage::{self, Checked, Failure, Inputs};

type Result<T> = std::result::Result<T, Failure>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RouteId {
    Plain,
    Filtered,
    FairPast,
    FairDeadline,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Channel {
    Native,
    Constructor,
    Text,
    Json,
    Log,
    Count,
    Timeout,
    Exit,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Writer {
    pub symbol: String,
    pub channel: Channel,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Route {
    pub id: RouteId,
    pub entry: String,
    pub roots: Vec<crate::Root>,
    pub writers: Vec<Writer>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Support {
    pub symbol: String,
    pub source: PathBuf,
    pub sha256: String,
    // Outgoing edges only. A checked entry can never be an origin.
    pub may_call: Vec<String>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Release {
    pub version: u32,
    pub stage_sha256: String,
    pub commit: String,
    pub tree: String,
    pub routes: Vec<Route>,
    pub support: Vec<Support>,
}

pub enum Candidate<'a> {
    /// A directory containing objects/ and records, neither authoritative.
    Files(&'a Path),
    Checkout(&'a Path),
}

pub enum Evidence {
    Files {
        objects: stage::Staged,
        records_sha256: String,
        unreachable_changes: Vec<crate::records::Name>,
    },
    Revision(stage::Revision),
}

pub struct Prepared {
    pub checked: Checked,
    pub release: Release,
    pub evidence: Evidence,
    support: BTreeMap<PathBuf, Vec<u8>>,
}

impl Prepared {
    /// Verified support blobs from revision evidence only. Never reopen checkout files.
    pub fn support(&self, path: &Path) -> Option<&[u8]> {
        self.support.get(path).map(Vec::as_slice)
    }
}

fn hex(s: &str, size: usize) -> bool {
    s.len() == size && s.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
}

fn regular(path: &Path) -> Result<fs::File> {
    let file = fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() || meta.nlink() != 1 {
        return Err(Rejected(format!("expected regular file {}", path.display())));
    }
    Ok(file)
}

fn directory(path: &Path) -> Result<PathBuf> {
    let mut current = PathBuf::new();
    for part in path.components() {
        if !matches!(part, Component::RootDir | Component::Normal(_)) {
            return Err(Rejected(format!("unsafe candidate directory {}", path.display())));
        }
        current.push(part);
        if !fs::symlink_metadata(&current)?.is_dir() {
            return Err(Rejected(format!("expected candidate directory {}", current.display())));
        }
    }
    Ok(path.canonicalize()?)
}

fn external(root: &Path, path: &Path) -> Result<PathBuf> {
    let candidate = || Rejected(format!("candidate pin {}", path.display()));
    if path.starts_with(root) {
        return Err(candidate());
    }
    let actual = path.canonicalize().map_err(|e| Missing(format!("{}: {e}", path.display())))?;
    if actual.starts_with(root) {
        return Err(candidate());
    }
    if actual.as_os_str() != path.as_os_str() {
        return Err(Missing(format!("expected canonical pin {}", path.display())));
    }
    let meta = fs::symlink_metadata(path)?;
    if meta.nlink() != 1 {
        return Err(Rejected(format!("expected external regular file {}", path.display())));
    }
    if !meta.is_file() {
        return Err(Missing(format!("expected regular file {}", path.display())));
    }
    Ok(actual)
}

fn valid_source(path: &Path) -> bool {
    !path.as_os_str().is_empty()
        && !path.as_os_str().as_encoded_bytes().contains(&0)
        && path.components().all(|c| matches!(c, Component::Normal(_)))
        && path.components().collect::<PathBuf>().as_os_str() == path.as_os_str()
}

fn named(name: &[Part], expected: &str) -> bool {
    name.iter()
        .map(|p| match p {
            Part::Text(s) => Some(s.as_str()),
            _ => None,
        })
        .eq(expected.split('.').map(Some))
}

// Independent of candidate order. The external stage inventory must also
// bind each theorem to a project module in the authenticated baseline.
fn validate(release: &Release, checked: &Checked) -> Result<()> {
    if release.version != 1 || !hex(&release.commit, 40) || !hex(&release.tree, 40) {
        return Err(Missing("release.version/commit/tree".into()));
    }
    let mut routes = BTreeSet::new();
    let mut roots = BTreeSet::new();
    let mut symbols = BTreeSet::new();
    for r in &release.routes {
        let path = format!("routes.{:?}", r.id);
        if !routes.insert(r.id) {
            return Err(Rejected(format!("{path}: duplicate route")));
        }
        let (entry, required): (&str, &[(&str, &str)]) = match r.id {
            RouteId::Plain => (
                "F0.V11.Compiled.checkBytes",
                &[
                    ("CheckBytes", "F0.V11.Compiled.checkBytes_sound"),
                    ("Route", "F0.V11.Compiled.Routing.route_sound"),
                ],
            ),
            RouteId::Filtered => (
                "F0.V11.Compiled.checkFilteredBytes",
                &[
                    ("CheckFilteredBytes", "F0.V11.Compiled.checkFilteredBytes_sound"),
                    ("CheckFilteredBytes", "F0.V11.Compiled.filteredResult_of_ok"),
                    ("CheckConstrained", "F0.V11.Compiled.checkConstrained_sound"),
                    ("CheckConstrained", "F0.V11.Compiled.checkConstrained_exclusive"),
                ],
            ),
            _ => return Err(Rejected(format!("{path}: outside safety release"))),
        };
        if r.entry != entry {
            return Err(Rejected(format!("{path}.entry: expected {entry}")));
        }
        symbols.insert(entry);
        for root in &r.roots {
            if !roots.insert(&root.theorem) {
                return Err(Rejected(format!("{path}.roots: duplicate {:?}", root.theorem)));
            }
            if !required.iter().any(|(m, t)| named(&root.module, m) && named(&root.theorem, t)) {
                return Err(Rejected(format!(
                    "{path}.roots: exchanged {:?} {:?}",
                    root.module, root.theorem
                )));
            }
        }
        for (m, t) in required {
            if !r.roots.iter().any(|x| named(&x.module, m) && named(&x.theorem, t)) {
                return Err(Rejected(format!("{path}.roots: missing {m}/{t}")));
            }
        }
        let mut writers = BTreeSet::new();
        for w in &r.writers {
            if w.symbol.is_empty() || w.symbol.trim() != w.symbol || !writers.insert(w) {
                return Err(Rejected(format!("{path}.writers: invalid {w:?}")));
            }
        }
        use Channel::*;
        for channel in [Native, Constructor, Text, Json, Log, Count, Timeout, Exit] {
            if !r.writers.iter().any(|w| w.channel == channel) {
                return Err(Rejected(format!("{path}.writers: missing {channel:?}")));
            }
        }
    }
    for id in [RouteId::Plain, RouteId::Filtered] {
        if !routes.contains(&id) {
            return Err(Rejected(format!("routes.{id:?}: missing")));
        }
    }
    let inventory = &checked.inventory().roots;
    for root in release.routes.iter().flat_map(|r| &r.roots) {
        if !inventory.iter().any(|x| x.module == root.module && x.theorem == root.theorem) {
            return Err(Rejected(format!("stage.roots: missing {:?}", root.theorem)));
        }
    }
    if let Some(extra) = inventory.iter().find(|r| !roots.contains(&r.theorem)) {
        return Err(Rejected(format!("stage.roots: additional root {:?}", extra.theorem)));
    }
    if release.support.is_empty() {
        return Err(Rejected("support: missing inventory".into()));
    }
    let mut sources = BTreeMap::new();
    for s in &release.support {
        if sources.insert(&s.source, &s.sha256).is_some_and(|prev| prev != &s.sha256) {
            return Err(Rejected(format!("inconsistent support digest {}", s.source.display())));
        }
        if s.symbol.is_empty()
            || s.symbol.trim() != s.symbol
            || roots.iter().any(|name| named(name, &s.symbol))
            || !symbols.insert(&s.symbol)
            || !valid_source(&s.source)
        {
            return Err(Rejected(format!(
                "support.{}: invalid symbol or path {}",
                s.symbol,
                s.source.display()
            )));
        }
        if !hex(&s.sha256, 64) {
            return Err(Missing(format!("support.{}.sha256", s.symbol)));
        }
    }
    for s in &release.support {
        let mut seen = BTreeSet::new();
        for to in &s.may_call {
            if !symbols.contains(to.as_str()) || !seen.insert(to) {
                return Err(Rejected(format!("support.{} -> {to}: invalid edge", s.symbol)));
            }
        }
    }
    Ok(())
}

// Only a self-contained, quiescent repository under reviewer custody.
// Check this before *any* Git command, including the existing stage reader.
// This intentionally accepts the small config produced by plain git init.
// Configure remotes, hooks, etc. in a separate acquisition repository.
fn metadata(root: &Path) -> Result<()> {
    let dir = root.join(".git");
    if !fs::symlink_metadata(&dir).is_ok_and(|m| m.is_dir()) {
        return Err(Rejected(format!("expected real directory {}", dir.display())));
    }
    let mut pending = vec![PathBuf::new()];
    while let Some(relative) = pending.pop() {
        for item in fs::read_dir(dir.join(&relative))? {
            let item = item?;
            let path = relative.join(item.file_name());
            let kind = item.file_type()?;
            let name = path.to_string_lossy().to_ascii_lowercase();
            if !(kind.is_dir() || kind.is_file()) {
                return Err(Rejected(format!("link or special file .git/{}", path.display())));
            }
            if matches!(
                name.as_str(),
                "commondir"
                    | "config.worktree"
                    | "objects/info/alternates"
                    | "objects/info/http-alternates"
                    | "info/grafts"
                    | "info/attributes"
                    | "shallow"
                    | "modules"
            ) || (name.starts_with("hooks/") && !name.ends_with(".sample"))
                || name.ends_with(".promisor")
            {
                return Err(Rejected(format!("unsupported .git/{}", path.display())));
            }
            if kind.is_dir() {
                pending.push(path);
            }
        }
    }
    let path = dir.join("config");
    let text = fs::read_to_string(&path).map_err(|e| Rejected(format!(".git/config: {e}")))?;
    let mut lines = text.lines().map(str::trim).filter(|line| !line.is_empty());
    if lines.next() != Some("[core]") {
        return Err(Rejected("expected .git/config [core]".into()));
    }
    for line in lines {
        let lower = line.to_ascii_lowercase();
        let pair = lower.split_once('=').map(|(k, v)| (k.trim(), v.trim()));
        if !matches!(
            pair,
            Some(
                ("repositoryformatversion", "0")
                    | ("bare", "false")
                    | (
                        "logallrefupdates"
                            | "filemode"
                            | "ignorecase"
                            | "precomposeunicode"
                            | "symlinks",
                        "true" | "false"
                    )
            )
        ) {
            let key = line.split('=').next().unwrap_or_default();
            return Err(Rejected(format!("unsupported .git/config setting {key}")));
        }
    }
    Ok(())
}

fn git_command(repo: &Path) -> Command {
    let mut cmd = Command::new("git");
    cmd.current_dir(repo)
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .env("GIT_NO_REPLACE_OBJECTS", "1")
        .env("GIT_GRAFT_FILE", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_NO_LAZY_FETCH", "1")
        .env("GIT_TERMINAL_PROMPT", "0")
        .args([
            "--no-pager",
            "--no-replace-objects",
            "--literal-pathspecs",
            "--git-dir=.git",
            "--work-tree=.",
            "--no-optional-locks",
            "-c",
            "core.fsmonitor=false",
            "-c",
            "core.hooksPath=/dev/null",
        ]);
    cmd
}

fn git(repo: &Path, args: &[&str]) -> Result<Vec<u8>> {
    let out = git_command(repo).args(args).output()?;
    if !out.status.success() {
        return Err(Missing(format!(
            "{}: git {args:?}: {}",
            repo.display(),
            String::from_utf8_lossy(&out.stderr)
        )));
    }
    Ok(out.stdout)
}

fn inventory(repo: &Path, tree: &str) -> Result<BTreeMap<PathBuf, (String, String)>> {
    let mut entries: BTreeMap<PathBuf, (String, String)> = BTreeMap::new();
    for row in
        git(repo, &["ls-tree", "-r", "-z", tree])?.split(|&b| b == 0).filter(|r| !r.is_empty())
    {
        let (header, path) = std::str::from_utf8(row)
            .ok()
            .and_then(|r| r.split_once('\t'))
            .ok_or_else(|| Rejected("invalid tree path".into()))?;
        let path = Path::new(path);
        let Some((mode, id)) = header.split_once(" blob ") else {
            return Err(Rejected(format!("unsupported {header} at {}", path.display())));
        };
        if !matches!(mode, "100644" | "100755" | "120000")
            || !hex(id, 40)
            || !valid_source(path)
            || path
                .components()
                .any(|c| c.as_os_str().as_encoded_bytes().eq_ignore_ascii_case(b".git"))
            || entries.insert(path.to_owned(), (mode.into(), id.into())).is_some()
        {
            return Err(Rejected(format!("invalid tree entry {header} {}", path.display())));
        }
    }
    let mut indexed = BTreeSet::new();
    for row in git(repo, &["ls-files", "--stage", "-v", "-z"])?
        .split(|&b| b == 0)
        .filter(|r| !r.is_empty())
    {
        let (header, path) = std::str::from_utf8(row)
            .ok()
            .and_then(|r| r.split_once('\t'))
            .ok_or_else(|| Rejected("invalid index path".into()))?;
        if !header.starts_with("H ") {
            return Err(Rejected(format!("unchecked index path {path}")));
        }
        if !indexed.insert(PathBuf::from(path))
            || entries
                .get(Path::new(path))
                .is_none_or(|(mode, id)| header != format!("H {mode} {id} 0"))
        {
            return Err(Rejected(format!("index differs at {path}")));
        }
    }
    if let Some(path) = entries.keys().find(|p| !indexed.contains(*p)) {
        return Err(Rejected(format!("missing index entry {}", path.display())));
    }
    // Enumerate independently of ignore rules, the index and Git's stat cache.
    let mut pending = vec![PathBuf::new()];
    while let Some(relative) = pending.pop() {
        for item in fs::read_dir(repo.join(&relative))? {
            let item = item?;
            let path = relative.join(item.file_name());
            if path == Path::new(".git") {
                continue;
            }
            let meta = fs::symlink_metadata(item.path())?;
            if meta.is_dir() {
                if !entries
                    .range(path.clone()..)
                    .next()
                    .is_some_and(|(p, _)| p.starts_with(&path) && p != &path)
                {
                    return Err(Rejected(format!(
                        "dirty tree: extra directory {}",
                        path.display()
                    )));
                }
                pending.push(path);
                continue;
            }
            let Some((mode, _)) = entries.get(&path) else {
                return Err(Rejected(format!("dirty tree: extra {}", path.display())));
            };
            let ok = match mode.as_str() {
                "120000" => meta.is_symlink(),
                "100755" => meta.is_file() && meta.mode() & 0o111 == 0o111,
                "100644" => meta.is_file() && meta.mode() & 0o111 == 0,
                _ => false,
            };
            if !ok {
                return Err(Rejected(format!("dirty tree mode {}", path.display())));
            }
            indexed.remove(&path);
        }
    }
    if let Some(path) = indexed.first() {
        return Err(Rejected(format!("dirty tree: missing {}", path.display())));
    }
    Ok(entries)
}

// A single raw object stream avoids a process per file. The normal --batch
// format never applies attributes, textconv, or working-tree filters.
fn clean(repo: &Path, release: &Release) -> Result<()> {
    metadata(repo)?;
    for (expr, pin) in [("HEAD", &release.commit), ("HEAD^{tree}", &release.tree)] {
        if git(repo, &["rev-parse", "--verify", expr])? != format!("{pin}\n").as_bytes() {
            return Err(Rejected(format!("{}: {expr} differs from {pin}", repo.display())));
        }
    }
    let entries = inventory(repo, &release.tree)?;
    let mut requests = tempfile::tempfile()?;
    for (_, id) in entries.values() {
        writeln!(requests, "{id}")?;
    }
    requests.rewind()?;
    let mut child = git_command(repo)
        .args(["cat-file", "--batch"])
        .stdin(requests)
        .stdout(Stdio::piped())
        .spawn()?;
    let result = (|| {
        let mut stream =
            BufReader::new(child.stdout.take().ok_or_else(|| Missing("Git object stream".into()))?);
        let mut buf = [0; 16384];
        let mut other = [0; 16384];
        for (path, (mode, id)) in entries {
            let mut header = String::new();
            stream.read_line(&mut header)?;
            let mut size = header
                .trim_end()
                .strip_prefix(&format!("{id} blob "))
                .and_then(|n| n.parse::<usize>().ok())
                .ok_or_else(|| Rejected(format!("missing blob {}", path.display())))?;
            let file = repo.join(&path);
            let mut input: Box<dyn Read> = if mode == "120000" {
                Box::new(std::io::Cursor::new(
                    fs::read_link(file)?.as_os_str().as_encoded_bytes().to_vec(),
                ))
            } else {
                Box::new(regular(&file)?)
            };
            let dirty = || Rejected(format!("dirty tree bytes {}", path.display()));
            while size > 0 {
                let n = size.min(buf.len());
                stream.read_exact(&mut buf[..n])?;
                input.read_exact(&mut other[..n]).map_err(|_| dirty())?;
                if buf[..n] != other[..n] {
                    return Err(dirty());
                }
                size -= n;
            }
            if input.read(&mut other[..1])? != 0 {
                return Err(dirty());
            }
            stream.read_exact(&mut buf[..1])?;
            if buf[0] != b'\n' {
                return Err(Rejected(format!("invalid blob framing {}", path.display())));
            }
        }
        Ok(())
    })();
    if result.is_err() {
        let _ = child.kill();
    }
    let status = child.wait()?;
    result?;
    if !status.success() {
        return Err(Missing(format!("git cat-file {status}")));
    }
    Ok(())
}

/// The policy and all five stage files must be canonical absolute paths
/// outside the candidate. Only the digest supplied out of band is authoritative.
pub fn prepare(
    candidate: Candidate<'_>,
    policy: &Path,
    digest: &str,
    inputs: Inputs<'_>,
) -> Result<Prepared> {
    let root = directory(match candidate {
        Candidate::Files(dir) | Candidate::Checkout(dir) => dir,
    })?;
    if !hex(digest, 64) {
        return Err(Missing(format!("{}: release pin", policy.display())));
    }
    let mut bytes = Vec::new();
    regular(&external(&root, policy)?)?.take(16 * 1024 * 1024 + 1).read_to_end(&mut bytes)?;
    if bytes.len() > 16 * 1024 * 1024 {
        return Err(Missing(format!("oversized policy {}", policy.display())));
    }
    if format!("{:x}", Sha256::digest(&bytes)) != digest {
        return Err(Rejected(format!("{}: release pin mismatch", policy.display())));
    }
    let release: Release = serde_json::from_slice(&bytes)
        .map_err(|e| Missing(format!("{}: {e}", policy.display())))?;
    for path in
        [inputs.policy, inputs.baseline, inputs.inventory, inputs.toolchain, inputs.extractor]
    {
        external(&root, path)?;
    }
    if !hex(&release.stage_sha256, 64) {
        return Err(Missing(format!("{}: stage_sha256", policy.display())));
    }
    if inputs.policy_pin()? != release.stage_sha256 {
        return Err(Rejected(format!("{}: stage pin mismatch", inputs.policy.display())));
    }
    let checked = Checked::load(inputs)?;
    validate(&release, &checked)?;
    let mut support = BTreeMap::new();
    let evidence = match candidate {
        Candidate::Files(_) => {
            let records = root.join("records");
            let objects = checked.inspect(&root.join("objects"))?.copy()?;
            let result = checked.check_records(&records)?;
            let comparison = result.comparison?;
            if let Some(diff) = comparison.first {
                return Err(Rejected(format!("{}: {diff:?}", records.display())));
            }
            Evidence::Files {
                objects,
                records_sha256: result.sha256,
                unreachable_changes: comparison.unreachable_changes,
            }
        }
        Candidate::Checkout(_) => {
            clean(&root, &release)?;
            let revision = checked.revision(&root, &release.commit)?;
            if revision.tree() != release.tree {
                return Err(Rejected(format!("{}: staged tree mismatch", root.display())));
            }
            for s in &release.support {
                let path = s
                    .source
                    .to_str()
                    .ok_or_else(|| Rejected(format!("support.{}: invalid path", s.symbol)))?;
                let row = git(&root, &["ls-tree", "-z", &release.tree, "--", path])?;
                let blob = std::str::from_utf8(&row)
                    .ok()
                    .and_then(|r| r.strip_prefix("100644 blob "))
                    .and_then(|r| r.strip_suffix(&format!("\t{path}\0")))
                    .filter(|id| hex(id, 40))
                    .ok_or_else(|| {
                        Rejected(format!("support.{}: missing regular file {path}", s.symbol))
                    })?;
                let bytes = git(&root, &["cat-file", "blob", blob])?;
                if format!("{:x}", Sha256::digest(&bytes)) != s.sha256 {
                    return Err(Rejected(format!("support.{}: digest mismatch {path}", s.symbol)));
                }
                support.insert(s.source.clone(), bytes);
            }
            clean(&root, &release)?;
            Evidence::Revision(revision)
        }
    };
    Ok(Prepared { checked, release, evidence, support })
}
