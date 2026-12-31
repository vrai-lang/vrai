//! Single capture for the experimental compiled checker. All paths, ASTs,
//! lowering, route selection and replay use the same ordered source bytes.
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use spock_ir::Program;
use spock_types::{Constants, Disk, Entry, FileIdentity, FileIdentityError, Files, SourceRoot};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::fs::{self, File, Metadata};
use std::io::{self, Read, Write};
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};

#[path = "../../../spock_types/examples/graph/mod.rs"]
mod graph;
#[path = "../../examples/compiled_route/route.rs"]
pub(super) mod route;

const REQUEST: usize = 64 << 20;
fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

// RFC 4648 standard alphabet, padded. Only the encoder is needed on this side.
fn base64(bytes: &[u8]) -> String {
    const DIGITS: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let mut word = [0; 4];
        word[1..=chunk.len()].copy_from_slice(chunk);
        for i in 0..4 {
            let index = (u32::from_be_bytes(word) >> (18 - i * 6)) & 63;
            out.push(if i > chunk.len() { '=' } else { DIGITS[index as usize] as char });
        }
    }
    out
}

// Metadata is an additional drift check. Even after the last comparison,
// the wire can only contain the bytes read on the original descriptor.
#[derive(PartialEq, Eq)]
pub(super) struct Stamp {
    #[cfg(unix)]
    identity: (u64, u64, i64, i64),
    size: u64,
    modified: std::time::SystemTime,
}

impl Stamp {
    pub(super) fn read(meta: Metadata) -> io::Result<Self> {
        if !meta.is_file() {
            return Err(io::Error::other("expected regular file"));
        }
        Ok(Self {
            #[cfg(unix)]
            identity: (meta.dev(), meta.ino(), meta.ctime(), meta.ctime_nsec()),
            size: meta.len(),
            modified: meta.modified()?,
        })
    }
}

#[derive(Default)]
struct Capture {
    identities: RefCell<HashMap<String, FileIdentity>>,
    sources: RefCell<HashMap<String, String>>,
    stamps: RefCell<HashMap<String, Stamp>>,
    size: Cell<usize>,
    frozen: Cell<bool>,
}

impl Files for Capture {
    fn identity(&self, path: &str) -> Result<FileIdentity, FileIdentityError> {
        if let Some(identity) = self.identities.borrow().get(path) {
            return Ok(identity.clone());
        }
        if self.frozen.get() {
            return Err(FileIdentityError::Canonicalize {
                path: path.into(),
                source: io::Error::new(io::ErrorKind::NotFound, "outside the exported graph"),
            });
        }
        let id = Disk.identity(path)?;
        let failed = |source| FileIdentityError::Canonicalize { path: path.into(), source };
        let metadata = fs::symlink_metadata(id.path()).map_err(failed)?;
        if metadata.is_file() {
            self.stamps.borrow_mut().insert(path.into(), Stamp::read(metadata).map_err(failed)?);
        }
        self.identities.borrow_mut().insert(path.into(), id.clone());
        Ok(id)
    }

    fn read(&self, path: &str) -> Result<String, String> {
        if let Some(source) = self.sources.borrow().get(path) {
            return Ok(source.clone());
        }
        if self.frozen.get() {
            return Err("file outside the exported graph".into());
        }
        let id = self.identity(path).map_err(|e| e.to_string())?;
        let remaining = REQUEST * 3 / 4 - self.size.get();
        let mut options = File::options();
        options.read(true);
        #[cfg(unix)]
        options.custom_flags(libc::O_NONBLOCK | libc::O_NOFOLLOW);
        let file = options.open(path).map_err(|e| {
            #[cfg(unix)]
            if e.raw_os_error() == Some(libc::ELOOP) {
                return "source link refused".to_string();
            }
            e.to_string()
        })?;
        let stamp = file.metadata().and_then(Stamp::read).map_err(|e| e.to_string())?;
        if self.stamps.borrow().get(path) != Some(&stamp) {
            return Err("source file changed since resolution".into());
        }
        // The resolver checked containment against this canonical name.
        // Resolve the *open file*, not the name again, before reading it.
        #[cfg(target_os = "linux")]
        {
            use std::os::fd::AsRawFd;
            let opened = fs::read_link(format!("/proc/self/fd/{}", file.as_raw_fd()))
                .map_err(|e| e.to_string())?;
            if opened != id.path() {
                return Err("source identity changed before read".into());
            }
        }
        if fs::metadata(id.path()).and_then(Stamp::read).map_err(|e| e.to_string())? != stamp {
            return Err("source file changed before read".into());
        }
        let mut text = String::new();
        (&file).take(remaining as u64 + 1).read_to_string(&mut text).map_err(|e| e.to_string())?;
        if stamp != file.metadata().and_then(Stamp::read).map_err(|e| e.to_string())? {
            return Err("source changed during capture".into());
        }
        if text.len() > remaining {
            return Err("source exceeds request limit".into());
        }
        self.size.set(self.size.get() + text.len());
        self.sources.borrow_mut().insert(path.into(), text.clone());
        Ok(text)
    }
}

/// Only a valid model outside these two routes yields this error.
#[derive(Debug)]
pub(super) struct Unsupported(pub(super) String);

impl std::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Unsupported {}

pub(super) struct Snapshot {
    identities: HashMap<String, FileIdentity>,
    stamps: HashMap<String, Stamp>,
    expectation: Result<route::Expectation, route::Refusal>,
    pub(super) program: Program,
    graph: Value,
    files: Vec<(String, String)>,
}

impl Snapshot {
    // As in source_certificate::graph, use the resolver's dependency order.
    // The only source of ASTs is the exact text held by Capture.
    pub(super) fn read(entry: &str, model: &str) -> Result<Self> {
        let capture = Capture::default();
        let source = capture.read(entry).map_err(anyhow::Error::msg)?;
        let root = SourceRoot::infer_on_disk(entry)?;
        let ast = spock_syntax::parse(&source).map_err(|e| anyhow::anyhow!("{}", e.message))?;
        let used = spock_types::used_files(&ast, entry, &root, &capture)
            .map_err(|e| anyhow::anyhow!("{}", e.message))?;
        let models = spock_types::models(&ast);
        ensure!(models.iter().any(|s| s == model), "unknown model");
        // Resolve inherited model settings on the very AST we export. No
        // verdict or translation from this lowering goes into the request.
        capture.frozen.set(true);
        let input = Entry { path: entry, source: &source, root: &root, files: &capture };
        let program = spock_types::load_parsed(&ast, input, Some(model), Constants::Bound)
            .map_err(|errors| {
                anyhow::anyhow!(
                    "{:?}: cannot lower selected model: {errors:?}",
                    route::Refusal::Lowering
                )
            })?
            .program;
        ensure!(program.model.name == model, "model selection drift");
        let expectation = route::select(&ast, model).and_then(|selection| selection.bind(&program));
        let mut sources = capture.sources.into_inner();
        let mut files = Vec::new();
        let mut nodes = Vec::new();
        for (path, tree) in std::iter::once((entry.to_owned(), ast)).chain(used) {
            nodes.push(json!({"path":path,"module":root.module_of(&path),"ast":tree}));
            let bytes = sources.remove(&path).context("missing or duplicate graph path")?;
            files.push((path, bytes));
        }
        ensure!(sources.is_empty(), "unresolved extra file");
        let mut graph = json!({"entry":entry,"root":root.dir_path(),"files":nodes,"models":models,"lowered":{}});
        graph::add_closure_names(&mut graph["files"]);
        Ok(Self {
            identities: capture.identities.into_inner(),
            stamps: capture.stamps.into_inner(),
            expectation,
            graph,
            files,
            program,
        })
    }

    pub(super) fn unchanged(&self) -> Result<()> {
        for (path, identity) in &self.identities {
            ensure!(
                Disk.identity(path)? == *identity,
                "source identity changed after capture: {path}"
            );
        }
        for (path, before) in &self.stamps {
            let now = fs::metadata(path).and_then(Stamp::read).context("source disappeared")?;
            ensure!(before == &now, "source changed after capture: {path}");
        }
        Ok(())
    }

    pub(super) fn request(&self, entry: &str, model: &str) -> Result<Request<'_>> {
        let selected = self.selected()?;
        ensure!(!selected.duties().is_empty(), "missing duties");
        if let route::Scope::FullConstrained(labels) = selected.scope() {
            ensure!(!labels.is_empty(), "missing filters");
        }
        let version = selected.version() as u8;
        // Session::open_on rejects draws for both safe and violating replies.
        // Ask the same question of the selected program before starting a search.
        let random = self
            .program
            .probability_model()
            .map_err(anyhow::Error::msg)
            .context("cannot classify trace validator input")?;
        if random {
            return Err(Unsupported("reserved probability (random choice)".into()).into());
        }
        self.envelope(entry, model, version)
    }

    pub(super) fn selected(&self) -> Result<&route::Expectation> {
        use spock_ir::Temporal;
        self.expectation.as_ref().map_err(|why| {
            let m = &self.program.model;
            let reason = match m.properties.as_slice() {
                [_, _, ..] => "multiple properties",
                [_] if !m.constraints.is_empty()
                    || !m.step_constraints.is_empty()
                    || !m.step_properties.is_empty() =>
                {
                    "mixed duties"
                }
                [p] => match &p.formula {
                    Temporal::Branch(_) => "reserved branching",
                    Temporal::Probability(..) => "reserved probability",
                    f if f.contains_past() => "reserved past",
                    _ => "reserved time",
                },
                [] => match why {
                    route::Refusal::ReservedStep(_) => "reserved step properties",
                    route::Refusal::Mixed => "mixed duties",
                    _ => "unsupported settings",
                },
            };
            anyhow::Error::new(Unsupported(format!("{reason} ({why:?})")))
        })
    }

    fn envelope(&self, entry: &str, model: &str, schema_version: u8) -> Result<Request<'_>> {
        let files = self.files.iter().map(|(path, text)| Input::new(path, text)).collect();
        let mut r = Request {
            snapshot: self,
            schema_version,
            request_id: String::new(),
            entry: entry.into(),
            model: model.into(),
            files,
            graph: &self.graph,
            options: Empty {},
            limits: POLICY,
        };
        r.request_id = r.id()?;
        Ok(r)
    }

    // Also compare to the original snapshot. A self-consistent new digest and
    // request ID alone would not detect substitution underneath the same AST.
    pub(super) fn frame(&self, r: &Request<'_>) -> Result<Vec<u8>> {
        self.unchanged()?;
        ensure!(r.limits == POLICY, "request limits changed");
        ensure!(std::ptr::eq(self, r.snapshot), "snapshot changed");
        ensure!(r.schema_version == self.selected()?.version() as u8, "route version mismatch");
        ensure!(r.model == self.program.model.name, "program changed");
        ensure!(r.graph == &self.graph && self.graph["entry"] == r.entry, "graph changed");
        ensure!(r.files.len() == self.files.len(), "file count changed");
        for (file, (path, text)) in r.files.iter().zip(&self.files) {
            ensure!(file == &Input::new(path, text), "snapshot file changed: {path}");
        }
        ensure!(r.request_id == r.id()?, "request id changed");
        let mut wire = Bounded(vec![0; 4]);
        serde_json::to_writer(&mut wire, r)?;
        let size = (wire.0.len() - 4) as u32;
        wire.0[..4].copy_from_slice(&size.to_be_bytes());
        Ok(wire.0)
    }
}

struct Bounded(Vec<u8>);

impl Write for Bounded {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > REQUEST + 4 - self.0.len() {
            return Err(io::Error::other("request too large"));
        }
        self.0.extend_from_slice(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[derive(Serialize, PartialEq)]
struct Input {
    path: String,
    bytes_sha256: String,
    bytes_b64: String,
}

impl Input {
    fn new(path: &str, source: &str) -> Self {
        Self {
            path: path.into(),
            bytes_sha256: sha(source.as_bytes()),
            bytes_b64: base64(source.as_bytes()),
        }
    }
}

#[derive(Serialize)]
struct Empty {}

const POLICY: Limits =
    Limits { max_states: 100_000, max_steps: 100_000, budget: REQUEST, timeout_ms: 30_000 };

#[derive(Serialize, PartialEq)]
pub(super) struct Limits {
    pub(super) max_states: usize,
    pub(super) max_steps: usize,
    budget: usize,
    pub(super) timeout_ms: u64,
}

#[derive(Serialize)]
pub(super) struct Request<'a> {
    #[serde(skip)]
    pub(super) snapshot: &'a Snapshot,
    pub(super) schema_version: u8,
    pub(super) request_id: String,
    entry: String,
    files: Vec<Input>,
    pub(super) model: String,
    graph: &'a Value,
    options: Empty,
    pub(super) limits: Limits,
}

impl Request<'_> {
    fn id(&self) -> Result<String> {
        let files: Vec<_> = self.files.iter().map(|f| (&f.path, &f.bytes_sha256)).collect();
        let l = &self.limits;
        Ok(sha(&serde_json::to_vec(&(
            self.schema_version,
            &self.entry,
            files,
            &self.model,
            &self.options,
            (l.max_states, l.max_steps, l.budget, l.timeout_ms),
            sha(&serde_json::to_vec(self.graph)?),
        ))?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const IMPORTED: &str = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/compiled/language_coverage/imported.spock"
    );

    #[cfg(target_os = "linux")]
    #[test]
    fn import_swapped_after_resolution() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("root");
        fs::create_dir(&root)?;
        let path = root.join("bounds.spock");
        let foreign = dir.path().join("outside.spock");
        fs::write(&path, "const ceiling: Int = 1;")?;
        fs::write(&foreign, "const ceiling: Int = 2;")?;
        let name = path.to_str().context("import name")?;
        let capture = Capture::default();
        let id = capture.identity(name)?;
        assert!(id.is_within(&capture.identity(root.to_str().context("root")?)?));
        fs::remove_file(&path)?;
        std::os::unix::fs::symlink(foreign, &path)?;
        assert_eq!(capture.read(name).unwrap_err(), "source link refused");
        fs::remove_file(&path)?;
        fs::write(&path, "const ceiling: Int = 3;")?;
        assert_eq!(capture.read(name).unwrap_err(), "source file changed since resolution");
        assert!(capture.sources.borrow().is_empty());
        Ok(())
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn moved_import_directory_keeps_inode_but_changes_open_path() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("root");
        fs::create_dir(&root)?;
        let path = root.join("bounds.spock");
        fs::write(&path, "const ceiling: Int = 1;")?;
        let name = path.to_str().context("import name")?;
        let capture = Capture::default();
        capture.identity(name)?;
        let moved = dir.path().join("moved");
        fs::rename(&root, &moved)?;
        std::os::unix::fs::symlink(&moved, &root)?;
        assert_eq!(capture.read(name).unwrap_err(), "source identity changed before read");
        assert!(capture.sources.borrow().is_empty());
        Ok(())
    }

    #[test]
    fn changed_file_after_hashing() -> Result<()> {
        for target in ["entry.spock", "bounds.spock"] {
            let dir = tempfile::tempdir()?;
            let entry = dir.path().join("entry.spock");
            fs::copy(IMPORTED, &entry)?;
            fs::copy(
                std::path::Path::new(IMPORTED).with_file_name("bounds.spock"),
                dir.path().join("bounds.spock"),
            )?;
            let entry = entry.to_str().context("fixture path")?;
            let snap = Snapshot::read(entry, "below_ok")?;
            let req = snap.request(entry, "below_ok")?;
            let before = snap.frame(&req)?;
            let path = dir.path().join(target);
            let changed = dir.path().join("new");
            let content = fs::read_to_string(&path)?.replace('1', "2");
            fs::write(&changed, content)?;
            fs::rename(changed, &path)?;
            let why = snap.frame(&req).unwrap_err();
            assert_eq!(
                why.to_string(),
                format!("source changed after capture: {}", path.display())
            );
            assert_eq!(req.id()?, req.request_id);
            assert_eq!(&before[4..], serde_json::to_vec(&req)?);
            println!("REFUSED {target}: {why}");
        }
        Ok(())
    }

    #[test]
    fn substitutions_with_recomputed_identity() -> Result<()> {
        let snap = Snapshot::read(IMPORTED, "below_ok")?;
        let request = || snap.request(IMPORTED, "below_ok");
        let mut changed = request()?;
        assert_eq!(changed.files.len(), 2);
        let path = changed.files[1].path.clone();
        assert!(path.ends_with("bounds.spock"));
        changed.files[1] = Input::new(&path, "const ceiling: Int = 0;");
        changed.request_id = changed.id()?;
        assert_eq!(
            snap.frame(&changed).unwrap_err().to_string(),
            format!("snapshot file changed: {path}")
        );
        let mut graph = snap.graph.clone();
        graph["lowered"] = json!({"extra":1});
        let mut swapped = request()?;
        swapped.graph = &graph;
        swapped.request_id = swapped.id()?;
        assert_ne!(swapped.request_id, request()?.request_id);
        assert_eq!(snap.frame(&swapped).unwrap_err().to_string(), "graph changed");
        for lower in [
            (|l: &mut Limits| l.max_states -= 1) as fn(&mut Limits),
            |l| l.max_steps -= 1,
            |l| l.budget -= 1,
            |l| l.timeout_ms -= 1,
        ] {
            let mut shorter = request()?;
            lower(&mut shorter.limits);
            shorter.request_id = shorter.id()?;
            assert_ne!(shorter.request_id, request()?.request_id);
            assert_eq!(snap.frame(&shorter).unwrap_err().to_string(), "request limits changed");
        }
        let mut stale = request()?;
        stale.request_id = swapped.request_id;
        assert_eq!(snap.frame(&stale).unwrap_err().to_string(), "request id changed");
        Ok(())
    }
}
