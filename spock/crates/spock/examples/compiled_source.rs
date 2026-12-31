//! Experimental compiled source transport. No ordinary checker or fallback.
//! Usage: compiled_source CHECKER SHA256 ENTRY MODEL
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use spock_engine::trace::{Outcome as Replay, Session};
use spock_ir::{Event, Program, Seen, Ty, Value as IrValue};
use spock_types::{Constants, Disk, Entry, FileIdentity, FileIdentityError, Files, SourceRoot};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::fs::{self, File};
use std::io::{self, Read, Write};
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

#[path = "trace_values/collections.rs"]
mod collections;
#[path = "../../spock_types/examples/graph/mod.rs"]
mod graph;
#[path = "compiled_native/joint.rs"]
mod joint;
#[path = "compiled_native/refine.rs"]
mod refine;
use joint::{filtered, projected};
// The reviewed example is also a crate root. Its standalone main and
// private copy of collections are unused here. Its replay module refers
// to our root bindings, including the very same route and state types.
#[allow(dead_code)]
#[path = "compiled_family/main.rs"]
mod family;
#[path = "compiled_step/step.rs"]
mod step;
#[allow(dead_code)]
#[path = "compiled_type_join/main.rs"]
mod type_join;
const COMPOSITION: u8 = 5;
pub use family::route;
use family::{State, plan};

const MAX_BYTES: usize = REPLY;

const REQUEST: usize = 64 << 20;
const REPLY: usize = 16 << 20;
const STATEMENT: &str = "SourceStatementV11.Claim";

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

#[derive(Default)]
struct Capture {
    identities: RefCell<HashMap<String, FileIdentity>>,
    sources: RefCell<HashMap<String, String>>,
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
        let remaining = REQUEST * 3 / 4 - self.size.get();
        let mut text = String::new();
        File::open(path)
            .and_then(|f| f.take(remaining as u64 + 1).read_to_string(&mut text))
            .map_err(|e| e.to_string())?;
        if text.len() > remaining {
            return Err("source exceeds request limit".into());
        }
        self.size.set(self.size.get() + text.len());
        self.sources.borrow_mut().insert(path.into(), text.clone());
        Ok(text)
    }
}

enum Selection<'a> {
    Projected(Box<projected::Plan<'a>>),
    Source(route::Expectation),
    Family(plan::Plan<'a>),
    Composition,
    Refine,
    Joint(joint::Route, Box<joint::Reply>),
    Filtered(Box<filtered::Plan>),
    Step,
}

impl Selection<'_> {
    fn version(&self) -> u8 {
        match self {
            Self::Projected(p) => p.version(),
            Self::Source(base) => base.version() as u8,
            Self::Family(_) => family::VERSION,
            Self::Composition => COMPOSITION,
            Self::Step => 4,
            Self::Refine => 7,
            Self::Joint(route, _) => *route as u8,
            Self::Filtered(_) => filtered::VERSION,
        }
    }
}

// Only source declarations reached from this lowering may request
// specialization. Match by file and span, never by an unqualified method
// name shared by two modules. Follow calls, action binds and constants once.
fn reached(p: &Program) -> std::collections::HashSet<spock_ir::Span> {
    use spock_ir::{ActionId, ConstId, ExprKind, FnId};
    #[derive(Clone, Copy, Eq, Hash, PartialEq)]
    enum Work {
        Function(FnId),
        Action(ActionId),
        Constant(ConstId),
    }
    let m = &p.model;
    let mut todo = vec![Work::Action(m.init), Work::Action(m.next)];
    todo.extend(
        m.invariants.iter().chain(&m.assumptions).chain(&m.terminal).copied().map(Work::Function),
    );
    let mut seen = std::collections::HashSet::new();
    let mut spans = std::collections::HashSet::new();
    while let Some(item) = todo.pop() {
        if !seen.insert(item) {
            continue;
        }
        let mut visit = |expr: &spock_ir::Expr| match expr.kind {
            ExprKind::Call(id, _) => todo.push(Work::Function(id)),
            ExprKind::Enabled(id, _) => todo.push(Work::Action(id)),
            ExprKind::Const(id) => todo.push(Work::Constant(id)),
            _ => {}
        };
        match item {
            Work::Function(id) => {
                if let Some(f) = p.fns.get(id.index()) {
                    spans.insert(f.span);
                    f.body.visit(&mut visit);
                }
            }
            Work::Action(id) => {
                if let Some(a) = p.actions.get(id.index()) {
                    spans.insert(a.span);
                    let mut binds = Vec::new();
                    a.body.visit(&mut visit, &mut |id| binds.push(Work::Action(id)));
                    todo.extend(binds);
                }
            }
            Work::Constant(id) => {
                if let Some(c) = p.consts.get(id.index()) {
                    spans.insert(c.span);
                    if let Some(e) = &c.value {
                        spans.insert(e.span);
                        e.visit(&mut visit);
                    }
                }
            }
        }
    }
    spans
}

// Specialize.Free.first on the original expressions. Formula bodies
// only participate in Free.unnamed. A pipe or typed let is not a localClosure.
fn specialization<'a>(
    root: &Value,
    temporal: bool,
    free: &HashMap<&'a str, &'a spock_syntax::ast::FnItem>,
) -> Option<&'static str> {
    use spock_syntax::ast::{FnKind, TypeExprKind};
    fn ident(e: &Value) -> Option<&str> {
        let [id] = e["kind"]["Path"]["segments"].as_array()?.as_slice() else { return None };
        id["text"].as_str()
    }
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            Value::Array(a) => stack.extend(a),
            Value::Object(o) => {
                if o.contains_key("GenericPath")
                    || ident(node)
                        .and_then(|x| free.get(x))
                        .is_some_and(|f| !f.type_params.is_empty())
                {
                    return Some("generic reference");
                }
                if !temporal {
                    let binding = &node["Let"];
                    if binding["ty"].is_null()
                        && binding["value"]["kind"]["Closure"]["style"] == "Fn"
                    {
                        return Some("local function");
                    }
                    if let Some(f) = ident(&node["Call"]["callee"]).and_then(|x| free.get(x))
                        && matches!(f.kind, FnKind::Fn)
                        && !f.is_spec
                        && f.self_param.is_none()
                        && (matches!(f.ret.kind, TypeExprKind::Fn { .. })
                            || f.params
                                .iter()
                                .any(|p| matches!(p.ty.kind, TypeExprKind::Fn { .. })))
                    {
                        return Some("higher-order call");
                    }
                    let method = &node["Method"];
                    if matches!(
                        method["method"]["text"].as_str(),
                        Some("all" | "any" | "fold" | "map")
                    ) && method["args"].as_array().is_some_and(|args| {
                        args.iter().any(|arg| {
                            let v = &arg["value"];
                            v["kind"].get("Closure").is_some()
                                || ident(v).is_some_and(|x| free.contains_key(x))
                        })
                    }) {
                        return Some("collection callback");
                    }
                }
                stack.extend(o.values());
            }
            _ => {}
        }
    }
    None
}

struct Snapshot {
    started: Instant,
    trees: Vec<(String, spock_syntax::ast::File)>,
    program: Program,
    graph: Value,
    files: Vec<(String, String)>,
}

impl Snapshot {
    // As in source_certificate::graph, use the resolver's dependency order.
    // The only source of ASTs is the exact text held by Capture.
    fn read(entry: &str, model: &str) -> Result<Self> {
        let started = Instant::now();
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
            .map_err(|errors| anyhow::anyhow!("cannot lower selected model: {errors:?}"))?
            .program;
        ensure!(program.model.name == model, "model selection drift");
        let mut sources = capture.sources.into_inner();
        let mut files = Vec::new();
        let mut nodes = Vec::new();
        let trees: Vec<_> = std::iter::once((entry.to_owned(), ast)).chain(used).collect();
        for (path, tree) in &trees {
            nodes.push(json!({"path":path,"module":root.module_of(path),"ast":tree}));
            let bytes = sources.remove(path).context("missing or duplicate graph path")?;
            files.push((path.to_owned(), bytes));
        }
        ensure!(sources.is_empty(), "unresolved extra file");
        let mut graph = json!({"entry":entry,"root":root.dir_path(),"files":nodes,"models":models,"lowered":{}});
        graph::add_closure_names(&mut graph["files"]);
        Ok(Self { started, trees, graph, files, program })
    }

    // Check only the selected chain for handler settings, including
    // inherited ones. A declaration in a sibling model is never a root.
    fn composition(
        &self,
        ast: &spock_syntax::ast::File,
    ) -> Result<Option<&'static str>, route::Refusal> {
        use spock_syntax::ast::{Item, ModelEntry, TypeExprKind};
        let mut name = Some(self.program.model.name.as_str());
        let mut seen = std::collections::HashSet::new();
        let mut bound = false;
        while let Some(current) = name {
            if !seen.insert(current) {
                return Err(route::Refusal::Cycle);
            }
            let m = ast
                .items
                .iter()
                .find_map(|i| match i {
                    Item::Model(m) if m.name.text == current => Some(m),
                    _ => None,
                })
                .ok_or(route::Refusal::Model)?;
            for e in &m.entries {
                match e {
                    ModelEntry::Type { .. } => bound = true,
                    ModelEntry::Set { key, .. }
                        if matches!(
                            key.text.as_str(),
                            "constraints" | "step_constraints" | "properties" | "step_properties"
                        ) =>
                    {
                        return Ok(None);
                    }
                    _ => {}
                }
            }
            name = m.base.as_ref().map(|b| b.text.as_str());
        }
        if bound {
            return Ok(Some("selected type binding"));
        }
        let live = reached(&self.program);
        let files = self.graph["files"].as_array().ok_or(route::Refusal::Shape)?;
        if files.len() != self.trees.len() {
            return Err(route::Refusal::Shape);
        }
        for ((path, tree), file) in self.trees.iter().zip(files) {
            let Some(index) = self.program.files.iter().position(|p| p == path) else { continue };
            let active = |span: spock_syntax::Span| {
                live.contains(&spock_ir::Span { file: index as u32, lo: span.lo, hi: span.hi })
            };
            let free: HashMap<_, _> = tree
                .items
                .iter()
                .filter_map(|i| match i {
                    Item::Fn(f) => Some((f.name.text.as_str(), f)),
                    _ => None,
                })
                .collect();
            let check = |f: &spock_syntax::ast::FnItem, raw: &Value| {
                if !active(f.span) {
                    return None;
                }
                if !f.type_params.is_empty() {
                    return Some("generic function");
                }
                let temporal = matches!(&f.ret.kind, TypeExprKind::Path(p, args)
                    if args.is_empty() && matches!(p.segments.as_slice(), [x] if matches!(x.text.as_str(), "Temporal" | "Fairness")));
                specialization(&raw["body"], temporal, &free)
            };
            for (i, item) in tree.items.iter().enumerate() {
                let raw = &file["ast"]["items"][i];
                let why = match item {
                    Item::Fn(f) => check(f, &raw["Fn"]),
                    Item::Impl(imp) => imp.items.iter().enumerate().find_map(|(k, f)| {
                        if imp.trait_path.is_some() && active(f.span) {
                            return Some("trait implementation");
                        }
                        check(f, &raw["Impl"]["items"][k])
                    }),
                    Item::Const(c) if active(c.span) && c.value.is_some() => {
                        specialization(&raw["Const"]["value"], false, &free)
                    }
                    Item::Model(m) if seen.contains(m.name.text.as_str()) && index == 0 => {
                        m.entries.iter().enumerate().find_map(|(k, e)| match e {
                            ModelEntry::Const { value, .. } if active(value.span) => {
                                specialization(
                                    &raw["Model"]["entries"][k]["Const"]["value"],
                                    false,
                                    &free,
                                )
                            }
                            _ => None,
                        })
                    }
                    _ => None,
                };
                if why.is_some() {
                    return Ok(why);
                }
            }
        }
        Ok(None)
    }

    // Partition before any checker launch. Never try a second selector on refusal.
    // A projected request cannot become a full constrained answer.
    fn filtered_properties(&self) -> bool {
        filtered::select(self) && projected::select(self).is_none()
    }

    fn select(&self) -> Result<Selection<'_>, route::Refusal> {
        let model = &self.program.model;
        let (_, ast) = self.trees.first().ok_or(route::Refusal::Model)?;
        if let Some(p) = projected::select(self) {
            return p.map(Box::new).map(Selection::Projected);
        }
        if !model.properties.is_empty() {
            return plan::derive(ast, &model.name, &self.program).map(Selection::Family);
        }
        if model.constraints.is_empty()
            && model.step_constraints.is_empty()
            && model.step_properties.is_empty()
            && self.composition(ast)?.is_some()
        {
            return Ok(Selection::Composition);
        }
        route::select(ast, &model.name)?.bind(&self.program).map(Selection::Source)
    }

    fn request(&self, entry: &str, model: &str) -> Result<Request<'_>> {
        let selection = self.selected()?;
        // Session::open_on rejects draws for both safe and violating replies.
        // Ask the same question of the selected program before starting a search.
        let random = self
            .program
            .probability_model()
            .map_err(anyhow::Error::msg)
            .context("cannot classify trace validator input")?;
        ensure!(!random, "unsupported route: reserved probability (random choice)");
        self.prepare(entry, model, selection)
    }

    fn selected(&self) -> Result<Selection<'_>> {
        use spock_ir::Temporal;
        self.select().map_err(|why| {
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
                    Temporal::Branch(_) => "branching",
                    Temporal::Probability(..) => "reserved probability",
                    f if f.contains_past() => "past",
                    _ => "time",
                },
                [] => match why {
                    route::Refusal::ReservedStep(_) => "step properties",
                    route::Refusal::Mixed => "mixed duties",
                    _ => "unsupported settings",
                },
            };
            anyhow::anyhow!("unsupported route: {reason} ({why:?})")
        })
    }

    #[cfg(all(test, unix))]
    fn envelope(&self, entry: &str, model: &str, schema_version: u8) -> Result<Request<'_>> {
        let mut r = self.request(entry, model)?;
        r.schema_version = schema_version;
        r.request_id = r.id()?;
        Ok(r)
    }

    fn joint(&self, entry: &str, model: &str, route: joint::Route) -> Result<Request<'_>> {
        let expected = route.bind(self).context("unsupported route: joint source binding")?;
        self.prepare(entry, model, Selection::Joint(route, Box::new(expected)))
    }

    fn prepare<'a>(
        &'a self,
        entry: &str,
        model: &str,
        selection: Selection<'a>,
    ) -> Result<Request<'a>> {
        let schema_version = selection.version();
        let files = self.files.iter().map(|(path, text)| Input::new(path, text)).collect();
        let mut r = Request {
            snapshot: self,
            selection,
            composition: None,
            schema_version,
            request_id: String::new(),
            entry: entry.into(),
            model: model.into(),
            files,
            graph: &self.graph,
            options: Empty {},
            limits: Limits {
                max_states: 100_000,
                max_steps: 100_000,
                budget: REQUEST,
                timeout_ms: 30_000,
            },
        };
        if matches!(schema_version, family::VERSION | COMPOSITION | 6 | 8 | 9 | filtered::VERSION)
            || matches!(r.selection, Selection::Projected(_))
        {
            r.limits.max_states = r.limits.max_states.min(10_000);
            r.limits.max_steps = r.limits.max_steps.min(10_000);
        }
        if matches!(r.selection, Selection::Joint(..) | Selection::Filtered(_)) {
            ensure!((1..=30000).contains(&r.limits.timeout_ms), "joint timeout");
        }
        r.request_id = r.id()?;
        if matches!(r.selection, Selection::Composition) {
            r.composition = Some(
                type_join::Plan::bind(&self.trees, &self.program, &r.request_id)
                    .context("unsupported route: composition source binding")?
                    .bounded(r.limits.max_states, r.limits.max_steps, r.limits.timeout_ms),
            );
        }
        Ok(r)
    }

    // Also compare to the original snapshot. A self-consistent new digest and
    // request ID alone would not detect substitution underneath the same AST.
    fn frame(&self, r: &Request<'_>) -> Result<Vec<u8>> {
        ensure!(std::ptr::eq(self, r.snapshot), "snapshot changed");
        ensure!(r.schema_version == r.selection.version(), "route version mismatch");
        ensure!(
            r.composition.is_some() == matches!(r.selection, Selection::Composition),
            "composition plan mismatch"
        );
        if let Selection::Family(plan) = &r.selection {
            ensure!(std::ptr::eq(&self.program, plan.program), "family program changed");
        }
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

#[derive(Serialize)]
struct Limits {
    max_states: usize,
    max_steps: usize,
    budget: usize,
    timeout_ms: u64,
}

#[derive(Serialize)]
struct Request<'a> {
    #[serde(skip)]
    snapshot: &'a Snapshot,
    #[serde(skip)]
    selection: Selection<'a>,
    #[serde(skip)]
    composition: Option<type_join::Plan<'a>>,
    schema_version: u8,
    request_id: String,
    entry: String,
    files: Vec<Input>,
    model: String,
    graph: &'a Value,
    options: Empty,
    limits: Limits,
}

impl Request<'_> {
    fn id(&self) -> Result<String> {
        let files: Vec<_> = self.files.iter().map(|f| (&f.path, &f.bytes_sha256)).collect();
        let l = &self.limits;
        let digest = sha(&serde_json::to_vec(&(
            self.schema_version,
            &self.entry,
            files,
            &self.model,
            &self.options,
            (l.max_states, l.max_steps, l.budget, l.timeout_ms),
        ))?);
        if matches!(
            self.selection,
            Selection::Joint(..) | Selection::Refine | Selection::Filtered(_)
        ) {
            let mut hash = Sha256::new();
            serde_json::to_writer(&mut hash, &(digest, self.graph))?;
            return Ok(format!("{:x}", hash.finalize()));
        }
        Ok(digest)
    }
}

struct Checker {
    home: tempfile::TempDir,
    path: PathBuf,
}

impl Checker {
    // Hash the very copy we will run. A caller-provided digest binds a build,
    // not its provenance, semantics or dynamic libraries.
    fn pin(program: &Path, expected: &str) -> Result<Self> {
        let home = tempfile::tempdir()?;
        #[cfg(unix)]
        fs::set_permissions(home.path(), fs::Permissions::from_mode(0o700))?;
        let path = home.path().canonicalize()?.join("checker");
        fs::create_dir(home.path().join("empty"))?;
        let mut file = File::create_new(&path)?;
        let copy = Instant::now();
        io::copy(&mut File::open(program)?, &mut file)?;
        drop(file);
        let copy_us = copy.elapsed().as_micros();
        let hashing = Instant::now();
        let mut hash = Sha256::new();
        let size = io::copy(&mut File::open(&path)?, &mut hash)?;
        ensure!(format!("{:x}", hash.finalize()) == expected, "program digest mismatch");
        #[cfg(unix)]
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))?;
        eprintln!("copy_us={copy_us} hash_us={}", hashing.elapsed().as_micros());
        eprintln!("checker bytes={size} sha256={expected}");
        Ok(Self { home, path })
    }
}

fn read_reply(mut stdout: impl Read) -> Result<Vec<u8>> {
    let mut header = [0; 4];
    stdout.read_exact(&mut header).context("truncated reply header")?;
    let size = u32::from_be_bytes(header) as usize;
    ensure!(size <= REPLY, "reply too large");
    let mut body = vec![0; size];
    stdout.read_exact(&mut body).context("truncated reply")?;
    let mut extra = Vec::new();
    stdout.take(4).read_to_end(&mut extra)?;
    ensure!(extra.len() != 4, "second reply header");
    ensure!(extra.is_empty(), "trailing reply bytes");
    Ok(body)
}

struct Delivery {
    status: i32,
    body: Vec<u8>,
}

enum Pipe {
    Input(io::Result<()>),
    Output(Result<Vec<u8>>),
    Error(io::Result<usize>),
}

impl Checker {
    // Drain both outputs while writing. A blocked pipe or an exit without
    // EOF consumes the same deadline as the computation itself.
    fn run(&self, wire: Vec<u8>, timeout_ms: u64) -> Result<Delivery> {
        let start_us = SystemTime::now().duration_since(UNIX_EPOCH)?.as_micros();
        let start = Instant::now();
        let remaining =
            || Duration::from_millis(timeout_ms).checked_sub(start.elapsed()).context("timeout");
        let mut child = Command::new(&self.path)
            .env_clear()
            .env("PATH", "")
            .env("HOME", self.home.path().join("empty"))
            .current_dir(self.home.path().join("empty"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let spawn = start.elapsed();
        let result = (|| -> Result<Delivery> {
            let mut input = child.stdin.take().context("stdin")?;
            let output = child.stdout.take().context("stdout")?;
            let error = child.stderr.take().context("stderr")?;
            let (tx, rx) = mpsc::channel();
            let writer = tx.clone();
            thread::spawn(move || {
                let result = input.write_all(&wire);
                drop(input);
                let _ = writer.send(Pipe::Input(result));
            });
            let reader = tx.clone();
            thread::spawn(move || {
                let _ = reader.send(Pipe::Output(read_reply(output)));
            });
            thread::spawn(move || {
                let mut bytes = Vec::new();
                let _ = tx.send(Pipe::Error(error.take(4097).read_to_end(&mut bytes)));
            });
            let mut written = None;
            let mut reply = None;
            let mut stderr = None;
            for _ in 0..3 {
                match rx.recv_timeout(remaining()?).map_err(|_| anyhow::anyhow!("timeout"))? {
                    Pipe::Input(r) => written = Some(r),
                    Pipe::Output(r) => reply = Some(r),
                    Pipe::Error(r) => {
                        let n = r?;
                        ensure!(n <= 4096, "stderr too large");
                        stderr = Some(n);
                    }
                }
            }
            let status = loop {
                let left = remaining()?;
                if let Some(exit) = child.try_wait()? {
                    break exit.code().context("checker killed")?;
                }
                thread::sleep(left.min(Duration::from_millis(2)));
            };
            eprintln!("exit={status}");
            ensure!(!matches!(status, 0 | 1) || stderr == Some(0), "stderr on verdict");
            written.context("missing write")??;
            Ok(Delivery { status, body: reply.context("missing reply")?? })
        })();
        if result.is_err() && child.try_wait()?.is_none() {
            let _ = child.kill();
            child.wait()?;
        }
        eprintln!(
            "start_unix_us={start_us} spawn_us={} elapsed_us={}",
            spawn.as_micros(),
            start.elapsed().as_micros()
        );
        result
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    schema_version: u8,
    request_id: String,
    model: String,
    statement: String,
    outcome: Outcome,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
enum Outcome {
    Refused(#[serde(deserialize_with = "object")] Refusal),
    AcceptedSafe(#[serde(deserialize_with = "object")] Safe),
    AcceptedViolation(#[serde(deserialize_with = "object")] Violation),
}

#[derive(Deserialize, Serialize, Debug, PartialEq)]
#[serde(rename_all = "snake_case")]
enum Kind {
    Unsupported,
    Invalid,
    Exhausted,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Refusal {
    #[serde(deserialize_with = "string_tag")]
    kind: Kind,
    reason: String,
}

#[derive(Serialize, Deserialize, PartialEq, Debug)]
#[serde(rename_all = "snake_case")]
enum Tag {
    Step,
    Range,
    Deadlock,
}

#[derive(Serialize, Deserialize, PartialEq, Debug)]
#[serde(rename_all = "snake_case")]
enum Predicate {
    Invariant,
    Terminal,
}

#[derive(Serialize, Deserialize, PartialEq, Debug)]
#[serde(untagged)]
enum Duty {
    Named(#[serde(deserialize_with = "string_tag")] Tag),
    At(#[serde(deserialize_with = "string_tag")] Predicate, usize),
}

impl From<&Duty> for route::Duty {
    fn from(value: &Duty) -> Self {
        match value {
            Duty::Named(Tag::Step) => Self::Step,
            Duty::Named(Tag::Range) => Self::Range,
            Duty::Named(Tag::Deadlock) => Self::Deadlock,
            Duty::At(Predicate::Invariant, i) => Self::Invariant(*i),
            Duty::At(Predicate::Terminal, i) => Self::Terminal(*i),
        }
    }
}

// Serde also accepts unit variants written as objects, and structs as
// positional arrays. The protocol permits neither at these boundaries.
fn string_tag<'de, D, T>(d: D) -> Result<T, D::Error>
where
    D: serde::Deserializer<'de>,
    T: serde::de::DeserializeOwned,
{
    serde_json::from_value(Value::String(String::deserialize(d)?)).map_err(serde::de::Error::custom)
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Key {
    Constraints,
    StepConstraints,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Label {
    #[serde(deserialize_with = "string_tag")]
    key: Key,
    position: usize,
    method: String,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum FilterKind {
    FullConstrained,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Filters {
    #[serde(deserialize_with = "string_tag")]
    kind: FilterKind,
    #[serde(deserialize_with = "objects")]
    filters: Vec<Label>,
}

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum Scope {
    Full,
    #[serde(untagged)]
    Filtered(Filters),
}

impl<'de> Deserialize<'de> for Scope {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let raw = WireValue::deserialize(d)?;
        if raw.0.get().starts_with('"') {
            use serde::de::Error;
            let name: String = serde_json::from_str(raw.0.get()).map_err(D::Error::custom)?;
            if name != "full" {
                return Err(D::Error::custom("unknown scope"));
            }
            Ok(Self::Full)
        } else {
            raw.object().map(Self::Filtered).map_err(serde::de::Error::custom)
        }
    }
}

impl Scope {
    fn projection(&self) -> route::Scope {
        match self {
            Self::Full => route::Scope::Full,
            Self::Filtered(f) => route::Scope::FullConstrained(
                f.filters
                    .iter()
                    .map(|l| route::Label {
                        key: match l.key {
                            Key::Constraints => route::Listing::Constraints,
                            Key::StepConstraints => route::Listing::StepConstraints,
                        },
                        position: l.position,
                        method: l.method.clone(),
                    })
                    .collect(),
            ),
        }
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Safe {
    scope: Scope,
    duties: Vec<Duty>,
    states: usize,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Failure {
    Step,
    Fault,
    False,
    Deadlock,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Violation {
    scope: Scope,
    duties: Vec<Duty>,
    #[serde(deserialize_with = "objects")]
    trace: Vec<Constructor>,
    #[serde(deserialize_with = "string_tag")]
    failure: Failure,
    #[serde(deserialize_with = "Option::deserialize")]
    slot: Option<usize>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Constructor {
    k: u32,
    a: Vec<WireValue>,
}

// Raw JSON preserves all 37 base-128 digits without a serde_json::Value
// or an untagged enum buffering a wide integer as an f64.
#[derive(Serialize, Deserialize)]
#[serde(transparent)]
struct WireValue(Box<RawValue>);

fn object<'de, D, T>(d: D) -> Result<T, D::Error>
where
    D: serde::Deserializer<'de>,
    T: serde::de::DeserializeOwned,
{
    WireValue::deserialize(d)?.object().map_err(serde::de::Error::custom)
}

fn objects<'de, D: serde::Deserializer<'de>, T: serde::de::DeserializeOwned>(
    d: D,
) -> Result<Vec<T>, D::Error> {
    Vec::<WireValue>::deserialize(d)?
        .iter()
        .map(|s| s.object().map_err(serde::de::Error::custom))
        .collect()
}

// V11Core.ratTag = 2^189 + floor(n * 2^126 / d). Start with the
// Euclidean integer part, then shift in 126 fractional bits. Two
// base-10^30 limbs suffice for the entire nonnegative 190-bit tag.
fn rational_tag(r: spock_ir::Rational) -> String {
    const BASE: i128 = 10i128.pow(30);
    let (n, d) = (i128::from(r.num()), i128::from(r.den()));
    let mut rem = n.rem_euclid(d);
    let (mut high, mut low) = (0i128, (1i128 << 63) + n.div_euclid(d));
    for _ in 0..126 {
        rem *= 2;
        low = low * 2 + rem / d;
        rem %= d;
        high = high * 2 + low / BASE;
        low %= BASE;
    }
    if high == 0 { low.to_string() } else { format!("{high}{low:030}") }
}

fn fields(p: &Program, args: &[WireValue], types: &[spock_ir::Field]) -> Result<Vec<IrValue>> {
    ensure!(args.len() == types.len(), "wrong trace arity");
    args.iter().zip(types).map(|(v, f)| v.decode(p, f.ty)).collect()
}

impl WireValue {
    fn object<T: serde::de::DeserializeOwned>(&self) -> Result<T> {
        ensure!(self.0.get().starts_with('{'), "expected JSON object");
        Ok(serde_json::from_str(self.0.get())?)
    }

    fn rational(&self) -> Result<IrValue> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Exact {
            k: Box<RawValue>,
            a: [i64; 2],
        }
        let Exact { k, a: [n, d] } = self.object()?;
        let r = spock_ir::Rational::new(n.into(), d.into()).context("invalid rational")?;
        ensure!((r.num(), r.den()) == (n, d), "noncanonical rational");
        ensure!(k.get() == rational_tag(r), "wrong rational tag");
        Ok(IrValue::Rational(r))
    }

    fn decode(&self, p: &Program, ty: Ty) -> Result<IrValue> {
        // The state constructor already consumed the first of Wire.maxDepth's
        // 128 levels. The supervisor separately limits the entire reply.
        let limits = collections::Limits { depth: 127, bytes: REPLY };
        // The collection decoder folds every leaf error into InvalidRational.
        // Preserve the exact cause even for a rational nested in a collection.
        let leaf_error = Cell::new(None);
        let decoded = collections::decode(p, ty, self.0.get(), limits, &|raw| {
            WireValue(raw.to_owned()).rational().map_err(|error| {
                leaf_error.set(Some(error));
                collections::Refusal::InvalidRational.into()
            })
        });
        decoded.map_err(|why| leaf_error.take().unwrap_or_else(|| why.into()))
    }
}

fn event(index: usize, state: Seen) -> Result<Event> {
    Ok(Event {
        line: u32::try_from(index + 1)?,
        state,
        action: None,
        derived: Seen::Unknown,
        stutter: false,
        ops: None,
    })
}

fn session(r: &Request<'_>) -> Result<Session> {
    let p = &r.snapshot.program;
    ensure!(
        p.model.hidden.is_empty()
            && (matches!(r.schema_version, 2 | filtered::VERSION)
                || (p.model.constraints.is_empty() && p.model.step_constraints.is_empty())),
        "unsupported trace projection"
    );
    let options = spock_engine::trace::Options { max_states: r.limits.max_states };
    // The trace VM cannot evaluate branching goals. After the pinned checker
    // has checked every goal, probe Init and Next with state and step duties intact.
    let mut probe;
    let p = if matches!(r.selection, Selection::Filtered(_)) {
        probe = p.clone();
        probe.model.properties.clear();
        &probe
    } else if matches!(r.selection, Selection::Joint(joint::Route::Branch, _)) {
        ensure!(
            !p.model.properties.is_empty()
                && p.model
                    .properties
                    .iter()
                    .all(|q| matches!(q.formula, spock_ir::Temporal::Branch(_))),
            "unsupported trace projection"
        );
        probe = p.clone();
        probe.model.properties.clear();
        &probe
    } else {
        p
    };
    Session::open_on(p, &options, spock_engine::Backend::Vm).map_err(|outcome| match outcome {
        Replay::Error { message, .. } => anyhow::anyhow!("cannot open trace validator: {message}"),
        other => anyhow::anyhow!("cannot open trace validator: {other:?}"),
    })
}

impl Safe {
    fn validate(&self, r: &Request<'_>) -> Result<()> {
        ensure!((1..=r.limits.max_states).contains(&self.states), "invalid cover size");
        if matches!(self.scope, Scope::Filtered(_)) {
            return self.filtered_initials(r);
        }
        // A safe reply carries no tree. Check for a contradiction in Init
        // or its immediate successors without running an ordinary search.
        // Only the pinned checker establishes closure.
        let mut vm = session(r)?;
        for index in 0..2 {
            let n = match vm.push(&event(index, Seen::Unknown)?) {
                Ok(count) => count,
                Err(report) => match report.outcome {
                    Replay::InvariantViolated { .. } => {
                        bail!("safe reply contradicts initial behavior")
                    }
                    _ => bail!("cannot validate initial behavior"),
                },
            };
            ensure!(n > 0 && n <= self.states, "cover smaller than initial behavior");
        }
        Ok(())
    }

    // Count only admitted states against the cover. Probe the *raw* step
    // separately for immediate contradictions, including excluded targets.
    fn filtered_initials(&self, r: &Request<'_>) -> Result<()> {
        let mut vm = session(r)?;
        // Probe all initial observations once, even ones cut from the
        // cover. Only use the admitted ones as sources for the next step.
        ensure!(vm.push(&event(0, Seen::Unknown)?).is_ok(), "cannot confirm raw starts");
        vm.reset();
        let starts = vm
            .initial_states(self.states.saturating_add(1))
            .map_err(|_| anyhow::anyhow!("cannot enumerate admitted starts"))?;
        ensure!(!starts.is_empty(), "no admitted start");
        ensure!(starts.len() <= self.states, "cover smaller than admitted starts");
        let mut seen = std::collections::HashSet::new();
        for start in starts {
            vm.reset();
            seen.insert(serde_json::to_vec(&start.fields)?);
            let init = event(0, Seen::Fields(start.fields.into_iter().map(Seen::Is).collect()))?;
            ensure!(matches!(vm.push(&init), Ok(1)), "cannot confirm admitted start");
            let steps = vm
                .enabled_steps(r.limits.max_states)
                .map_err(|_| anyhow::anyhow!("cannot enumerate admitted successors"))?;
            for step in steps {
                seen.insert(serde_json::to_vec(&step.next_state.fields)?);
            }
            ensure!(seen.len() <= self.states, "cover smaller than admitted behavior");
            if let Err(report) = vm.push(&event(1, Seen::Unknown)?) {
                match report.outcome {
                    Replay::InvariantViolated { .. } => {
                        bail!("safe reply contradicts initial behavior")
                    }
                    _ => bail!("cannot validate initial behavior"),
                }
            }
        }
        Ok(())
    }
}

impl Violation {
    fn validate(&self, r: &Request<'_>) -> Result<()> {
        let p = &r.snapshot.program;
        let n = self.trace.len();
        ensure!(
            n > 0 && n <= r.limits.max_states && n - 1 <= r.limits.max_steps,
            "invalid trace length"
        );
        let mut vm = session(r)?;
        let mut events = Vec::with_capacity(n);
        for (i, s) in self.trace.iter().enumerate() {
            ensure!(s.k == 0, "invalid state constructor");
            let args = fields(p, &s.a, p.state_fields())?;
            // Raw trace matching doesn't enforce filters. Enumerate from the
            // exact preceding observation, never from an aggregate frontier.
            if matches!(self.scope, Scope::Filtered(_)) {
                if i == 0 {
                    let starts = vm
                        .initial_states(r.limits.max_states)
                        .map_err(|_| anyhow::anyhow!("cannot enumerate admitted starts"))?;
                    ensure!(starts.iter().any(|s| s.fields == args), "unconfirmed admitted start");
                } else {
                    let steps = vm
                        .enabled_steps(r.limits.max_states)
                        .map_err(|_| anyhow::anyhow!("cannot enumerate admitted successors"))?;
                    ensure!(
                        steps.iter().any(|s| s.next_state.fields == args),
                        "unconfirmed admitted edge"
                    );
                }
            }
            let observed = event(i, Seen::Fields(args.into_iter().map(Seen::Is).collect()))?;
            if i + 1 < n && matches!(self.scope, Scope::Filtered(_)) {
                ensure!(matches!(vm.push(&observed), Ok(1)), "unconfirmed trace prefix");
            }
            events.push(observed);
        }
        // Observe every field at every step. A partial match, an earlier
        // violation, a different predicate or an unrecognized fault is not
        // corroboration of the claimed endpoint.
        let trace = spock_ir::Trace { events, ..Default::default() };
        let report = vm.validate(&trace);
        // The trace engine permits implicit stuttering. A concrete witness
        // must name one actual transition per pair of observations.
        ensure!(
            report
                .outcome
                .behavior()
                .iter()
                .enumerate()
                .all(|(i, m)| { m.event == Some(i) && m.state.action.is_some() == (i != 0) }),
            "unrecorded trace step"
        );
        match (&self.failure, self.slot, report.outcome) {
            (Failure::False, Some(slot), Replay::InvariantViolated { name, at, behavior }) => {
                ensure!(at == n - 1 && behavior.len() == n, "wrong failure endpoint");
                let index = p
                    .model
                    .invariants
                    .iter()
                    .position(|id| p.fns[id.index()].name == name)
                    .context("unknown failing invariant")?;
                let bounded = self.duties.get(1) == Some(&Duty::Named(Tag::Range));
                ensure!(slot == index + usize::from(bounded), "wrong failure slot");
            }
            (Failure::Deadlock, None, Replay::Matches { behavior })
                if p.model.deadlock && p.model.terminal.is_none() && behavior.len() == n =>
            {
                // Generation hides excluded edges. An empty filtered list
                // cannot witness a raw deadlock.
                ensure!(matches!(self.scope, Scope::Full), "unsupported filtered deadlock replay");
                let steps =
                    vm.enabled_steps(1).map_err(|_| anyhow::anyhow!("cannot inspect deadlock"))?;
                ensure!(steps.is_empty(), "enabled step at claimed deadlock");
            }
            (_, _, Replay::Diverges { at: 0, .. }) => bail!("foreign trace start"),
            (_, _, Replay::Diverges { .. }) => bail!("foreign trace edge"),
            // Matching observations alone cannot corroborate a fault. The trace
            // API has no check for a failing successor computation or evaluator.
            (Failure::Step, None, Replay::Matches { behavior }) if behavior.len() == n => {
                bail!("step fault replay unavailable")
            }
            (Failure::Fault, Some(slot), Replay::Matches { behavior })
                if behavior.len() == n
                    && slot < self.duties.len() - 1 - usize::from(p.model.deadlock) =>
            {
                bail!("predicate fault replay unavailable")
            }
            _ => bail!("unconfirmed trace endpoint"),
        }
        Ok(())
    }
}

// Only this module can construct the printable type. A raw wire enum or a
// successful process exit is never enough.
mod validated {
    use super::*;

    enum Validated {
        Projected(Box<RawValue>),
        Source(Envelope),
        Family(family::Published),
        Composition(Box<RawValue>),
        Step(Box<RawValue>),
        Joint(Box<RawValue>),
        Refine(Box<RawValue>),
        StepsOnly(family::Published),
    }

    pub(super) struct Checked {
        reply: Validated,
        status: u8,
    }

    impl Checked {
        pub(super) fn json(&self) -> Result<String> {
            match &self.reply {
                Validated::Projected(reply)
                | Validated::Joint(reply)
                | Validated::Refine(reply)
                | Validated::Step(reply)
                | Validated::Composition(reply) => Ok(reply.get().to_owned()),
                Validated::Source(reply) => Ok(serde_json::to_string(reply)?),
                Validated::Family(reply) => Ok(serde_json::to_string(reply)?),
                Validated::StepsOnly(reply) => {
                    // Preserve the checked reply. Narrow only the replay label.
                    let mut output = serde_json::to_value(reply)?;
                    let label =
                        output.pointer_mut("/failed/replay").context("missing replay label")?;
                    *label = serde_json::to_value(
                        family::replay::Label::StepsReplayedFairnessAndPropertyByProvedChecker,
                    )?;
                    Ok(serde_json::to_string(&output)?)
                }
            }
        }

        pub(super) fn publish(self) -> ExitCode {
            match self.json() {
                Ok(text) => {
                    println!("{text}");
                    ExitCode::from(self.status)
                }
                Err(_) => ExitCode::from(15),
            }
        }

        #[cfg(test)]
        pub(super) fn outcome(&self) -> &Outcome {
            let Validated::Source(reply) = &self.reply else { panic!("expected source envelope") };
            &reply.outcome
        }
    }

    // The v3 validator accepts one witness length bound. A loop consumes
    // its return edge. A branch can have one more state than edges.
    fn check_family(
        plan: &plan::Plan<'_>,
        id: &str,
        body: &[u8],
        max_states: usize,
        max_steps: usize,
    ) -> Result<family::Published, family::Error> {
        let length = match plan.family() {
            plan::Family::Branch => max_steps.saturating_add(1),
            _ => max_steps,
        };
        family::check(plan, id, body, max_states.min(length))
    }

    impl Delivery {
        pub(super) fn check_refine(self, call: &refine::Call<'_>) -> Result<Checked> {
            let (body, status) = call.check(self)?;
            Ok(Checked { reply: Validated::Refine(body), status })
        }

        pub(super) fn check_step(self, call: &step::Call) -> Result<Checked> {
            if self.status == 15 {
                // Recompute the digest of the entire lowered graph on refusals too.
                return self.check(&call.request()?);
            }
            let checked = self.verify_step(call)?;
            let status = u8::from(checked.kind() != step::Kind::Safe);
            ensure!(i32::from(status) == self.status, "wrong exit");
            ensure!(status != 0 || !checked.projected(), "projected safety");
            let reply = Validated::Step(serde_json::from_slice(checked.bytes())?);
            Ok(Checked { reply, status })
        }

        pub(super) fn check(self, r: &Request<'_>) -> Result<Checked> {
            if let Selection::Filtered(plan) = &r.selection {
                let (body, status) = plan.check(r, &self)?;
                return Ok(Checked { reply: Validated::Joint(body), status });
            }
            if let Selection::Projected(plan) = &r.selection
                && self.status != 15
            {
                let reply = Validated::Projected(plan.check(r, &self)?);
                return Ok(Checked { reply, status: u8::try_from(self.status)? });
            }
            if let Selection::Joint(route, expected) = &r.selection {
                ensure!(
                    r.schema_version == *route as u8 && r.request_id == r.id()?,
                    "joint identity"
                );
                if self.status == 15 {
                    let reply: Envelope =
                        serde_json::from_slice::<WireValue>(&self.body)?.object()?;
                    ensure!(
                        reply.schema_version == r.schema_version
                            && reply.request_id == r.request_id
                            && reply.model == r.model
                            && reply.statement == route.statement(),
                        "joint identity"
                    );
                    let Outcome::Refused(why) = reply.outcome else { bail!("wrong joint exit") };
                    ensure!(!why.reason.is_empty(), "missing refusal reason");
                    bail!("joint refusal {:?}: {}", why.kind, why.reason);
                }
                if self.status == 1 {
                    let reply = Validated::Joint(expected.violation(r, &self.body)?);
                    return Ok(Checked { reply, status: 1 });
                }
                let states = expected.check(r, &self.body, self.status)?;
                Safe { scope: Scope::Full, duties: Vec::new(), states }.validate(r)?;
                let reply = Validated::Joint(serde_json::from_slice(&self.body)?);
                ensure!(
                    r.snapshot.started.elapsed() < Duration::from_millis(r.limits.timeout_ms),
                    "joint timeout"
                );
                return Ok(Checked { reply, status: 0 });
            }
            if matches!(r.selection, Selection::Composition) && self.status != 15 {
                ensure!(r.schema_version == COMPOSITION, "route version mismatch");
                let plan = r.composition.as_ref().context("missing composition plan")?;
                let started = r.snapshot.started;
                let checked = plan
                    .check(&self.body, self.status, started)
                    .context("unsupported or invalid composition reply")?;
                ensure!(
                    checked.header()[1] == r.request_id && checked.header()[2] == r.model,
                    "composition request drift"
                );
                match checked.finding() {
                    type_join::Finding::Safe(n) => {
                        // Same contradiction probe as v1. Closure remains Lean's job.
                        Safe { scope: Scope::Full, duties: Vec::new(), states: *n }.validate(r)?;
                    }
                    type_join::Finding::PredicateFalse { trace, .. } => {
                        let n = trace.events.len();
                        ensure!(
                            n > 0 && n <= r.limits.max_states && n - 1 <= r.limits.max_steps,
                            "composition path length"
                        );
                    }
                }
                // Preserve exactly the array checked above, including ordered
                // locations and the typed, replayed forward observations.
                let reply = Validated::Composition(serde_json::from_slice(&self.body)?);
                ensure!(
                    started.elapsed() < Duration::from_millis(r.limits.timeout_ms),
                    "composition timeout"
                );
                return Ok(Checked { reply, status: u8::try_from(self.status)? });
            }
            // A refusal has the original envelope on all routes. Only a
            // family plan can authorize a v3 success or counterexample.
            if let Selection::Family(plan) = &r.selection
                && self.status != 15
            {
                ensure!(r.schema_version == family::VERSION, "route version mismatch");
                let checked = check_family(
                    plan,
                    &r.request_id,
                    &self.body,
                    r.limits.max_states,
                    r.limits.max_steps,
                )
                .map_err(|why| anyhow::anyhow!("family delivery: {why:?}"))?;
                let status = u8::from(!matches!(checked.finding(), family::Finding::Holds));
                ensure!(self.status == i32::from(status), "reply exit mismatch");
                // A finite failure can leave a liveness conjunct unchecked.
                // Refutes.answers on later states always remains Lean's duty.
                let reply = if checked.replay() == Some(family::replay::Label::ReplayedCompletely)
                    && !spock_engine::trace::unchecked(plan.program).is_empty()
                {
                    Validated::StepsOnly(checked)
                } else {
                    Validated::Family(checked)
                };
                return Ok(Checked { reply, status });
            }
            // Require objects even where serde also accepts positional
            // structs. The slot field must be present even for a null slot.
            let reply: Envelope = serde_json::from_slice::<WireValue>(&self.body)
                .context("invalid reply schema")?
                .object()
                .context("invalid reply schema")?;
            ensure!(reply.schema_version == r.schema_version, "wrong reply version");
            ensure!(reply.request_id == r.request_id, "foreign request id");
            ensure!(reply.model == r.model, "wrong reply model");
            let statement = if matches!(r.selection, Selection::Step) {
                "StepStatementV11.Claim"
            } else {
                STATEMENT
            };
            ensure!(reply.statement == statement, "wrong statement");
            let compare = |scope: &Scope, duties: &[Duty]| -> Result<()> {
                let Selection::Source(expected) = &r.selection else {
                    bail!("expected source route")
                };
                let received = route::Envelope {
                    version: reply.schema_version,
                    request_id: &reply.request_id,
                    model: &reply.model,
                    statement: &reply.statement,
                    scope: &scope.projection(),
                    duties: &duties.iter().map(route::Duty::from).collect::<Vec<_>>(),
                };
                expected.compare(&r.request_id, &received).map_err(|why| match why {
                    route::Refusal::Duties => anyhow::anyhow!("duty mismatch"),
                    _ => anyhow::anyhow!("route mismatch: {why:?}"),
                })
            };
            match (&reply.outcome, self.status) {
                (Outcome::AcceptedSafe(s), 0) => {
                    compare(&s.scope, &s.duties)?;
                    s.validate(r)?;
                }
                (Outcome::AcceptedViolation(v), 1) => {
                    compare(&v.scope, &v.duties)?;
                    v.validate(r)?;
                }
                (Outcome::Refused(why), 15) => {
                    ensure!(!why.reason.is_empty(), "missing refusal reason")
                }
                _ => bail!("reply exit mismatch"),
            }
            Ok(Checked { reply: Validated::Source(reply), status: u8::try_from(self.status)? })
        }
    }
}
use validated::Checked;

fn invoke(checker: &Checker, snapshot: &Snapshot, r: &Request<'_>) -> Result<Checked> {
    let framing = Instant::now();
    let wire = snapshot.frame(r)?;
    eprintln!("frame_us={}", framing.elapsed().as_micros());
    eprintln!(
        "request_id={} model={} files={} bytes={} timeout_ms={}",
        r.request_id,
        r.model,
        r.files.len(),
        wire.len() - 4,
        r.limits.timeout_ms
    );
    let mut timeout = r.limits.timeout_ms;
    if matches!(
        r.selection,
        Selection::Joint(..) | Selection::Filtered(_) | Selection::Projected(_)
    ) {
        timeout = timeout.saturating_sub(u64::try_from(snapshot.started.elapsed().as_millis())?);
        ensure!(timeout > 0, "joint timeout");
    }
    if matches!(r.selection, Selection::Composition) {
        timeout = timeout.saturating_sub(u64::try_from(snapshot.started.elapsed().as_millis())?);
        ensure!(timeout > 0, "composition timeout");
    }
    let delivery = checker.run(wire, timeout)?;
    let validating = Instant::now();
    let result = delivery.check(r);
    eprintln!("validation_us={}", validating.elapsed().as_micros());
    result
}

fn main() -> ExitCode {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let (checker, entry, model) = match args.as_slice() {
        [program, digest, entry, model] => (Some((program, digest)), entry, model),
        [flag, entry, model] if flag == "--source-only" => (None, entry, model),
        _ => {
            eprintln!("usage: compiled_source (CHECKER SHA256 | --source-only) ENTRY MODEL");
            return ExitCode::from(2);
        }
    };
    let source = Instant::now();
    let snapshot = match Snapshot::read(entry, model) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("specification error: {e:#}");
            return ExitCode::from(150);
        }
    };
    let Some((program, digest)) = checker else {
        // A scan never publishes a verdict or takes a checker exit code.
        eprintln!("source ready");
        return ExitCode::from(2);
    };
    let run = || {
        if let Some(route) = joint::select(&snapshot) {
            let r = snapshot.joint(entry, model, route)?;
            eprintln!("source_us={}", source.elapsed().as_micros());
            let checker = Checker::pin(Path::new(program), digest).context("checker setup")?;
            return invoke(&checker, &snapshot, &r);
        }
        if refine::selected(&snapshot) {
            return refine::run(&snapshot, entry, model, program, digest);
        }
        if snapshot.filtered_properties() {
            let r = filtered::request(&snapshot, entry, model)?;
            eprintln!("source_us={}", source.elapsed().as_micros());
            let checker = Checker::pin(Path::new(program), digest).context("checker setup")?;
            return invoke(&checker, &snapshot, &r);
        }
        // The step transaction owns the snapshot. Its request digest binds
        // the successful lowering entry and graph root as well as the files.
        if !snapshot.program.model.step_properties.is_empty() {
            let call = step::Call::bind(snapshot).context("unsupported route: step properties")?;
            eprintln!("source_us={}", source.elapsed().as_micros());
            let checker = Checker::pin(Path::new(program), digest).context("checker setup")?;
            let wire = call.frame()?;
            let r = call.request()?;
            let timeout =
                r.limits.timeout_ms.saturating_sub(u64::try_from(source.elapsed().as_millis())?);
            ensure!(timeout > 0, "step timeout");
            eprintln!(
                "request_id={} model={} files={} bytes={} timeout_ms={}",
                r.request_id,
                r.model,
                r.files.len(),
                wire.len() - 4,
                r.limits.timeout_ms
            );
            let delivery = checker.run(wire, timeout)?;
            let validating = Instant::now();
            let checked = delivery.check_step(&call)?;
            ensure!(source.elapsed() < Duration::from_millis(r.limits.timeout_ms), "step timeout");
            eprintln!("validation_us={}", validating.elapsed().as_micros());
            return Ok(checked);
        }
        let r = snapshot.request(entry, model)?;
        eprintln!("source_us={}", source.elapsed().as_micros());
        let checker = Checker::pin(Path::new(program), digest).context("checker setup")?;
        invoke(&checker, &snapshot, &r)
    };
    match run() {
        Ok(checked) => return checked.publish(),
        Err(e) => eprintln!("transport refused: {e:#}"),
    }
    ExitCode::from(15)
}

#[cfg(all(test, unix))]
mod controls {
    use super::*;

    fn frame(payload: &[u8]) -> Vec<u8> {
        let mut wire = (payload.len() as u32).to_be_bytes().to_vec();
        wire.extend(payload);
        wire
    }

    fn rejected<T>(result: Result<T>, reason: &str) {
        let Err(error) = result else { panic!("expected {reason}") };
        assert_eq!(error.to_string(), reason);
        println!("refused: {reason}");
    }

    const IMPORTED: &str = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/compiled/language_coverage/imported.spock"
    );

    #[test]
    fn changed_import_even_with_new_digest_and_id() -> Result<()> {
        let snapshot = Snapshot::read(IMPORTED, "below_ok")?;
        let mut r = snapshot.request(IMPORTED, "below_ok")?;
        assert_eq!(r.files.len(), 2);
        assert!(r.files[1].path.ends_with("bounds.spock"));
        snapshot.frame(&r)?;
        let path = r.files[1].path.clone();
        r.files[1] = Input::new(&path, "const ceiling: Int = 0;\n");
        let old = r.request_id.clone();
        r.request_id = r.id()?;
        assert_ne!(old, r.request_id);
        rejected(snapshot.frame(&r), &format!("snapshot file changed: {path}"));
        Ok(())
    }

    #[test]
    fn canonical_encoding() -> Result<()> {
        assert_eq!(base64(b"f"), "Zg==");
        assert_eq!(base64(b"fo"), "Zm8=");
        assert_eq!(base64(b"foo"), "Zm9v");
        assert_eq!(base64(&[251, 255, 255]), "+///");
        let snapshot = Snapshot::read(IMPORTED, "below_ok")?;
        let mut r = snapshot.request("λ", "a\nb")?;
        r.files = vec![Input::new("λ", "abc")];
        r.request_id = r.id()?;
        let canonical = "[1,\"λ\",[[\"λ\",\"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\"]],\"a\\nb\",{},[100000,100000,67108864,30000]]";
        assert_eq!(r.request_id, sha(canonical.as_bytes()));
        Ok(())
    }

    // The synthetic children exist only in the test target. Each consumes
    // stdin to EOF before producing exactly the nominated delivery.
    fn child(output: &[u8], end: &str) -> Result<Checker> {
        use std::fmt::Write;
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("child");
        let mut script = String::from("#!/bin/sh\n/bin/cat >/dev/null\nprintf '");
        for byte in output {
            write!(script, "\\{byte:03o}")?;
        }
        writeln!(script, "'\n{end}")?;
        fs::write(&path, &script)?;
        Checker::pin(&path, &sha(script.as_bytes()))
    }

    const CUTS: &str = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/compiled/language_pairs/last/cuts.spock"
    );

    #[test]
    #[ignore = "selection only, invoked by just check routes"]
    fn route_inventory() -> Result<()> {
        fn label(r: Result<u8>) -> (u8, String) {
            match r {
                Ok(v) => (v, String::new()),
                Err(e) => (0, format!("{e:#}").replace(['\t', '\n', '\r'], " ")),
            }
        }
        let rows = fs::read_to_string(std::env::var("ROUTE_CASES")?)?;
        assert_eq!(rows.lines().count(), 1204);
        println!();
        for row in rows.lines() {
            let fields: Vec<_> = row.split('\t').collect();
            let [_, _, _, entry, model] = fields.as_slice() else { bail!("bad inventory") };
            let path = format!("{}/../../../{entry}", env!("CARGO_MANIFEST_DIR"));
            let entry = path.as_str();
            let Ok(s) = Snapshot::read(entry, model) else {
                println!("ROUTE\t{row}\t0\tsource unavailable\t0\tsource unavailable");
                continue;
            };
            let joined = joint::select(&s);
            let refinement = (joined.is_none() && refine::selected(&s))
                .then(|| label(refine::Call::bind(&s, entry, model).map(|_| 7)));
            let confined = (joined.is_none() && refinement.is_none() && s.filtered_properties())
                .then(|| label(filtered::request(&s, entry, model).map(|r| r.schema_version)));
            let (old, mut before) = if s.program.model.step_properties.is_empty() {
                let (v, mut detail) = label(s.request(entry, model).map(|r| r.schema_version));
                if v == 5 {
                    detail = s
                        .composition(&s.trees[0].1)
                        .ok()
                        .flatten()
                        .context("composition reason")?
                        .into();
                }
                (v, detail)
            } else {
                label(step::Call::bind(s).and_then(|c| c.request().map(|r| r.schema_version)))
            };
            if old == 4 {
                before = "selected step properties".into();
            }
            let (new, why) = match joined {
                Some(route) => (route as u8, format!("{route:?}")),
                None => refinement.or(confined).unwrap_or_else(|| (old, before.clone())),
            };
            println!("ROUTE\t{row}\t{old}\t{before}\t{new}\t{why}");
        }
        Ok(())
    }

    #[test]
    fn route_ignores_unrelated_declarations_and_follows_calls() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let path = tmp.path().join("main.spock");
        let entry = path.to_str().context("test path")?;
        let cuts = fs::read_to_string(CUTS)?;
        let linear = fs::read_to_string(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/compiled/language_coverage/linear.spock"
        ))?;
        let fold = "fn sum(xs: Seq<Int>) -> Int { xs.fold(0, fn(a, x) { a + x }) }";
        let version = |m: &str| -> Result<u8> {
            let s = Snapshot::read(entry, m)?;
            Ok(s.request(entry, m)?.schema_version)
        };
        let generic = "fn identity<T>(x: T) -> T { x }";
        for neighbor in [
            fold,
            generic,
            "trait Lift { fn lift(self) -> Int; }",
            "model sibling { type Net = Slot; }",
            "fn local(x: Int) -> Int { let id = fn(y: Int) { y }; id(x) }",
        ] {
            fs::write(&path, format!("{cuts}\n{neighbor}"))?;
            if neighbor == generic && !cfg!(feature = "experimental-generic-functions") {
                let error = version("base").expect_err("lowering must reject generic declarations");
                assert!(
                    format!("{error:#}").contains("unsupported generic functions"),
                    "{error:#}"
                );
                continue;
            }
            for (model, want) in [("base", 1), ("state_cut_ok", 2), ("step_cut_ok", 2)] {
                assert_eq!(version(model)?, want, "{model} alongside {neighbor}");
            }
            fs::write(&path, format!("{linear}\n{neighbor}"))?;
            assert_eq!(version("arrives_ok")?, 3, "alongside {neighbor}");
        }
        let direct = cuts.replace("self.n < 2", "sum([self.n]) < 2");
        fs::write(
            &path,
            format!("{direct}\n{fold}\nmodel other {{ ..base; invariants = [State::at_start]; }}"),
        )?;
        assert_eq!(version("base")?, 5);
        assert_eq!(version("other")?, 1);
        assert_eq!(version("state_cut_ok")?, 2);
        let imported = fs::read_to_string(IMPORTED)?;
        fs::write(tmp.path().join("bounds.spock"), format!("const ceiling: Int = 1;\n{fold}"))?;
        fs::write(&path, &imported)?;
        assert_eq!(version("below_ok")?, 1);
        fs::write(&path, imported.replace("self.n <=", "bounds::sum([self.n]) <="))?;
        assert_eq!(version("below_ok")?, 5);
        Ok(())
    }

    #[test]
    fn route_distinguishes_local_closure_styles_and_formula_context() -> Result<()> {
        for (binding, need) in [
            ("let f: fn(Int) -> Int = fn(x) { x };", false),
            ("let f = |x| x;", false),
            ("let f = fn(x: Int) { x };", true),
        ] {
            let expr = spock_syntax::parse_expr(&format!("{{ {binding} f(1) }}"))
                .map_err(|e| anyhow::anyhow!("{}", e.message))?;
            let raw = json!(expr);
            assert_eq!(specialization(&raw, false, &HashMap::new()).is_some(), need);
            assert_eq!(specialization(&raw, true, &HashMap::new()), None);
        }
        Ok(())
    }

    fn native() -> Result<Checker> {
        Checker::pin(Path::new(&std::env::var("NATIVE")?), &std::env::var("NATIVE_SHA256")?)
    }

    fn deliver(body: &Value, status: i32, r: &Request<'_>) -> Result<Checked> {
        Delivery { status, body: serde_json::to_vec(body)? }.check(r)
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn composition_reply_requires_matching_maps_and_a_plausible_cover() -> Result<()> {
        let entry = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/compiled/language_pairs/last/handler.spock"
        );
        let checker = native()?;
        let snap = Snapshot::read(entry, "binding_ok")?;
        let r = snap.request(entry, "binding_ok")?;
        assert_eq!(r.schema_version, COMPOSITION);
        assert_eq!((r.limits.max_states, r.limits.max_steps), (10_000, 10_000));
        let answer = checker.run(snap.frame(&r)?, r.limits.timeout_ms)?;
        assert_eq!(answer.status, 0);
        let mut raw: Value = serde_json::from_slice(&answer.body)?;
        answer.check(&r)?;
        let mut wrong = raw.clone();
        wrong[0][5][1][0][1] = json!("Double");
        let Err(error) = deliver(&wrong, 0, &r) else { bail!("accepted foreign handler") };
        assert_eq!(error.root_cause().to_string(), "source binding");
        let bad = Snapshot::read(entry, "binding_bad")?;
        let bad_request = bad.request(entry, "binding_bad")?;
        let violation = checker.run(bad.frame(&bad_request)?, bad_request.limits.timeout_ms)?;
        assert_eq!(violation.status, 1);
        let failure: Value = serde_json::from_slice(&violation.body)?;
        for (states, steps) in [(1, 10_000), (10_000, 0)] {
            let plan = type_join::Plan::bind(&bad.trees, &bad.program, &bad_request.request_id)?
                .bounded(states, steps, 30_000);
            rejected(plan.check(&violation.body, 1, Instant::now()), "composition path length");
        }
        violation.check(&bad_request)?;
        // Give a false safe answer a correct header and count. The initial
        // successor violates small, which only the VM probe will see.
        raw[0] = failure[0].clone();
        rejected(deliver(&raw, 0, &bad_request), "safe reply contradicts initial behavior");
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn adjacent_deliveries() -> Result<()> {
        let checker = native()?;
        let root = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/compiled/");
        let mut answers = Vec::new();
        let cases = [
            (format!("{root}language_coverage/sets.spock"), "empty_set_ok"),
            (CUTS.to_owned(), "state_cut_ok"),
            (format!("{root}language_coverage/linear.spock"), "arrives_ok"),
            (format!("{root}language_coverage/pilot.spock"), "step"),
            (format!("{root}language_pairs/last/handler.spock"), "binding_ok"),
        ];
        for (i, (entry, model)) in cases.iter().enumerate() {
            let snap = Snapshot::read(entry, model)?;
            let wire = if i == 3 {
                let call = step::Call::bind(snap)?;
                assert_eq!(call.request()?.schema_version, 4);
                call.frame()?
            } else {
                let r = snap.request(entry, model)?;
                assert_eq!(usize::from(r.schema_version), i + 1);
                snap.frame(&r)?
            };
            let d = checker.run(wire, 30000)?;
            assert_eq!(d.status, 0, "{model}");
            answers.push(d.body);
        }
        for (i, (entry, model)) in cases.iter().enumerate() {
            for (j, body) in answers.iter().enumerate().filter(|(j, _)| j.abs_diff(i) <= 1) {
                let snap = Snapshot::read(entry, model)?;
                let d = Delivery { body: body.clone(), status: 0 };
                let result = if i == 3 {
                    d.check_step(&step::Call::bind(snap)?)
                } else {
                    d.check(&snap.request(entry, model)?)
                };
                if i == j {
                    result?;
                    println!("PASS native v{} {model} safe", i + 1);
                    continue;
                }
                let reason = match (j + 1, i + 1) {
                    (1, 2) | (2, 1) => "wrong reply version",
                    (3, 2) => "invalid reply schema",
                    (2 | 4, 3) => "family delivery: Malformed",
                    (3, 4) => "unknown field",
                    (5, 4) => "reply frame",
                    (4, 5) => "invalid type: map",
                    _ => bail!("nonadjacent"),
                };
                let Err(why) = result else { bail!("accepted exchanged reply") };
                assert!(format!("{why:#}").contains(reason), "v{} to v{}: {why:#}", j + 1, i + 1);
                println!("PASS refused v{} as v{}: {reason}", j + 1, i + 1);
            }
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check followups"]
    fn nested_byte_mutations() -> Result<()> {
        let entry = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/compiled/register.spock");
        let checker = native()?;
        let snapshot = Snapshot::read(entry, "drop_high")?;
        let r = snapshot.request(entry, "drop_high")?;
        let reply = checker.run(snapshot.frame(&r)?, r.limits.timeout_ms)?;
        assert_eq!(reply.status, 1);
        let original: Value = serde_json::from_slice(&reply.body)?;
        reply.check(&r)?;
        for (word, reason) in
            [(256, "invalid trace value (machine integer range)"), (126, "foreign trace edge")]
        {
            let mut forged = original.clone();
            let target = &mut forged["outcome"]["accepted_violation"]["trace"][1]["a"][0][0];
            assert_eq!(*target, 127);
            *target = json!(word);
            rejected(deliver(&forged, 1, &r), reason);
        }

        let call = step::Call::bind(Snapshot::read(entry, "drop_graded")?)?;
        let reply = checker.run(call.frame()?, r.limits.timeout_ms)?;
        assert_eq!(reply.status, 1);
        let mut forged: Value = serde_json::from_slice(&reply.body)?;
        reply.check_step(&call)?;
        let check = |body: &Value, status| {
            Delivery { status, body: serde_json::to_vec(body).unwrap() }.check_step(&call)
        };
        forged["expect"] = json!(3);
        rejected(check(&forged, 1), "wrong scope");
        forged["expect"] = json!(2);
        forged["answer"]["slot"] = json!(0);
        rejected(check(&forged, 1), "wrong failure slot");
        forged["kind"] = json!("safe");
        forged["answer"] = json!({"states":2,"edges":2});
        rejected(check(&forged, 0), "projected safety");
        forged["scope"] = json!("full");
        forged["expect"] = Value::Null;
        rejected(check(&forged, 0), "wrong scope");
        Ok(())
    }

    #[test]
    fn unsupported_composition_inputs() -> Result<()> {
        use spock_ir::{
            Type,
            bitvec::{BitVecType, IntWidth, Signedness},
            float::FloatType,
        };
        let entry =
            concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/compiled/init/roots.spock");
        let local = Snapshot::read(entry, "via_spec")?;
        let id = "a".repeat(64);
        rejected(type_join::Plan::bind(&local.trees, &local.program, &id), "unsupported setting");
        // Exercise the composition replay decoder, varying only the IR
        // type of the single scalar in a real source-bound plan.
        let mut s = Snapshot::read(CUTS, "base")?;
        let plan = type_join::Plan::bind(&s.trees, &s.program, &id)?;
        let safe = json!([
            [5, id, "base", "full", [], ["ComposeStatementV11.Claim", [], []]],
            ["safe", 1]
        ]);
        let header = plan.check(&serde_json::to_vec(&safe)?, 0, Instant::now())?.header().clone();
        let field = s.program.state_fields()[0].ty.index();
        let bv = BitVecType { signedness: Signedness::Unsigned, width: IntWidth::W8 };
        for ty in [
            Type::Rational,
            Type::BitVec(bv),
            Type::Float(FloatType::F32),
            Type::Char,
            Type::String,
        ] {
            let (arg, why) = if matches!(ty, Type::Rational) {
                (json!({"k":0,"a":[1,2]}), "invalid trace value (InvalidRational)")
            } else if matches!(ty, Type::BitVec(_)) {
                (json!(256), "invalid trace value (machine integer range)")
            } else {
                (json!(0), "invalid trace value (UnsupportedType)")
            };
            println!("EXPECT composition {ty:?} refused: {why}");
            s.program.tys[field] = ty;
            let plan = type_join::Plan::bind(&s.trees, &s.program, &id)?;
            let body = json!([header,["predicateFalse",0,[{"k":0,"a":[arg]}]]]);
            rejected(plan.check(&serde_json::to_vec(&body)?, 1, Instant::now()), why);
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn unbound_composition_locations() -> Result<()> {
        let entry = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../formal/experimental/f0/frontend/v11/controls/imports/shared.spock"
        );
        let snap = Snapshot::read(entry, "both")?;
        let r = snap.request(entry, "both")?;
        let answer = native()?.run(snap.frame(&r)?, r.limits.timeout_ms)?;
        assert_eq!(answer.status, 0);
        let raw: Value = serde_json::from_slice(&answer.body)?;
        answer.check(&r)?;
        // Model the additional placements produced by the linker that
        // the current Rust binder cannot independently reconstruct.
        for shape in [
            "qualified import",
            "renamed handler",
            "imported shared struct",
            "imported inherent impl",
            "shared trait clone",
            "idle generic",
        ] {
            let mut wrong = raw.clone();
            match shape {
                "qualified import" => wrong[0][5][1][0][0] = json!("wire::Up"),
                "renamed handler" => wrong[0][5][1][0][1] = json!("wire::Cell as Up"),
                "idle generic" => wrong[0][4] = json!(["unused"]),
                _ => {
                    let items = wrong[0][5][2][0].as_array_mut().context("missing items")?;
                    let (path, index) = match shape {
                        "imported shared struct" => ("wire.spock", 2),
                        "imported inherent impl" => ("wire.spock", 3),
                        _ => (entry, 3),
                    };
                    items.push(json!([path, index]));
                }
            }
            let Err(why) = deliver(&wrong, 0, &r) else { bail!("accepted {shape}") };
            assert_eq!(why.root_cause().to_string(), "source binding");
            println!("PASS refused {shape}: {why:#}");
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn cross_version_frames() -> Result<()> {
        let checker = native()?;
        for model in ["state_cut_ok", "step_cut_ok"] {
            let snapshot = Snapshot::read(CUTS, model)?;
            let filtered = snapshot.request(CUTS, model)?;
            let plain = snapshot.envelope(CUTS, model, 1)?;
            assert_ne!(plain.request_id, filtered.request_id);
            rejected(snapshot.frame(&plain), "route version mismatch");
            let delivery = checker.run(snapshot.frame(&filtered)?, 5000)?;
            let mut reply: Value = serde_json::from_slice(&delivery.body)?;
            delivery.check(&filtered)?;
            let mut extra = snapshot.frame(&filtered)?;
            extra.push(0);
            let refused = checker.run(extra, 5000)?.check(&filtered)?;
            let Outcome::Refused(why) = refused.outcome() else {
                bail!("accepted extra request data")
            };
            assert_eq!(why.kind, Kind::Invalid);
            assert_eq!(why.reason, "trailing request data");
            reply["request_id"] = json!(plain.request_id);
            rejected(deliver(&reply, 0, &plain), "wrong reply version");
            reply["schema_version"] = json!(1);
            rejected(deliver(&reply, 0, &plain), "route mismatch: Version");
            reply["outcome"]["accepted_safe"]["scope"] = json!("full");
            rejected(deliver(&reply, 0, &plain), "route mismatch: Version");
            reply["request_id"] = json!(filtered.request_id);
            rejected(deliver(&reply, 0, &filtered), "wrong reply version");
            reply["schema_version"] = json!(2);
            rejected(deliver(&reply, 0, &filtered), "route mismatch: Scope");
            println!("PASS cross-version and stripped scope for {model}");
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn filtered_verdicts() -> Result<()> {
        let checker = native()?;
        for (model, key, method, safe) in [
            ("state_cut_ok", "constraints", "at_start", true),
            ("state_cut_bad", "constraints", "in_cycle", false),
            ("step_cut_ok", "step_constraints", "descending", true),
            ("step_cut_bad", "step_constraints", "successor", false),
        ] {
            let source = Snapshot::read(CUTS, model)?;
            let r = source.request(CUTS, model)?;
            assert_eq!(r.schema_version, 2);
            let digest = sha(source.files[0].1.as_bytes());
            assert_eq!(
                r.request_id,
                sha(&serde_json::to_vec(&json!([
                    2,
                    CUTS,
                    [[CUTS, digest]],
                    model,
                    {},
                    [100000, 100000, 67108864, 30000]
                ]))?)
            );
            let out = checker.run(source.frame(&r)?, 5000)?;
            let mut wire: Value = serde_json::from_slice(&out.body)?;
            let status = out.status;
            let accepted = out.check(&r)?;
            let scope = json!({"kind":"full_constrained","filters":[{"key":key,"position":3,"method":method}]});
            let duties = json!(["step", ["invariant", 0], "deadlock"]);
            let expected = if safe {
                json!({"accepted_safe":{"scope":scope,"duties":duties,"states":1}})
            } else {
                json!({"accepted_violation":{"scope":scope,"duties":duties,
                    "trace":[{"k":0,"a":[0]},{"k":0,"a":[1]},{"k":0,"a":[2]}],"failure":"false","slot":0}})
            };
            assert_eq!(serde_json::to_value(accepted.outcome())?, expected);
            println!("PASS {model} {expected}");
            let tag = if safe { "accepted_safe" } else { "accepted_violation" };
            let mut bad = wire.clone();
            bad["outcome"][tag]["scope"]["filters"][0]["method"] = json!("other");
            rejected(deliver(&bad, status, &r), "route mismatch: Method");
            let mut stale = wire.clone();
            stale["outcome"][tag]["duties"] = json!(["step", "deadlock"]);
            rejected(deliver(&stale, status, &r), "duty mismatch");
            if safe {
                wire["outcome"] = json!({"accepted_violation":{"scope":scope,"duties":duties,
                    "trace":[{"k":0,"a":[0]}],"failure":"deadlock","slot":null}});
                rejected(deliver(&wire, 1, &r), "unsupported filtered deadlock replay");
            } else {
                let narrow = model.replace("_bad", "_ok");
                let other = Snapshot::read(CUTS, &narrow)?;
                let other_r = other.request(CUTS, &narrow)?;
                rejected(deliver(&wire, 1, &other_r), "foreign request id");
                wire["request_id"] = json!(other_r.request_id);
                wire["model"] = json!(narrow);
                wire["outcome"][tag]["scope"]["filters"][0]["method"] =
                    if key == "constraints" { json!("at_start") } else { json!("descending") };
                rejected(deliver(&wire, 1, &other_r), "unconfirmed admitted edge");
                let mut limited = r;
                limited.limits.max_states = 1;
                limited.request_id = limited.id()?;
                let answer = invoke(&checker, &source, &limited)?;
                let Outcome::Refused(why) = answer.outcome() else { bail!("accepted tiny cover") };
                assert_eq!(why.kind, Kind::Exhausted);
                assert_eq!(why.reason, "states");
            }
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn ordered_filters() -> Result<()> {
        let checker = native()?;
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("fan.spock");
        let entry = path.to_str().context("temporary path")?;
        let source = fs::read_to_string(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../formal/experimental/f0/frontend/v11/controls/stepped.spock"
        ))?;
        fs::write(entry, source.replace("{1, 2, 3}", "{1, 3}"))?;
        for (model, names) in [
            (
                "both_turned",
                vec![
                    ("step_constraints", 0, "rises"),
                    ("step_constraints", 0, "faults_from_three"),
                    ("constraints", 4, "below_four"),
                ],
            ),
            (
                "both",
                vec![
                    ("constraints", 2, "small"),
                    ("constraints", 2, "below_four"),
                    ("constraints", 2, "small"),
                    ("step_constraints", 4, "faults_from_three"),
                    ("step_constraints", 4, "rises"),
                    ("step_constraints", 4, "rises"),
                ],
            ),
        ] {
            let source = Snapshot::read(entry, model)?;
            let r = source.request(entry, model)?;
            let out = checker.run(source.frame(&r)?, 5000)?;
            let raw: Value = serde_json::from_slice(&out.body)?;
            let checked = out.check(&r)?;
            let filters: Vec<_> = names.iter().map(|(key,position,method)|json!({"key":key,"position":position,"method":method})).collect();
            let scope = json!({"kind":"full_constrained","filters":filters});
            let expected = json!({"accepted_safe":{"scope":scope,"duties":["step",["invariant",0],"deadlock"],"states":3}});
            assert_eq!(serde_json::to_value(checked.outcome())?, expected);
            println!("PASS {model} {expected}");
            let mut swapped = filters.clone();
            swapped.swap(0, 1);
            let mut moved = filters.clone();
            moved[0]["position"] = json!(9);
            let mut extra = filters.clone();
            extra[0]["owner"] = json!("State");
            for (replacement, reason) in [
                (json!(swapped), "route mismatch: Order"),
                (json!(moved), "route mismatch: Position"),
                (json!(&filters[1..]), "route mismatch: Length"),
                (json!(extra), "invalid reply schema"),
                (json!([["constraints", 0, "small"]]), "invalid reply schema"),
                (json!([{"key":"other","position":0,"method":"small"}]), "invalid reply schema"),
            ] {
                let mut bad = raw.clone();
                bad["outcome"]["accepted_safe"]["scope"]["filters"] = replacement;
                rejected(deliver(&bad, 0, &r), reason);
            }
            let mut bad = raw.clone();
            bad["outcome"]["accepted_safe"]["scope"]["kind"] = json!("unknown");
            rejected(deliver(&bad, 0, &r), "invalid reply schema");
            bad["outcome"] = json!({"accepted_other":raw["outcome"]["accepted_safe"]});
            rejected(deliver(&bad, 0, &r), "invalid reply schema");
            let duplicate =
                raw.to_string().replacen("\"method\":", "\"method\":\"unused\",\"method\":", 1);
            rejected(
                Delivery { status: 0, body: duplicate.into_bytes() }.check(&r),
                "invalid reply schema",
            );
            let mut extra = frame(&serde_json::to_vec(&raw)?);
            extra.push(0);
            rejected(read_reply(extra.as_slice()), "trailing reply bytes");
        }
        let fault = Snapshot::read(entry, "faulting")?;
        let r = fault.request(entry, "faulting")?;
        let checked = invoke(&checker, &fault, &r)?;
        let Outcome::Refused(why) = checked.outcome() else {
            bail!("missed second incoming fault")
        };
        assert_eq!(why.kind, Kind::Unsupported);
        assert_eq!(why.reason, "filter fault");
        println!("PASS faulting refused filter fault");
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn excluded_failures() -> Result<()> {
        let checker = native()?;
        let entry = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../formal/experimental/f0/frontend/v11/controls/constrained.spock"
        );
        for (model, reason) in [
            ("unsatisfiable", "no admitted start"),
            ("hidden_start", "excluded failure"),
            ("hidden_successor", "excluded failure"),
        ] {
            let source = Snapshot::read(entry, model)?;
            let r = source.request(entry, model)?;
            let checked = invoke(&checker, &source, &r)?;
            let Outcome::Refused(why) = checked.outcome() else {
                bail!("unexpected verdict {model}")
            };
            assert_eq!(why.kind, Kind::Unsupported);
            assert_eq!(why.reason, reason);
            println!("PASS {model} refused {reason}");
            if model != "unsatisfiable" {
                let fake = json!({"schema_version":2,"request_id":r.request_id,"model":model,"statement":STATEMENT,
                    "outcome":{"accepted_safe":{"scope":{"kind":"full_constrained","filters":[{"key":"constraints","position":2,"method":"small"}]},
                    "duties":["step",["invariant",0],"deadlock"],"states":1}}});
                let why = if model == "hidden_start" {
                    "cannot confirm raw starts"
                } else {
                    "safe reply contradicts initial behavior"
                };
                rejected(deliver(&fake, 0, &r), why);
            }
            if model == "hidden_start" {
                let fake = json!({"schema_version":2,"request_id":r.request_id,"model":model,"statement":STATEMENT,
                    "outcome":{"accepted_violation":{"scope":{"kind":"full_constrained","filters":[{"key":"constraints","position":2,"method":"small"}]},
                    "duties":["step",["invariant",0],"deadlock"],"trace":[{"k":0,"a":[9]}],"failure":"false","slot":0}}});
                rejected(deliver(&fake, 1, &r), "unconfirmed admitted start");
            }
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the compiled_source binary built by just check"]
    fn random_choice_refused_before_checker_setup() -> Result<()> {
        let target = std::env::var("CARGO_TARGET_DIR")?;
        let caller = Path::new(&target).join("debug/examples/compiled_source");
        let entry = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/compiled/language_coverage/draw.spock"
        );
        for model in ["drawn_ok", "drawn_bad"] {
            // Even a missing checker must go unnoticed on this route.
            let output =
                Command::new(&caller).args(["missing-checker", "", entry, model]).output()?;
            assert_eq!(output.status.code(), Some(15));
            assert!(output.stdout.is_empty());
            let diagnostic = String::from_utf8(output.stderr)?;
            assert_eq!(
                diagnostic,
                "transport refused: unsupported route: reserved probability (random choice)\n"
            );
            println!("PASS {model} before checker setup: {diagnostic}");
        }
        Ok(())
    }

    #[test]
    fn unused_draw_does_not_block_ordinary_choice() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("ordinary.spock");
        let entry = path.to_str().context("temporary path")?;
        fs::write(
            entry,
            r#"
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action toss(self) -> State { random x in {0, 1} { State { n: x } } }
    action split(self) -> State { any { self, State { n: 1 } } }
}
model ordinary { init = State::init; next = State::split; }
"#,
        )?;
        let snapshot = Snapshot::read(entry, "ordinary")?;
        let r = snapshot.request(entry, "ordinary")?;
        snapshot.frame(&r)?;
        session(&r)?;
        Ok(())
    }

    #[test]
    fn validator_error_preserves_engine_cause() -> Result<()> {
        let entry = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/compiled/language_pairs/last/paths.spock"
        );
        let snapshot = Snapshot::read(entry, "can_visit_ok")?;
        // Bypass route selection only to exercise a genuine session error.
        let r = snapshot.envelope(entry, "can_visit_ok", 1)?;
        rejected(
            session(&r),
            "cannot open trace validator: trace checking does not check branching properties; run `spock check` instead",
        );
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn family_delivery() -> Result<()> {
        let entry = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/compiled/language_coverage/linear.spock"
        );
        let model = "arrives_bad";
        let snap = Snapshot::read(entry, model)?;
        let mut r = snap.request(entry, model)?;
        assert_eq!(r.schema_version, 3);
        assert_eq!((r.limits.max_states, r.limits.max_steps), (10_000, 10_000));
        let checker = native()?;
        for v in [1, 2] {
            let downgraded = snap.envelope(entry, model, v)?;
            assert_ne!(r.request_id, downgraded.request_id);
            rejected(snap.frame(&downgraded), "route version mismatch");
        }
        let other = Snapshot::read(entry, "starts_bad")?;
        let other_request = other.request(entry, "starts_bad")?;
        let foreign = Snapshot::read(CUTS, "state_cut_ok")?;
        let swapped = Request { graph: &foreign.graph, ..snap.request(entry, model)? };
        rejected(snap.frame(&swapped), "graph changed");
        let answer = checker.run(snap.frame(&r)?, r.limits.timeout_ms)?;
        let raw: Value = serde_json::from_slice(&answer.body)?;
        assert_eq!(answer.status, 1);
        answer.check(&r)?;
        rejected(deliver(&raw, 1, &other_request), "family delivery: Identity");
        rejected(deliver(&raw, 0, &r), "reply exit mismatch");
        let mut wrong = raw.clone();
        wrong["schema_version"] = json!(2);
        rejected(deliver(&wrong, 1, &r), "family delivery: Version");
        let mut moved = raw.clone();
        moved["place"]["position"] = json!(0);
        rejected(deliver(&moved, 1, &r), "family delivery: Place");
        let mut open = raw.clone();
        open["finding"]["loop"]["back"] = json!(2);
        rejected(deliver(&open, 1, &r), "family delivery: Replay(WrongReturnIndex)");
        let mut edge = raw.clone();
        edge["finding"]["loop"]["path"][1]["a"][0] = json!(7);
        rejected(deliver(&edge, 1, &r), "family delivery: Replay(MissingStep(1))");
        // Rebind the counterexample to an asymmetric request. One step
        // cannot close its two-state loop, even with room for 10k states.
        let mut tight = snap.request(entry, model)?;
        tight.limits.max_steps = 1;
        tight.request_id = tight.id()?;
        let mut short = raw.clone();
        short["request_id"] = json!(tight.request_id);
        rejected(deliver(&short, 1, &tight), "family delivery: Replay(Limit)");
        // Two states do fit in one step for a branch path.
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/compiled/language_pairs/last/paths.spock"
        );
        let branch = Snapshot::read(path, "stays_small_bad")?;
        let mut req = branch.request(path, "stays_small_bad")?;
        let reply = checker.run(branch.frame(&req)?, req.limits.timeout_ms)?;
        let mut witness: Value = serde_json::from_slice(&reply.body)?;
        reply.check(&req)?;
        assert_eq!(witness["finding"]["path"]["states"].as_array().unwrap().len(), 2);
        req.limits.max_steps = 1;
        req.request_id = req.id()?;
        witness["request_id"] = json!(req.request_id);
        deliver(&witness, 1, &req)?;
        println!("PASS max_steps=1 admits two branch states but not two loop states");
        let mut fake = raw;
        fake["replay"] = json!("replayed_completely");
        rejected(deliver(&fake, 1, &r), "family delivery: Malformed");
        r.limits.max_states = 1;
        r.request_id = r.id()?;
        let limited = invoke(&checker, &snap, &r)?;
        let Outcome::Refused(why) = limited.outcome() else { bail!("expected exhaustion") };
        assert_eq!(why.kind, Kind::Exhausted);
        Ok(())
    }

    #[test]
    #[ignore = "requires exported metadata supplied by just check families"]
    fn family_plan_fields() -> Result<()> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Fields {
            statement: plan::Family,
            labels: Vec<plan::Label>,
            duties: Vec<Duty>,
            place: plan::Occurrence,
            description: plan::Description,
        }
        let plans = PathBuf::from(std::env::var("FAMILY_PLANS")?);
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        let data = fs::read_to_string(plans.join("../metadata.jsonl"))?;
        let mut rows = 0;
        for row in data.lines() {
            let (file, model, fields): (String, String, Fields) = serde_json::from_str(row)?;
            let root = if file.starts_with("repro_") { &plans } else { &repo };
            let path = root.join(&file);
            let snap = Snapshot::read(path.to_str().context("path")?, &model)?;
            let Selection::Family(p) = snap.selected()? else { bail!("wrong route for {row}") };
            assert_eq!(fields.statement, p.family(), "{row}");
            assert_eq!(fields.labels, p.labels(), "{row}");
            assert_eq!(fields.place, p.place(), "{row}");
            let duties = fields.duties.iter().map(route::Duty::from).collect::<Vec<_>>();
            assert_eq!(duties, p.duties(), "{row}");
            assert_eq!(&fields.description, p.description(), "{row}");
            println!("METADATA {row}");
            rows += 1;
        }
        assert_eq!(rows, 119);
        Ok(())
    }

    #[test]
    fn replay_scope_tracks_unchecked_conjuncts() -> Result<()> {
        use family::replay::Label;
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("replay.spock");
        let entry = path.to_str().context("path")?;
        for (tail, want) in [
            ("", Label::ReplayedCompletely),
            (" && eventually(State::one)", Label::StepsReplayedFairnessAndPropertyByProvedChecker),
        ] {
            let source = r#"
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action toggle(self) -> State { State { n: 1 - self.n } }
    fn one(self) -> Bool { self.n == 1 }
    fn query() -> Temporal { always(State::one)TAIL }
}
model m { init = State::init; next = State::toggle; deadlock = false; properties = [State::query]; }
"#;
            fs::write(entry, source.replace("TAIL", tail))?;
            let snap = Snapshot::read(entry, "m")?;
            let r = snap.request(entry, "m")?;
            let Selection::Family(p) = &r.selection else { bail!("wrong route") };
            assert_eq!(spock_engine::trace::unchecked(p.program).is_empty(), tail.is_empty());
            assert_eq!(p.duties(), &[route::Duty::Step]);
            // The same finite violation and two real steps in both cases.
            let finding = family::Finding::Loop {
                slot: 0,
                path: serde_json::from_str(r#"[{"k":0,"a":[0]},{"k":0,"a":[1]}]"#)?,
                back: 0,
            };
            let frame = json!({
                "schema_version": family::VERSION, "request_id": r.request_id, "model": r.model,
                "statement": p.family(), "labels": p.labels(), "place": p.place(),
                "scope": "full", "duties": [Duty::Named(Tag::Step)],
                "description": p.description(), "finding": finding
            });
            let raw =
                family::check(p, &r.request_id, &serde_json::to_vec(&frame)?, r.limits.max_states)
                    .map_err(|e| anyhow::anyhow!("{e:?}"))?;
            assert_eq!(raw.replay(), Some(Label::ReplayedCompletely));
            let published: Value = serde_json::from_str(&deliver(&frame, 1, &r)?.json()?)?;
            assert_eq!(published["failed"]["reply"], frame);
            assert_eq!(published["failed"]["replay"], serde_json::to_value(want)?);
            println!("REPLAY checked scope {want:?}");
        }
        Ok(())
    }

    #[test]
    fn unconnected_families() -> Result<()> {
        let root = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/compiled/");
        for (name, model, reason) in [
            ("language_pairs/first/history.spock", "history_ok", "past"),
            ("language_pairs/last/chances.spock", "certain_ok", "reserved probability"),
            ("language_coverage/visits.spock", "bounded_ok", "mixed duties"),
        ] {
            let entry = format!("{root}{name}");
            let snap = Snapshot::read(&entry, model)?;
            let Err(why) = snap.request(&entry, model) else { bail!("unexpected route {model}") };
            ensure!(
                why.to_string().starts_with(&format!("unsupported route: {reason} (")),
                "{model}: {why}"
            );
            println!("PASS {model} {why}");
        }
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("mix.spock");
        let entry = path.to_str().context("temporary path")?;
        let mut text = fs::read_to_string(CUTS)?;
        text.push_str("\nmodel steps { ..base; step_properties = [State::successor]; }\nmodel mixed { ..steps; constraints = [State::in_cycle]; }\nmodel none { ..state_cut_ok; refines = []; }\n");
        fs::write(entry, text)?;
        for (model, why) in [("mixed", route::Refusal::Mixed), ("none", route::Refusal::Pending)] {
            let snap = Snapshot::read(entry, model)?;
            assert_eq!(snap.select().as_ref().err(), Some(&why));
            assert!(snap.request(entry, model).is_err());
            if model == "mixed" {
                rejected(step::Call::bind(snap), "mixed step request");
            }
            println!("PASS {model} before framing {why:?}");
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn filtered_collection_trace() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("crossing.spock");
        let entry = path.to_str().context("temporary path")?;
        let src = fs::read_to_string(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../specs/missionaries_and_cannibals.spock"
        ))?;
        fs::write(
            entry,
            src.replace(
                "impl State {",
                "impl State {\n fn capacity(self) -> Bool { self.who_is_on_bank[East].len() <= 6 }",
            )
            .replace("model three_each {", "model three_each {\n constraints = [State::capacity];"),
        )?;
        let source = Snapshot::read(entry, "three_each")?;
        let r = source.request(entry, "three_each")?;
        assert_eq!(r.schema_version, 2);
        let checked = invoke(&native()?, &source, &r)?;
        let Outcome::AcceptedViolation(v) = checked.outcome() else {
            bail!("missing filtered collection trace")
        };
        assert_eq!(v.slot, Some(0));
        assert!(matches!(v.failure, Failure::False));
        assert!(v.trace.len() > 1);
        println!("PASS v2 Map<Bank,Set<Person>> false slot 0 {} states", v.trace.len());
        Ok(())
    }

    #[test]
    fn delivery_failures() -> Result<()> {
        let snapshot = Snapshot::read(IMPORTED, "below_ok")?;
        let r = snapshot.request(IMPORTED, "below_ok")?;
        let reply = json!({"schema_version":1,"request_id":r.request_id,"model":r.model,
            "statement":STATEMENT,"outcome":{"refused":{"kind":"unsupported","reason":"control"}}});
        let wire = frame(reply.to_string().as_bytes());
        let run =
            |bytes: &[u8], end: &str| child(bytes, end)?.run(snapshot.frame(&r)?, 5000)?.check(&r);
        let refusal = run(&wire, "exit 15")?;
        let Outcome::Refused(reason) = refusal.outcome() else { bail!("expected refusal") };
        assert_eq!(reason.kind, Kind::Unsupported);
        assert_eq!(reason.reason, "control");
        for (field, value, reason) in [
            ("schema_version", json!(2), "wrong reply version"),
            ("request_id", json!("0".repeat(64)), "foreign request id"),
            ("model", json!("another"), "wrong reply model"),
            ("statement", json!("another"), "wrong statement"),
            ("extra", json!(1), "invalid reply schema"),
        ] {
            let mut bad = reply.clone();
            bad[field] = value;
            rejected(run(&frame(bad.to_string().as_bytes()), "exit 15"), reason);
        }
        let dup = format!("{{\"schema_version\":1,{}", &reply.to_string()[1..]);
        rejected(run(&frame(dup.as_bytes()), "exit 15"), "invalid reply schema");
        rejected(run(&wire[..wire.len() - 1], "exit 15"), "truncated reply");
        rejected(run(&wire.repeat(2), "exit 15"), "second reply header");
        rejected(run(&[wire.as_slice(), b"!"].concat(), "exit 15"), "trailing reply bytes");
        rejected(run(&(REPLY as u32 + 1).to_be_bytes(), "exit 15"), "reply too large");
        rejected(run(&wire, "exit 0"), "reply exit mismatch");
        rejected(run(&wire, "kill -KILL $$"), "checker killed");
        let mut success = reply.clone();
        success["outcome"] = json!({"accepted_safe":{"scope":"full","duties":["step",["invariant",0],"deadlock"],"states":2}});
        let safe = frame(success.to_string().as_bytes());
        rejected(run(&safe, "echo noise >&2; exit 0"), "stderr on verdict");
        rejected(run(&safe, "exit 1"), "reply exit mismatch");
        rejected(child(&wire, "exec /bin/sleep 10")?.run(snapshot.frame(&r)?, 200), "timeout");
        Ok(())
    }

    #[test]
    #[ignore = "requires the prebuilt native executable supplied by just check"]
    fn native_frames() -> Result<()> {
        let path = std::env::var("NATIVE")?;
        rejected(Checker::pin(Path::new(&path), &"0".repeat(64)), "program digest mismatch");
        let checker = Checker::pin(Path::new(&path), &std::env::var("NATIVE_SHA256")?)?;
        let snapshot = Snapshot::read(SETS, "empty_set_ok")?;
        let r = snapshot.request(SETS, "empty_set_ok")?;
        let wire = snapshot.frame(&r)?;
        let check = |bytes, kind, reason: &str| -> Result<()> {
            let delivery = checker.run(bytes, 5000)?;
            assert_eq!(delivery.status, 15);
            let reply: Envelope = serde_json::from_slice(&delivery.body)?;
            let Outcome::Refused(why) = reply.outcome else { bail!("expected refusal") };
            assert_eq!(why.kind, kind);
            assert_eq!(why.reason, reason);
            println!("native refused: {reason}");
            Ok(())
        };
        for (field, value, reason) in [
            ("schema_version", json!(2), "wrong schema version"),
            ("schema_version", json!("1"), "wrong schema version"),
            ("duties", json!([]), "unexpected or missing field"),
            ("proposal", json!({}), "unexpected or missing field"),
            ("model", json!("other"), "graph selection mismatch"),
        ] {
            let mut bad = serde_json::to_value(&r)?;
            bad[field] = value;
            check(frame(&serde_json::to_vec(&bad)?), Kind::Invalid, reason)?;
        }
        check(frame(br#"{"a":0,"a":1}"#), Kind::Invalid, "invalid JSON")?;
        // Duplicate a valid value so first/last-wins parsers would accept it.
        let text = std::str::from_utf8(&wire[4..])?;
        for (parent, key, value) in [
            ("limits", "max_states", json!(r.limits.max_states)),
            ("graph", "entry", json!(r.entry)),
        ] {
            let prefix = format!(r#""{parent}":{{"#);
            let bad = text.replacen(&prefix, &format!(r#"{prefix}"{key}":{value},"#), 1);
            assert_ne!(bad, text);
            check(frame(bad.as_bytes()), Kind::Invalid, "invalid JSON")?;
            println!("PASS nested duplicate {parent}.{key} refused");
        }
        check(frame(&[255]), Kind::Invalid, "invalid UTF-8")?;
        check(wire[..3].to_vec(), Kind::Invalid, "truncated header")?;
        check(wire[..wire.len() - 1].to_vec(), Kind::Invalid, "truncated request")?;
        check(wire.repeat(2), Kind::Invalid, "trailing request data")?;
        check([wire.as_slice(), b"!"].concat(), Kind::Invalid, "trailing request data")?;
        check((REQUEST as u32 + 1).to_be_bytes().to_vec(), Kind::Exhausted, "request too large")?;
        Ok(())
    }

    const SETS: &str = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/compiled/language_coverage/sets.spock"
    );

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn connected_refusals() -> Result<()> {
        let checker =
            Checker::pin(Path::new(&std::env::var("NATIVE")?), &std::env::var("NATIVE_SHA256")?)?;
        let model = "empty_set_ok";
        let good = Snapshot::read(SETS, model)?;
        let mut small = good.request(SETS, model)?;
        let original = small.request_id.clone();
        small.limits.max_states = 1;
        small.request_id = small.id()?;
        assert_ne!(small.request_id, original);
        let limited = invoke(&checker, &good, &small)?;
        let Outcome::Refused(why) = limited.outcome() else { bail!("accepted with one state") };
        assert_eq!(why.kind, Kind::Exhausted);
        assert_eq!(why.reason, "states");
        println!("PASS max_states=1 exhausted states, exit 15");

        let dir = tempfile::tempdir()?;
        let path = dir.path().join("filtered.spock");
        let entry = path.to_str().context("non-UTF8 temporary directory")?;
        let source = fs::read_to_string(SETS)?;
        let filtered = source.replacen(
            "model empty_set_ok {",
            "model empty_set_ok {\n    constraints = [State::empty_set];",
            1,
        );
        assert_ne!(source, filtered);
        fs::write(entry, filtered)?;
        let scoped = Snapshot::read(entry, model)?;
        assert_eq!(scoped.program.model.constraints.len(), 1);
        // Exercise the original v1 child-side guard via a deliberate downgrade.
        let raw = scoped.envelope(entry, model, 1)?;
        rejected(scoped.frame(&raw), "route version mismatch");
        let unsupported = checker.run(frame(&serde_json::to_vec(&raw)?), 5000)?.check(&raw)?;
        let Outcome::Refused(why) = unsupported.outcome() else { bail!("accepted a constraint") };
        assert_eq!(why.kind, Kind::Unsupported);
        assert_eq!(why.reason, "scope, filters or pending duties");
        println!("PASS constraint unsupported scope, filters or pending duties, exit 15");
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn typed_closure_graph() -> Result<()> {
        let entry = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/tests/fixtures/compiled/language_coverage/visits.spock"
        );
        let checker =
            Checker::pin(Path::new(&std::env::var("NATIVE")?), &std::env::var("NATIVE_SHA256")?)?;
        let model = "visits_ok";
        let snapshot = Snapshot::read(entry, model)?;
        assert_eq!(snapshot.request(entry, model)?.schema_version, family::VERSION);
        let request = snapshot.envelope(entry, model, 1)?;
        // Reproduce the former graph directly from the very same captured bytes.
        let mut old = snapshot.graph.clone();
        let ast = spock_syntax::parse(&snapshot.files[0].1)
            .map_err(|e| anyhow::anyhow!("{}", e.message))?;
        old["files"][0]["ast"] = serde_json::to_value(ast)?;
        assert_ne!(old, snapshot.graph);
        let legacy = Request { graph: &old, ..snapshot.envelope(entry, model, 1)? };
        let before = checker.run(frame(&serde_json::to_vec(&legacy)?), 5000)?.check(&legacy)?;
        let Outcome::Refused(why) = before.outcome() else { bail!("unnamed closure passed") };
        assert_eq!(why.kind, Kind::Invalid);
        assert_eq!(why.reason, "unexpected graph data");
        let after = checker.run(frame(&serde_json::to_vec(&request)?), 5000)?.check(&request)?;
        let Outcome::Refused(why) = after.outcome() else { bail!("accepted temporal property") };
        assert_eq!(why.kind, Kind::Unsupported);
        assert_eq!(why.reason, "scope, filters or pending duties");
        println!("PASS visits_ok raw AST: unexpected graph data, exported AST: {}", why.reason);
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn exact_rational_witness() -> Result<()> {
        // The decimal.spock pair computes with rationals but stores Int.
        // Also force a negative fractional state into an actual reply.
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("fraction.spock");
        let entry = path.to_str().context("non-UTF8 temporary directory")?;
        fs::write(
            entry,
            r#"
struct State { x: Rational }
impl State {
  action init() -> State { State { x: Rational::new(-1, 3) } }
  action stay(self) -> State { self }
  fn positive(self) -> Bool { self.x > 0.0 }
}
model fraction { init = State::init; next = State::stay; invariants = [State::positive]; }
"#,
        )?;
        let checker =
            Checker::pin(Path::new(&std::env::var("NATIVE")?), &std::env::var("NATIVE_SHA256")?)?;
        let source = Snapshot::read(entry, "fraction")?;
        let r = source.request(entry, "fraction")?;
        let answer = checker.run(source.frame(&r)?, r.limits.timeout_ms)?;
        let raw = std::str::from_utf8(&answer.body)?;
        const TAG: &str = "784637716923335095451116813990880096724179879938690296490";
        assert!(raw.contains(TAG), "{raw}");
        let altered = raw.replace(TAG, &format!("{}1", &TAG[..TAG.len() - 1]));
        let checked = answer.check(&r)?;
        assert!(serde_json::to_string(checked.outcome())?.contains(TAG));
        rejected(
            Delivery { status: 1, body: altered.into_bytes() }.check(&r),
            "wrong rational tag",
        );
        // The codec's maximum 37 base-128 digits are preserved in JSON,
        // but this is not a valid tag for a rational with signed i64 parts.
        let max = "926336713898529563388567880069503262826159877325124512315660672063305037119487";
        let text = format!(r#"{{"k":{max},"a":[-1,3]}}"#);
        let wide: WireValue = serde_json::from_str(&text)?;
        assert_eq!(serde_json::to_string(&wide)?, text);
        rejected(wide.rational(), "wrong rational tag");
        let unreduced: WireValue = serde_json::from_str(r#"{"k":0,"a":[-2,6]}"#)?;
        rejected(
            unreduced.decode(&source.program, source.program.state_fields()[0].ty),
            "noncanonical rational",
        );
        println!("PASS exact -1/3 tag {TAG}, adjacent tag and 37-digit out-of-domain tag refused");
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn corpus_map_witnesses() -> Result<()> {
        let checker = native()?;
        let specs = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs");
        for (file, model, map, slot, states) in
            [("lost_update", "two_procs", 1, 0, 5), ("spanning", "mc", 0, 1, 3)]
        {
            let entry = format!("{specs}/{file}.spock");
            let source = Snapshot::read(&entry, model)?;
            let mut r = source.request(&entry, model)?;
            r.limits.max_states = 10_000;
            r.limits.max_steps = 10_000;
            r.request_id = r.id()?;
            let delivery = checker.run(source.frame(&r)?, r.limits.timeout_ms)?;
            let body = delivery.body.clone();
            let checked = delivery.check(&r)?;
            let Outcome::AcceptedViolation(original) = checked.outcome() else {
                bail!("missing {model} map witness")
            };
            assert!(matches!(original.failure, Failure::False));
            assert_eq!(original.slot, Some(slot));
            assert_eq!(original.trace.len(), states);
            println!("PASS {file} {model} false slot {slot}, {states} states");

            // Recheck each independent mutation with the original bindings and exit status.
            let forge = |change: &dyn Fn(&mut Violation) -> Result<()>| -> Result<Checked> {
                let mut reply: Envelope = serde_json::from_slice(&body)?;
                let Outcome::AcceptedViolation(v) = &mut reply.outcome else {
                    bail!("wrong outcome")
                };
                change(v)?;
                Delivery { status: 1, body: serde_json::to_vec(&reply)? }.check(&r)
            };
            rejected(
                forge(&|v| {
                    let field = &mut v.trace[0].a[map];
                    let mut pairs: Vec<Constructor> = serde_json::from_str(field.0.get())?;
                    pairs[1].a[0] = WireValue(pairs[0].a[0].0.clone());
                    *field = WireValue(serde_json::value::to_raw_value(&pairs)?);
                    Ok(())
                }),
                "invalid trace value (DuplicateKey)",
            );
            rejected(
                forge(&|v| {
                    v.trace[0].a.swap(0, 1);
                    Ok(())
                }),
                "invalid trace value (ElementType)",
            );
            rejected(
                forge(&|v| {
                    v.trace.pop();
                    Ok(())
                }),
                "unconfirmed trace endpoint",
            );
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected native executable supplied by just check"]
    fn replay_collection_trace() -> Result<()> {
        let entry =
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/missionaries_and_cannibals.spock");
        let checker =
            Checker::pin(Path::new(&std::env::var("NATIVE")?), &std::env::var("NATIVE_SHA256")?)?;
        let source = Snapshot::read(entry, "three_each")?;
        let r = source.request(entry, "three_each")?;
        let delivery = checker.run(source.frame(&r)?, r.limits.timeout_ms)?;
        let mut changed: Envelope = serde_json::from_slice(&delivery.body)?;
        let checked = delivery.check(&r)?;
        let Outcome::AcceptedViolation(original) = checked.outcome() else {
            bail!("missing collection witness")
        };
        assert!(matches!(original.failure, Failure::False));
        assert_eq!(original.slot, Some(0));
        assert!(original.trace.len() > 1);
        let Outcome::AcceptedViolation(v) = &mut changed.outcome else {
            bail!("wrong collection outcome")
        };
        // The boat cannot finish on East when everyone has crossed to West.
        // Change only that field, preserving the type, the maps and the length.
        let end = v.trace.last_mut().context("empty trace")?;
        let bank = end.a.first_mut().context("missing boat")?;
        assert_eq!(bank.object::<Constructor>()?.k, 1);
        *bank = serde_json::from_str(r#"{"k":0,"a":[]}"#)?;
        let forged = Delivery { status: 1, body: serde_json::to_vec(&changed)? };
        rejected(forged.check(&r), "foreign trace edge");
        println!(
            "PASS three_each false slot 0, {} states and altered endpoint",
            original.trace.len()
        );
        Ok(())
    }

    #[test]
    #[ignore = "requires the connected and corrupted search builds supplied by just check"]
    fn connected_verdicts() -> Result<()> {
        let checker =
            Checker::pin(Path::new(&std::env::var("NATIVE")?), &std::env::var("NATIVE_SHA256")?)?;
        let good = Snapshot::read(SETS, "empty_set_ok")?;
        let ok = good.request(SETS, "empty_set_ok")?;
        let safe = checker.run(good.frame(&ok)?, ok.limits.timeout_ms)?;
        let mut safe_json: Value = serde_json::from_slice(&safe.body)?;
        let checked = safe.check(&ok)?;
        let expected = json!(["step", ["invariant", 0], "deadlock"]);
        assert_eq!(
            serde_json::to_value(checked.outcome())?,
            json!({
                "accepted_safe":{"scope":"full","duties":expected,"states":2}
            })
        );
        println!("PASS safe exit 0, two states and all duties");

        let bad = Snapshot::read(SETS, "empty_set_bad")?;
        let r = bad.request(SETS, "empty_set_bad")?;
        let violation = checker.run(bad.frame(&r)?, r.limits.timeout_ms)?;
        let original: Value = serde_json::from_slice(&violation.body)?;
        let checked = violation.check(&r)?;
        assert_eq!(
            serde_json::to_value(checked.outcome())?,
            json!({
                "accepted_violation":{"scope":"full","duties":expected,
                    "trace":[{"k":0,"a":[0]},{"k":0,"a":[2]}],"failure":"false","slot":0}
            })
        );
        println!("PASS violation exit 1, all duties, 0 to 2, false slot 0");

        let deliver = |reply: &Value, end: &str| {
            child(&frame(&serde_json::to_vec(reply)?), end)?.run(bad.frame(&r)?, 5000)?.check(&r)
        };
        // Start from the genuine checked answer. Keep the envelope and
        // agreement with process status intact on every semantic mutation.
        deliver(&original, "exit 1")?;
        let mut missing = safe_json.clone();
        missing["outcome"]["accepted_safe"]["duties"] = json!(["step", "deadlock"]);
        let altered = child(&frame(&serde_json::to_vec(&missing)?), "exit 0")?;
        rejected(altered.run(good.frame(&ok)?, 5000)?.check(&ok), "duty mismatch");
        for (failure, slot, reason) in [
            ("step", Value::Null, "step fault replay unavailable"),
            ("fault", json!(0), "predicate fault replay unavailable"),
            ("fault", json!(1), "unconfirmed trace endpoint"),
        ] {
            let mut altered = original.clone();
            let v = &mut altered["outcome"]["accepted_violation"];
            v["trace"] = json!([{"k":0,"a":[0]}]);
            v["failure"] = json!(failure);
            v["slot"] = slot;
            rejected(deliver(&altered, "exit 1"), reason);
        }
        for (key, value, reason) in [
            ("duties", json!(["step", "deadlock"]), "duty mismatch"),
            ("trace", json!([{"k":0,"a":[1]},{"k":0,"a":[2]}]), "foreign trace start"),
            ("trace", json!([{"k":0,"a":[0]},{"k":0,"a":[1]}]), "foreign trace edge"),
            ("trace", json!([{"k":0,"a":[0]}]), "unconfirmed trace endpoint"),
            (
                "trace",
                json!([{"k":0,"a":[0]},{"k":0,"a":[0]},{"k":0,"a":[2]}]),
                "unrecorded trace step",
            ),
            ("trace", json!([{"k":0,"a":[]}]), "wrong trace arity"),
            ("slot", json!(1), "wrong failure slot"),
        ] {
            let mut altered = original.clone();
            altered["outcome"]["accepted_violation"][key] = value;
            rejected(deliver(&altered, "exit 1"), reason);
        }
        safe_json["request_id"] = json!(r.request_id);
        safe_json["model"] = json!(r.model);
        rejected(deliver(&safe_json, "exit 0"), "safe reply contradicts initial behavior");

        let faulty = Checker::pin(
            Path::new(&std::env::var("BAD_SEARCH")?),
            &std::env::var("BAD_SEARCH_SHA256")?,
        )?;
        let checked = invoke(&faulty, &good, &ok)?;
        let Outcome::Refused(why) = checked.outcome() else { bail!("accepted incomplete cover") };
        assert_eq!(why.kind, Kind::Invalid);
        assert_eq!(why.reason, "unclean tree");
        println!("PASS omitted successor rejected by checkBytes as invalid unclean tree, exit 15");
        Ok(())
    }
}

#[cfg(test)]
#[path = "compiled_native/projected_controls.rs"]
mod projected_controls;
