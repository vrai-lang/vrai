//! Experimental v6. Only a pinned checker over the same frozen graph may
//! supply this reply. The supervisor owns process and deadline enforcement.
use anyhow::{Context, Result, bail, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use spock_ir::Program;
use spock_syntax::ast::{self, ExprKind, Item, ModelEntry};
use spock_types::{Constants, Disk, Entry, FileIdentity, FileIdentityError, Files, SourceRoot};
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{self, Read, Write};
use std::process::{Command, ExitCode, Stdio};
use std::time::{Duration, Instant};
#[path = "../../../spock_types/examples/graph/mod.rs"]
mod graph;

const REQUEST: usize = 64 << 20;
const REPLY: usize = 16 << 20;
const STATES: usize = 10_000;
const STEPS: usize = 10_000;
const TIMEOUT: u64 = 30_000;

// The same clamped tuple is hashed, framed and enforced by the reader.
#[derive(Clone, Copy, serde::Serialize)]
pub struct Limits(usize, usize, usize, u64);

impl Limits {
    pub fn new(states: usize, steps: usize, bytes: usize, ms: u64) -> Self {
        Self(states.min(STATES), steps.min(STEPS), bytes.min(REQUEST), ms.min(TIMEOUT))
    }

    fn live(self, start: Instant) -> Result<()> {
        ensure!(start.elapsed() < Duration::from_millis(self.3), "timeout");
        Ok(())
    }
}

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

// Resolve inherited settings before assigning positions. A spec replaces
// inherited init/next/fairness, then expands in place, including fairness.
#[derive(Hash, PartialEq, Eq)]
enum Key<'a> {
    Const(&'a str),
    Atoms(&'a str),
    Type(String),
    Set(&'a str),
    Spec,
    Refines,
}

fn key(entry: &ModelEntry) -> Key<'_> {
    match entry {
        ModelEntry::Type { ty, .. } => Key::Type(ty.text()),
        ModelEntry::Const { name, .. } => Key::Const(&name.text),
        ModelEntry::Atoms { ty, .. } => Key::Atoms(&ty.text),
        ModelEntry::Set { key, .. } => Key::Set(&key.text),
        ModelEntry::Spec { .. } => Key::Spec,
        ModelEntry::Refines { .. } => Key::Refines,
    }
}

fn merged<'a>(file: &'a ast::File, model: &str) -> Result<Vec<&'a ModelEntry>> {
    let mut chain = Vec::new();
    let mut at = Some(model);
    let mut seen = HashSet::new();
    while let Some(name) = at {
        ensure!(seen.insert(name), "cyclic base");
        let mut found = file.items.iter().filter_map(|i| match i {
            Item::Model(m) if m.name.text == name => Some(m),
            _ => None,
        });
        let m = found.next().context("model")?;
        ensure!(found.next().is_none(), "ambiguous base");
        chain.push(m);
        at = m.base.as_ref().map(|b| b.text.as_str());
    }
    let mut entries: Vec<&ModelEntry> = Vec::new();
    for m in chain.into_iter().rev() {
        let own: HashSet<_> = m.entries.iter().map(key).collect();
        ensure!(own.len() == m.entries.len(), "duplicate setting");
        if own.contains(&Key::Spec) {
            entries.retain(|e| {
                !matches!(key(e), Key::Set("init" | "next" | "fairness")) || own.contains(&key(e))
            });
        }
        let mut positions: HashMap<_, _> =
            entries.iter().enumerate().map(|(i, e)| (key(e), i)).collect();
        for e in &m.entries {
            let index = *positions.entry(key(e)).or_insert(entries.len());
            if let Some(slot) = entries.get_mut(index) {
                *slot = e;
            } else {
                entries.push(e);
            }
        }
    }
    if let Some((pos, path)) = entries.iter().enumerate().find_map(|(i, e)| match e {
        ModelEntry::Spec { spec, .. } => Some((i, spec)),
        _ => None,
    }) {
        let [name] = path.segments.as_slice() else { bail!("imported spec") };
        let mut specs = file.items.iter().filter_map(|i| match i {
            Item::Spec(s) if s.name.text == name.text => Some(s),
            _ => None,
        });
        let spec = specs.next().context("local spec")?;
        ensure!(specs.next().is_none(), "ambiguous spec");
        ensure!(
            !entries.iter().any(|e| matches!(key(e), Key::Set("init" | "next" | "fairness"))),
            "conflicting spec"
        );
        ensure!(
            spec.entries.iter().all(|e| matches!(key(e), Key::Set("init" | "next" | "fairness"))),
            "spec settings"
        );
        entries.splice(pos..=pos, spec.entries.iter());
    }
    Ok(entries)
}

// Integrated.modules bypasses linking for one file without use or spec.
// ModelCompose appends valued constants in that case. ModuleResolve puts
// import givens and all valued declarations before the local settings.
fn prefix_len(files: &[(String, ast::File)]) -> usize {
    if let [(_, file)] = files
        && !file.items.iter().any(|i| matches!(i, Item::Spec(_) | Item::Use(_)))
    {
        return 0;
    }
    files
        .iter()
        .flat_map(|(_, file)| &file.items)
        .map(|i| match i {
            Item::Const(c) => usize::from(c.value.is_some()),
            Item::Use(u) => {
                u.givens.iter().filter(|g| matches!(g, ast::Given::Const { .. })).count()
            }
            _ => 0,
        })
        .sum()
}

type Property = (usize, usize);
type Step = (usize, usize, String);

pub struct Plan<'a> {
    id: &'a str,
    model: &'a str,
    properties: Vec<Property>,
    steps: Vec<Step>,
    assumptions: Vec<Property>,
    invariants: Vec<Property>,
    deadlock: bool,
    terminal: bool,
    limits: Limits,
}

#[derive(Deserialize)]
struct Wire(
    u8,
    String,
    String,
    String,
    String,
    String,
    Vec<Property>,
    Vec<Step>,
    usize,
    Vec<Property>,
    Vec<Property>,
    bool,
    bool,
);

/// A complete holds reply. A refusal, violation or projection cannot create it.
pub struct Checked<'a> {
    pub plan: &'a Plan<'a>,
    cover_nodes: usize,
}

impl Checked<'_> {
    pub fn cover_nodes(&self) -> usize {
        self.cover_nodes
    }
}

impl<'a> Plan<'a> {
    pub fn bind(
        files: &[(String, ast::File)],
        p: &'a Program,
        id: &'a str,
        limits: Limits,
    ) -> Result<Self> {
        ensure!(
            id.len() == 64 && id.bytes().all(|x| x.is_ascii_digit() || (b'a'..=b'f').contains(&x)),
            "id"
        );
        ensure!(!p.probability_model().map_err(anyhow::Error::msg)?, "probability");
        let model = &p.model.name;
        let offset = prefix_len(files);
        let mut assumptions = Vec::new();
        let mut invariants = Vec::new();
        let mut properties = Vec::new();
        let mut steps = Vec::new();
        let mut ids = p.model.step_properties.iter();
        for (pos, entry) in
            merged(&files.first().context("entry")?.1, model)?.into_iter().enumerate()
        {
            let pos = pos + offset;
            ensure!(!matches!(entry, ModelEntry::Refines { .. }), "open refinement");
            let ModelEntry::Set { key, value, .. } = entry else { continue };
            let items = match &value.kind {
                ExprKind::Seq(xs) => xs.as_slice(),
                _ => std::slice::from_ref(value),
            };
            match key.text.as_str() {
                "assumptions" => assumptions.extend((0..items.len()).map(|i| (pos, i))),
                "invariants" => invariants.extend((0..items.len()).map(|i| (pos, i))),
                "properties" => properties.extend((0..items.len()).map(|i| (pos, i))),
                "step_properties" => {
                    ensure!(!items.is_empty(), "empty steps");
                    for (i, x) in items.iter().enumerate() {
                        let ExprKind::Path(path) = &x.kind else { bail!("step shape") };
                        let [owner, name] = path.segments.as_slice() else { bail!("step path") };
                        let f = ids
                            .next()
                            .and_then(|id| p.fns.get(id.index()))
                            .context("step lowering")?;
                        ensure!(f.name == format!("{}::{}", owner.text, name.text), "step method");
                        steps.push((pos, i, name.text.clone()));
                    }
                }
                "constraints" | "step_constraints" | "expect" | "inductive" | "symmetry"
                | "rankings" => {
                    bail!("scope")
                }
                _ => {}
            }
        }
        ensure!(ids.next().is_none(), "extra step");
        ensure!(
            !properties.is_empty() && (properties.len() > 1 || !steps.is_empty()),
            "duty shape"
        );
        ensure!(assumptions.len() == p.model.assumptions.len(), "assumption count");
        Ok(Self {
            id,
            model,
            properties,
            steps,
            assumptions,
            invariants,
            deadlock: p.model.deadlock,
            terminal: p.model.terminal.is_some(),
            limits,
        })
    }

    pub fn properties(&self) -> &[Property] {
        &self.properties
    }
    pub fn steps(&self) -> &[Step] {
        &self.steps
    }

    pub fn check(&self, raw: &[u8], rc: i32, started: Instant) -> Result<Checked<'_>> {
        ensure!(rc == 0, "process status");
        self.limits.live(started)?;
        ensure!(raw.len() <= REPLY, "reply size");
        let Wire(
            v,
            id,
            model,
            statement,
            scope,
            out,
            properties,
            steps,
            states,
            assumptions,
            invariants,
            deadlock,
            terminal,
        ) = serde_json::from_slice(raw).context("reply schema")?;
        ensure!(v == 6 && id == self.id && model == self.model, "request");
        ensure!(
            statement == "BehaviorStatementV11.Claim" && scope == "full" && out == "holds",
            "claim"
        );
        ensure!(properties == self.properties, "properties");
        ensure!(steps == self.steps, "steps");
        ensure!(assumptions == self.assumptions, "assumptions");
        ensure!(invariants == self.invariants, "invariants");
        ensure!(deadlock == self.deadlock, "deadlock");
        ensure!(terminal == self.terminal, "terminal");
        ensure!((1..=self.limits.0).contains(&states), "states");
        self.limits.live(started)?;
        Ok(Checked { plan: self, cover_nodes: states })
    }
}

// Standalone controls use the same capture contract as compiled_source.
// File resolution finishes before lowering. No reread can change a member.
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

struct Fixture {
    files: Vec<(String, ast::File)>,
    program: Program,
    request: Vec<u8>,
    id: String,
}

fn freeze(entry: &str, model: &str, limits: Limits) -> Result<Fixture> {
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
    let files: Vec<_> = std::iter::once((entry.to_owned(), ast)).chain(used).collect();
    let mut sources = capture.sources.into_inner();
    let mut inputs = Vec::new();
    let mut nodes = Vec::new();
    for (path, tree) in &files {
        let text = sources.remove(path).context("missing or duplicate path")?;
        inputs.push((path, sha(text.as_bytes()), text));
        nodes.push(json!({"path":path,"module":root.module_of(path),"ast":tree}));
    }
    ensure!(sources.is_empty(), "extra file");
    let mut graph =
        json!({"entry":entry,"root":root.dir_path(),"files":nodes,"models":models,"lowered":{}});
    graph::add_closure_names(&mut graph["files"]);
    let hashes: Vec<_> = inputs.iter().map(|(path, digest, _)| (path, digest)).collect();
    let id = sha(&serde_json::to_vec(&(6, entry, hashes, model, json!({}), limits))?);
    // Fixture pipe only. The native owner supplies the v6 RequestBytes.
    let request =
        serde_json::to_vec(&(&id, model, inputs, serde_json::to_string(&graph)?, limits))?;
    ensure!(request.len() <= REQUEST, "request size");
    Ok(Fixture { files, program, request, id })
}

fn mutations(plan: &Plan<'_>, raw: &[u8]) -> Result<()> {
    let reject = |bytes: &[u8], code, time, why: &str| -> Result<()> {
        let Err(e) = plan.check(bytes, code, time) else { bail!("accepted {why}") };
        ensure!(e.to_string() == why, "wanted {why}, got {e}");
        Ok(())
    };
    let mut corrupt = raw.to_vec();
    corrupt.push(b'0');
    reject(&corrupt, 0, Instant::now(), "reply schema")?;
    reject(raw, 2, Instant::now(), "process status")?;
    let expired =
        Instant::now().checked_sub(Duration::from_millis(TIMEOUT + 1)).context("clock")?;
    reject(raw, 0, expired, "timeout")?;
    let parsed: Value = serde_json::from_slice(raw)?;
    for (i, x, why) in [
        (0, json!(5), "request"),
        (1, json!("other"), "request"),
        (2, json!("other"), "request"),
        (3, json!("StepStatementV11.Claim"), "claim"),
        (4, json!("projected"), "claim"),
        (5, json!("violated"), "claim"),
        (6, json!([]), "properties"),
        (7, json!([[999, 0, "other"]]), "steps"),
        (8, json!(0), "states"),
        (8, json!(plan.limits.0 + 1), "states"),
        (9, json!([[999, 0]]), "assumptions"),
        (10, json!([[999, 0]]), "invariants"),
        (11, json!(!plan.deadlock), "deadlock"),
        (12, json!(!plan.terminal), "terminal"),
    ] {
        let mut edited = parsed.clone();
        edited[i] = x;
        reject(&serde_json::to_vec(&edited)?, 0, Instant::now(), why)?;
    }
    Ok(())
}

fn main() -> Result<ExitCode> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let [binary, entry, model, expected, mode] = args.as_slice() else {
        bail!("CHECKER ENTRY MODEL EXPECTED MODE")
    };
    let started = Instant::now();
    let limits = Limits::new(STATES, STEPS, REQUEST, TIMEOUT);
    let fixture = freeze(entry, model, limits)?;
    let plan = match Plan::bind(&fixture.files, &fixture.program, &fixture.id, limits) {
        Ok(plan) => plan,
        Err(e) => {
            eprintln!("REFUSED plan {e}");
            return Ok(ExitCode::from(15));
        }
    };
    // Only the test harness asks for a separate breakdown. Never use
    // its results as a verdict or feed them back into the timed request.
    if mode == "measure" {
        let path = std::env::var_os("DUTY_PROFILE_REQUEST").context("profile path")?;
        File::create_new(path)?.write_all(&fixture.request)?;
    }
    limits.live(started)?;
    let prepared = Instant::now();
    let mut child =
        Command::new(binary).arg(mode).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
    let mut raw = Vec::new();
    let exchange = (|| -> Result<()> {
        child.stdin.take().context("pipe")?.write_all(&fixture.request)?;
        child.stdout.take().context("output")?.take(REPLY as u64 + 1).read_to_end(&mut raw)?;
        ensure!(raw.len() <= REPLY, "reply size");
        Ok(())
    })();
    if exchange.is_err() {
        let _ = child.kill();
    }
    let status = child.wait()?;
    let received = Instant::now();
    exchange?;
    let rc = status.code().context("signal")?;
    limits.live(started)?;
    if rc == 15 {
        ensure!(raw.is_empty(), "reply with refusal");
        return Ok(ExitCode::from(15));
    }
    let checked = plan.check(&raw, rc, started)?;
    ensure!(rc == expected.parse::<i32>()?, "ordinary disagreement");
    println!(
        "STATE assumptions={:?} invariants={:?} deadlock={} terminal={}",
        plan.assumptions, plan.invariants, plan.deadlock, plan.terminal
    );
    println!(
        "PASS {entry} {model} status={rc} cover_nodes={} properties={:?} steps={:?} id={}",
        checked.cover_nodes(),
        plan.properties(),
        plan.steps(),
        fixture.id
    );
    let finished = Instant::now();
    limits.live(started)?;
    eprintln!(
        "TIMING rust_setup_us={} child_us={} rust_reply_us={} total_us={}",
        prepared.duration_since(started).as_micros(),
        received.duration_since(prepared).as_micros(),
        finished.duration_since(received).as_micros(),
        finished.duration_since(started).as_micros()
    );
    mutations(&plan, &raw)?;
    eprintln!("PASS reply controls {model} elapsed_ms={}", started.elapsed().as_millis());
    Ok(ExitCode::SUCCESS)
}
