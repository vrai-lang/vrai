//! Experimental v5 composition reply reader and integration controls.
//! Like Delivery::check, this authenticates no executable. The supervisor must
//! pin the producer of the observed reply and enforce the wall deadline.
use anyhow::{Context, Result, bail, ensure};
use serde::Deserialize;
use serde_json::{Value, json, value::RawValue};
use sha2::{Digest, Sha256};
use spock_engine::trace::{Outcome, Session};
use spock_ir::{Event, Program, Seen};
use spock_syntax::ast::{self, Given, Item, ModelEntry};
use spock_types::{Constants, Disk, Entry, FileIdentity, FileIdentityError, Files, SourceRoot};
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{self, Read, Write};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

#[path = "../trace_values/collections.rs"]
mod collections;
#[path = "../../../spock_types/examples/graph/mod.rs"]
mod graph;

const REQUEST: usize = 64 << 20;
const REPLY: usize = 16 << 20;
const STATES: usize = 10_000;
const STEPS: usize = 100_000;
const TIMEOUT: u64 = 30_000;

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

// Resolve bases before comparing positions. Replacements retain the base's
// position and take their origin from the actual overriding entry.
fn merged<'a>(file: &'a ast::File, model: &str) -> Result<Vec<(&'a ModelEntry, &'a str, usize)>> {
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
    let mut positions = HashMap::new();
    let mut entries = Vec::new();
    for m in chain.into_iter().rev() {
        let mut own = HashSet::new();
        for (index, entry) in m.entries.iter().enumerate() {
            let key = match entry {
                ModelEntry::Type { .. } => ("type", &entry.handler().context("handler")?.0.text),
                ModelEntry::Const { name, .. } => ("const", &name.text),
                ModelEntry::Atoms { ty, .. } => ("atoms", &ty.text),
                ModelEntry::Set { key, .. }
                    if matches!(
                        key.text.as_str(),
                        "init" | "next" | "invariants" | "deadlock" | "terminal" | "assumptions"
                    ) =>
                {
                    ("setting", &key.text)
                }
                _ => bail!("unsupported setting"),
            };
            ensure!(own.insert(key), "duplicate setting");
            let slot = *positions.entry(key).or_insert(entries.len());
            let item = (entry, m.name.text.as_str(), index);
            if let Some(old) = entries.get_mut(slot) {
                *old = item;
            } else {
                entries.push(item);
            }
        }
    }
    Ok(entries)
}

// Mirror only the placement data, never the proof or the search. The graph
// contains the entry first, used_files in dependency order after that.
fn placement(files: &[(String, ast::File)], model: &str) -> Result<Value> {
    let ((entry, first), deps) = files.split_first().context("entry")?;
    let es = merged(first, model)?;
    let handlers: Vec<_> = es
        .iter()
        .enumerate()
        .filter_map(|(i, (e, _, _))| {
            e.handler().map(|(a, b)| (a.text.as_str(), b.text.as_str(), i))
        })
        .collect();
    let mut counts = HashMap::new();
    for (_, h, _) in &handlers {
        *counts.entry(*h).or_insert(0usize) += 1;
    }
    let mut copies = Vec::new();
    let mut bindings = Vec::new();
    for (effect, handler, pos) in handlers {
        let name = if counts.get(handler).copied().unwrap_or_default() > 1 {
            let copy = format!("{handler} as {effect}");
            copies.push(json!([effect, handler, copy]));
            copy
        } else {
            handler.to_owned()
        };
        bindings.push(json!([effect, name, pos]));
    }
    let inherits = first
        .items
        .iter()
        .any(|i| matches!(i, Item::Model(m) if m.name.text == model && m.base.is_some()));
    let imported = !deps.is_empty() || !copies.is_empty() || (inherits && !bindings.is_empty());
    if !imported {
        return Ok(json!(["ComposeStatementV11.Claim", bindings, []]));
    }
    let mut origins: Vec<_> = es.iter().map(|(_, m, i)| json!(["entry", entry, m, i])).collect();
    let mut items = Vec::new();
    for (path, file) in deps.iter().chain(files.first()) {
        for (index, item) in file.items.iter().enumerate() {
            let extra = match item {
                Item::Use(_) => continue,
                Item::Model(_) if path != entry => continue,
                Item::Const(c) if c.value.is_some() => {
                    origins.push(json!(["value", path, index]));
                    0
                }
                Item::Struct(s) if path == entry => {
                    counts.get(s.name.text.as_str()).copied().unwrap_or_default()
                }
                Item::Impl(i) if path == entry && i.trait_path.is_none() => {
                    counts.get(i.ty.text.as_str()).copied().unwrap_or_default()
                }
                _ => 0,
            };
            items.push(json!([path, index]));
            if extra > 1 {
                for _ in 0..extra {
                    items.push(json!([path, index]));
                }
            }
        }
        for (index, item) in file.items.iter().enumerate() {
            if let Item::Use(u) = item {
                for (k, a) in u.givens.iter().enumerate() {
                    if matches!(a, Given::Const { .. }) {
                        origins.push(json!(["given", path, index, k]));
                    }
                }
            }
        }
    }
    Ok(json!(["ComposeStatementV11.ImportClaim", bindings, [items, origins, copies]]))
}

pub struct Plan<'a> {
    program: &'a Program,
    header: Value,
    states: usize,
    steps: usize,
    timeout_ms: u64,
}

impl<'a> Plan<'a> {
    // The standalone transaction keeps its original bounds. An embedded
    // caller can tighten them to the policy hashed into this request.
    pub fn bounded(mut self, states: usize, steps: usize, timeout_ms: u64) -> Self {
        self.states = self.states.min(states);
        self.steps = self.steps.min(steps);
        self.timeout_ms = self.timeout_ms.min(timeout_ms);
        self
    }

    pub fn bind(files: &[(String, ast::File)], p: &'a Program, request_id: &str) -> Result<Self> {
        ensure!(
            request_id.len() == 64
                && request_id.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
            "request ID"
        );
        let m = &p.model;
        ensure!(
            m.hidden.is_empty()
                && m.constraints.is_empty()
                && m.step_constraints.is_empty()
                && m.step_properties.is_empty()
                && m.properties.is_empty()
                && m.refinements.is_empty()
                && m.fairness.is_empty()
                && m.inductive.is_empty()
                && !m.assumptions_only
                && m.inputs.is_none()
                && m.environment.is_none()
                && m.covers.is_empty()
                && m.rankings.is_empty()
                && m.closure.is_empty()
                && m.symmetry.is_empty()
                && m.view.is_none()
                && m.log.is_none()
                && !p.probability_model().map_err(anyhow::Error::msg)?,
            "mixed or hidden"
        );
        let map = placement(files, &m.name)?;
        Ok(Self {
            program: p,
            states: STATES,
            steps: STEPS,
            timeout_ms: TIMEOUT,
            header: json!([5, request_id, m.name, "full", [], map]),
        })
    }
}

// No maps in the header, only arrays, strings and indices. Compare every
// field, including empty arrays. Keep state payloads raw until typed decoding.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct State {
    k: u32,
    a: Vec<Box<RawValue>>,
}

pub enum Finding {
    Safe(usize),
    PredicateFalse { slot: usize, trace: spock_ir::Trace },
}

pub struct Checked {
    header: Value,
    finding: Finding,
}

impl Checked {
    pub fn header(&self) -> &Value {
        &self.header
    }
    pub fn finding(&self) -> &Finding {
        &self.finding
    }
}

fn observation(p: &Program, i: usize, raw: &RawValue) -> Result<Event> {
    ensure!(raw.get().starts_with('{'), "state shape");
    let state: State = serde_json::from_str(raw.get())?;
    ensure!(state.k == 0 && state.a.len() == p.state_fields().len(), "state fields");
    let mut fields = Vec::new();
    for (arg, field) in state.a.iter().zip(p.state_fields()) {
        let limits = collections::Limits { depth: 63, bytes: REPLY };
        let value = collections::decode(p, field.ty, arg.get(), limits, &|_| bail!("rational"))?;
        fields.push(Seen::Is(value));
    }
    Ok(Event {
        line: u32::try_from(i + 1)?,
        state: Seen::Fields(fields),
        action: None,
        derived: Seen::Unknown,
        stutter: false,
        ops: None,
    })
}

fn replay(plan: &Plan<'_>, slot: usize, states: &[Box<RawValue>]) -> Result<Finding> {
    let p = plan.program;
    let n = states.len();
    ensure!((1..=plan.states).contains(&n) && n - 1 <= plan.steps, "composition path length");
    let mut events = Vec::with_capacity(n);
    for (i, raw) in states.iter().enumerate() {
        events.push(observation(p, i, raw)?);
    }
    let trace = spock_ir::Trace { events, ..Default::default() };
    let opts = spock_engine::trace::Options { max_states: plan.states };
    let mut vm = Session::open_on(p, &opts, spock_engine::Backend::Vm)
        .map_err(|why| anyhow::anyhow!("trace session: {why:?}"))?;
    let Outcome::InvariantViolated { name, at, behavior } = vm.validate(&trace).outcome else {
        bail!("unconfirmed invariant")
    };
    ensure!(at == n - 1 && behavior.len() == n, "failure endpoint");
    ensure!(
        behavior
            .iter()
            .enumerate()
            .all(|(i, m)| m.event == Some(i) && m.state.action.is_some() == (i != 0)),
        "implicit step"
    );
    let mut bounded = false;
    for field in p.state_fields() {
        p.ty_consts(field.ty, &mut |_| bounded = true);
    }
    let index = p
        .model
        .invariants
        .iter()
        .position(|id| p.fns.get(id.index()).is_some_and(|f| f.name == name))
        .context("invariant name")?;
    ensure!(slot == index + usize::from(bounded), "predicate slot");
    Ok(Finding::PredicateFalse { slot, trace })
}

impl Plan<'_> {
    /// Accept exactly one reply of the pinned checker, with its observed
    /// process status. The identifiers in the answer never select a program.
    pub fn check(&self, bytes: &[u8], status: i32, started: Instant) -> Result<Checked> {
        let limit = Duration::from_millis(self.timeout_ms);
        ensure!(started.elapsed() < limit, "timeout");
        let checked = self.read(bytes, status)?;
        ensure!(started.elapsed() < limit, "timeout");
        Ok(checked)
    }

    fn read(&self, bytes: &[u8], status: i32) -> Result<Checked> {
        ensure!(matches!(status, 0 | 1), "no verdict");
        ensure!(bytes.len() <= REPLY, "reply bytes");
        let (header, body): (Value, Box<RawValue>) = serde_json::from_slice(bytes)?;
        ensure!(
            header[1] == self.header[1] && header[2] == self.header[2],
            "composition request drift"
        );
        ensure!(header == self.header, "source binding");
        let finding = match status {
            0 => {
                let (tag, n): (String, usize) = serde_json::from_str(body.get())?;
                ensure!(tag == "safe" && (1..=self.states).contains(&n), "safe reply");
                Finding::Safe(n)
            }
            1 => {
                let (tag, slot, states): (String, usize, Vec<Box<RawValue>>) =
                    serde_json::from_str(body.get())?;
                ensure!(tag == "predicateFalse", "fault kind");
                replay(self, slot, &states)?
            }
            _ => bail!("no verdict"),
        };
        Ok(Checked { header, finding })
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

fn freeze(entry: &str, model: &str) -> Result<Fixture> {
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
    let id = sha(&serde_json::to_vec(&(
        5,
        entry,
        hashes,
        model,
        json!({}),
        (STATES, STEPS, REQUEST, TIMEOUT),
    ))?);
    // Fixture pipe only. The native owner supplies the v5 RequestBytes.
    let request = serde_json::to_vec(&(&id, model, inputs, serde_json::to_string(&graph)?))?;
    ensure!(request.len() <= REQUEST, "request size");
    Ok(Fixture { files, program, request, id })
}

fn mutations(plan: &Plan<'_>, raw: &[u8], rc: i32) -> Result<()> {
    let refuse = |x: &Value, why: &str| -> Result<()> {
        let Err(e) = plan.read(&serde_json::to_vec(x)?, rc) else { bail!("accepted {why}") };
        ensure!(e.to_string() == why, "wanted {why}, got {e}");
        Ok(())
    };
    let answer: Value = serde_json::from_slice(raw)?;
    let mut wrong = answer.clone();
    wrong[0][1] = json!("different");
    refuse(&wrong, "composition request drift")?;
    if !answer[0][5][1].as_array().context("bindings")?.is_empty() {
        let mut wrong = answer.clone();
        wrong[0][5][1][0][1] = json!("other");
        refuse(&wrong, "source binding")?;
    }
    if answer[0][5][2] != json!([]) {
        let mut wrong = answer.clone();
        wrong[0][5][2] = json!([]);
        wrong[0][5][0] = json!("ComposeStatementV11.Claim");
        refuse(&wrong, "source binding")?;
    }
    if rc == 1 {
        let mut wrong = answer.clone();
        wrong[1][1] = json!(usize::MAX);
        refuse(&wrong, "predicate slot")?;
        let mut wrong = answer.clone();
        wrong[1][2].as_array_mut().context("states")?.reverse();
        if wrong != answer {
            refuse(&wrong, "unconfirmed invariant")?;
        }
    }
    ensure!(plan.read(raw, 1 - rc).is_err(), "status drift");
    ensure!(plan.read(raw, 2).is_err(), "refusal drift");
    ensure!(plan.read(&[raw, b"[]"].concat(), rc).is_err(), "trailing frame");
    Ok(())
}

fn main() -> Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let [binary, entry, model, expected, mode] = args.as_slice() else {
        bail!("CHECKER ENTRY MODEL EXPECTED MODE")
    };
    let started = Instant::now();
    let fixture = freeze(entry, model)?;
    let plan = Plan::bind(&fixture.files, &fixture.program, &fixture.id)?;
    let mut child =
        Command::new(binary).arg(mode).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
    child.stdin.take().context("pipe")?.write_all(&fixture.request)?;
    let mut raw = Vec::new();
    child.stdout.take().context("output")?.take(REPLY as u64 + 1).read_to_end(&mut raw)?;
    let rc = child.wait()?.code().context("signal")?;
    let checked = plan.check(&raw, rc, started)?;
    ensure!(rc == expected.parse::<i32>()?, "ordinary disagreement");
    let count = match checked.finding() {
        Finding::Safe(n) => *n,
        Finding::PredicateFalse { trace, .. } => trace.events.len(),
    };
    let header = checked.header();
    println!(
        "PASS {entry} {model} status={rc} states={count} statement={} id={}",
        header[5][0], fixture.id
    );
    mutations(&plan, &raw, rc)?;
    let expired =
        Instant::now().checked_sub(Duration::from_millis(TIMEOUT + 1)).context("clock")?;
    let Err(why) = plan.check(&raw, rc, expired) else { bail!("accepted late answer") };
    ensure!(why.to_string() == "timeout", "wrong timeout refusal");
    eprintln!("PASS reply controls {model} elapsed_ms={}", started.elapsed().as_millis());
    Ok(())
}
