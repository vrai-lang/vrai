//! Experimental v7 finite refinement reply reader and integration controls.
//! Like Delivery::check, this authenticates no executable. The supervisor must
//! pin the producer of the observed reply and enforce the wall deadline.
use anyhow::{Context, Result, bail, ensure};
use serde::Deserialize;
use serde_json::{Value, json, value::RawValue};
use sha2::{Digest, Sha256};
use spock_engine::trace::{Outcome, Session};
use spock_ir::{Event, Program, Seen};
use spock_syntax::ast::{self, Item, ModelEntry};
use spock_types::{Constants, Disk, Entry, FileIdentity, FileIdentityError, Files, SourceRoot};
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{self, Read, Write};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

#[path = "../trace_values/collections.rs"]
pub mod collections;
#[path = "../../../spock_types/examples/graph/mod.rs"]
mod graph;

const REQUEST: usize = 64 << 20;
const REPLY: usize = 16 << 20;
const STATES: usize = 4096;
const STEPS: usize = 10_000;
const TIMEOUT: u64 = 30_000;

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

// Resolve bases before comparing positions. Replacements retain the base's
// position and take their origin from the actual overriding entry.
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
    let mut positions: HashMap<(&str, &str), usize> = HashMap::new();
    let mut entries = Vec::new();
    for m in chain.into_iter().rev() {
        let mut own = HashSet::new();
        let mut changes = Vec::new();
        for entry in &m.entries {
            let key: (&str, &str) = match entry {
                ModelEntry::Spec { .. } => ("setting", "spec"),
                ModelEntry::Refines { .. } => ("setting", "refines"),
                ModelEntry::Const { name, .. } => ("const", &name.text),
                ModelEntry::Atoms { ty, .. } => ("atoms", &ty.text),
                ModelEntry::Set { key, .. }
                    if matches!(
                        key.text.as_str(),
                        "init"
                            | "next"
                            | "fairness"
                            | "invariants"
                            | "deadlock"
                            | "terminal"
                            | "assumptions"
                    ) =>
                {
                    ("setting", &key.text)
                }
                _ => bail!("unsupported setting"),
            };
            ensure!(own.insert(key), "duplicate setting");
            changes.push((key, entry));
        }
        // As in resolve_model, compact inherited behavior before placing
        // overrides. Settings written by this child keep their old slots.
        if own.contains(&("setting", "spec")) {
            for name in ["init", "next", "fairness"] {
                let key = ("setting", name);
                if !own.contains(&key)
                    && let Some(pos) = positions.remove(&key)
                {
                    entries.remove(pos);
                    for later in positions.values_mut() {
                        if *later > pos {
                            *later -= 1;
                        }
                    }
                }
            }
        }
        for (key, item) in changes {
            let slot = *positions.entry(key).or_insert(entries.len());
            if let Some(old) = entries.get_mut(slot) {
                *old = item;
            } else {
                entries.push(item);
            }
        }
    }
    // A surviving fairness listing is outside this finite route.
    ensure!(!positions.contains_key(&("setting", "fairness")), "unsupported setting");
    Ok(entries)
}

fn path(p: &ast::Path) -> Vec<&str> {
    p.segments.iter().map(|s| s.text.as_str()).collect()
}

// Find the declaration in the frozen graph. Module paths take priority
// over the item shorthand, just as in spock_types::files::resolve_use.
// The particular map and action origins come from the lowered IDs below.
fn target<'a>(
    files: &'a [(String, ast::File)],
    root: &SourceRoot,
    spec: &ast::Path,
) -> Result<(&'a str, usize)> {
    let module = |m: &ast::ModulePath| {
        let path = root.module_file(m);
        files.iter().find(|(p, _)| p == &path)
    };
    let (name, qualifiers) = spec.segments.split_last().context("empty spec path")?;
    let mut scope = files.first().context("entry")?;
    for alias in qualifiers {
        let mut matches = scope.1.items.iter().filter_map(|item| match item {
            Item::Use(u) if u.imports == ast::UseImports::Path && u.name().text == alias.text => {
                module(&u.module)
            }
            _ => None,
        });
        let next = matches.next().context("spec import")?;
        ensure!(matches.next().is_none(), "ambiguous import");
        scope = next;
    }

    let mut found = None;
    let mut select = |unit: &'a (String, ast::File), original: &str| -> Result<()> {
        for item in &unit.1.items {
            if let Item::Spec(s) = item
                && s.name.text == original
            {
                ensure!(found.is_none(), "ambiguous target");
                found = Some((unit.0.as_str(), s));
            }
        }
        Ok(())
    };
    select(scope, &name.text)?;
    for item in &scope.1.items {
        let Item::Use(u) = item else { continue };
        match &u.imports {
            ast::UseImports::Path => {
                if u.name().text == name.text && u.givens.is_empty() && module(&u.module).is_none()
                {
                    let parent = u.module.parent().context("item import")?;
                    select(module(&parent).context("target file")?, &u.module.file.text)?;
                }
            }
            ast::UseImports::List(items) => {
                for sel in items.iter().filter(|sel| sel.local_name().text == name.text) {
                    select(module(&u.module).context("target file")?, &sel.name.text)?;
                }
            }
            ast::UseImports::Glob => select(module(&u.module).context("target file")?, &name.text)?,
        }
    }
    let (file, decl) = found.context("target declaration")?;
    // V11Refine.isFair permits an explicitly empty list. It still takes
    // a slot when this spec supplies the model's own behavior.
    let mut keys = HashSet::new();
    for entry in &decl.entries {
        let ModelEntry::Set { key, value, .. } = entry else { bail!("spec setting") };
        ensure!(keys.insert(key.text.as_str()), "duplicate spec setting");
        match key.text.as_str() {
            "init" | "next" => {}
            "fairness" if matches!(&value.kind, ast::ExprKind::Seq(xs) if xs.is_empty()) => {}
            _ => bail!("finite spec"),
        }
    }
    ensure!(keys.contains("init") && keys.contains("next"), "missing action");
    Ok((file, decl.entries.len()))
}

fn placement(
    files: &[(String, ast::File)],
    root: &SourceRoot,
    p: &Program,
) -> Result<(usize, Vec<Value>)> {
    let (entry_path, file) = files.first().context("entry")?;
    let origin = |f: u32| p.files.get(f as usize).context("declaration origin");
    let m = &p.model;

    // ModuleResolve and V11Link prepend constant arguments and valued
    // declarations. Type arguments substitute types and consume no slots.
    // Count actual lowered instances by declaration span: a shared diamond
    // counts once, two parameterizations count twice, synthetic bounds never.
    let mut prefix = HashSet::new();
    for (path, unit) in files {
        for item in &unit.items {
            if let Item::Const(c) = item
                && (path != entry_path || c.value.is_some())
            {
                prefix.insert((path, c.span.lo, c.span.hi));
            }
        }
    }
    let mut position = 0;
    for c in &p.consts {
        if prefix.contains(&(origin(c.span.file)?, c.span.lo, c.span.hi)) {
            position += 1;
        }
    }
    let mut setting = None;
    for entry in merged(file, &m.name)? {
        match entry {
            ModelEntry::Spec { spec, .. } => {
                let (_, width) = target(files, root, spec)?;
                position += width;
            }
            ModelEntry::Refines { refinements, .. } => {
                setting = Some((position, refinements));
                position += 1;
            }
            _ => position += 1,
        }
    }
    let (slot, written) = setting.context("no refinement")?;
    ensure!(written.len() == m.refinements.len(), "request count");
    let mut labels = Vec::new();
    for (i, (w, r)) in written.iter().zip(&m.refinements).enumerate() {
        let step = m.step_properties.get(i).context("step")?;
        let initial = m.properties.get(i).context("initial")?;
        ensure!(
            r.fairness.is_empty()
                && r.images.is_some()
                && r.name == format!("refines {} via {}", w.spec.text(), w.map.text())
                && p.fns.get(step.index()).is_some_and(|f| f.name == r.name)
                && initial.name == format!("{}: initial states", r.name),
            "generated predicates"
        );
        let (spec, _) = target(files, root, &w.spec)?;
        let map = origin(p.fns.get(r.map.index()).context("map")?.span.file)?;
        let init = origin(p.actions.get(r.init.index()).context("init")?.span.file)?;
        let next = origin(p.actions.get(r.next.index()).context("next")?.span.file)?;
        labels.push(json!([slot, i, path(&w.spec), path(&w.map), spec, map, init, next]));
    }
    Ok((slot, labels))
}

fn duties(p: &Program) -> Vec<Value> {
    let mut ds = vec![json!("step")];
    let mut bounded = false;
    for f in p.state_fields() {
        p.ty_consts(f.ty, &mut |_| bounded = true);
    }
    if bounded {
        ds.push(json!("range"));
    }
    for _ in &p.model.invariants {
        ds.push(json!(["invariant", ds.len() - 1]));
    }
    if p.model.terminal.is_some() {
        ds.push(json!(["terminal", ds.len() - 1]));
    }
    if p.model.deadlock {
        ds.push(json!("deadlock"));
    }
    ds
}

pub struct Plan<'a> {
    program: &'a Program,
    slot: usize,
    header: Value,
}

impl<'a> Plan<'a> {
    pub fn bind(
        files: &[(String, ast::File)],
        root: &SourceRoot,
        p: &'a Program,
        request_id: &str,
    ) -> Result<Self> {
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
                && !m.refinements.is_empty()
                && m.step_properties.len() == m.refinements.len()
                && m.properties.len() == m.refinements.len()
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

        let (slot, labels) = placement(files, root, p)?;
        Ok(Self {
            program: p,
            slot,
            header: json!([
                7,
                request_id,
                m.name,
                "RefineStatementV11.Claim",
                "full",
                [],
                [],
                duties(p),
                labels
            ]),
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
    Start { position: usize, index: usize, trace: spock_ir::Trace },
    Step { position: usize, index: usize, trace: spock_ir::Trace },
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

fn replay(
    p: &Program,
    position: usize,
    index: usize,
    start: bool,
    states: &[Box<RawValue>],
) -> Result<Finding> {
    let n = states.len();
    ensure!((1..=STATES).contains(&n) && n - 1 <= STEPS, "trace length");
    ensure!(start == (n == 1), "failure shape");
    let mut events = Vec::with_capacity(n);
    for (i, raw) in states.iter().enumerate() {
        events.push(observation(p, i, raw)?);
    }
    let trace = spock_ir::Trace { events, ..Default::default() };
    let opts = spock_engine::trace::Options { max_states: STATES };
    let mut vm = Session::open_on(p, &opts, spock_engine::Backend::Vm)
        .map_err(|why| anyhow::anyhow!("trace session: {why:?}"))?;
    // Spock lowers each written refinement to a mapped initial-state
    // predicate and a step predicate comparing both images with spec.next.
    // Check the selected violation at the final event, with no hidden hops.
    let Outcome::PropertyViolated { name, at, behavior } = vm.validate(&trace).outcome else {
        bail!("unconfirmed refinement")
    };
    ensure!(at == n - 1 && behavior.len() == n, "failure endpoint");
    ensure!(
        behavior
            .iter()
            .enumerate()
            .all(|(i, m)| m.event == Some(i) && m.state.action.is_some() == (i != 0)),
        "implicit step"
    );
    let expected = if start {
        &p.model.properties.get(index).context("initial property")?.name
    } else {
        &p.model.refinements.get(index).context("step property")?.name
    };
    ensure!(&name == expected, "wrong predicate: {name} vs {expected}");
    Ok(if start {
        Finding::Start { position, index, trace }
    } else {
        Finding::Step { position, index, trace }
    })
}

impl Plan<'_> {
    /// Accept exactly one reply of the pinned checker, with its observed
    /// process status. The identifiers in the answer never select a program.
    pub fn check(&self, bytes: &[u8], status: i32, started: Instant) -> Result<Checked> {
        let limit = Duration::from_millis(TIMEOUT);
        ensure!(started.elapsed() < limit, "timeout");
        let checked = self.read(bytes, status)?;
        ensure!(started.elapsed() < limit, "timeout");
        Ok(checked)
    }

    fn read(&self, bytes: &[u8], status: i32) -> Result<Checked> {
        ensure!(matches!(status, 0 | 1), "no verdict");
        ensure!(bytes.len() <= REPLY, "reply bytes");
        ensure!(bytes.first() == Some(&b'[') && bytes.last() == Some(&b']'), "reply framing");
        let (header, body): (Value, Box<RawValue>) = serde_json::from_slice(bytes)?;

        let expected = &self.header;
        ensure!(header[0] == expected[0], "version");
        ensure!(header[1] == expected[1] && header[2] == expected[2], "request binding");
        ensure!(
            header[3] == expected[3]
                && header[4] == expected[4]
                && header[5] == expected[5]
                && header[6] == expected[6],
            "scope"
        );
        ensure!(header[7] == expected[7], "duties");
        let labels = header[8].as_array().context("bindings")?;
        ensure!(labels.len() == self.program.model.refinements.len(), "binding count");
        for (i, b) in labels.iter().enumerate() {
            let source = &expected[8][i];
            ensure!(b[0] == source[0] && b[1] == source[1], "binding order");
            ensure!(b[2] == source[2] && b[4] == source[4], "target");
            ensure!(b[3] == source[3] && b[5] == source[5], "mapping");
            ensure!(b[6] == source[6] && b[7] == source[7], "actions");
        }
        ensure!(header == self.header, "header shape");
        let finding = match status {
            0 => {
                let (tag, n): (String, usize) = serde_json::from_str(body.get())?;
                ensure!(tag == "safe" && (1..=STATES).contains(&n), "safe reply");
                Finding::Safe(n)
            }
            1 => {
                let (tag, position, index, states): (String, usize, usize, Vec<Box<RawValue>>) =
                    serde_json::from_str(body.get())?;
                ensure!(matches!(tag.as_str(), "start" | "step"), "fault kind");
                ensure!(position == self.slot && index < labels.len(), "occurrence");
                ensure!(labels.len() == 1, "pending");
                replay(self.program, position, index, tag == "start", &states)?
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
    root: SourceRoot,
    files: Vec<(String, ast::File)>,
    program: Program,
    request: Vec<u8>,
    id: String,
}

fn freeze(entry: &str, model: &str, corpus: bool) -> Result<Option<Fixture>> {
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
    let lower = |constants| {
        spock_types::load_parsed(&ast, input, Some(model), constants)
            .map(|loaded| loaded.program)
            .map_err(|errors| anyhow::anyhow!("cannot lower selected model: {errors:?}"))
    };
    // Inventory includes symbolic models. Only inspect their requests here.
    // No abstract program can be used to bind or replay a v7 reply.
    if corpus && lower(Constants::Abstract)?.model.refinements.is_empty() {
        return Ok(None);
    }
    let program = lower(Constants::Bound)?;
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
        7,
        entry,
        hashes,
        model,
        json!({}),
        (STATES, STEPS, REQUEST, TIMEOUT),
    ))?);
    // Fixture pipe only. The native owner supplies the v7 RequestBytes.
    let request = serde_json::to_vec(&(&id, model, inputs, serde_json::to_string(&graph)?))?;
    ensure!(request.len() <= REQUEST, "request size");
    Ok(Some(Fixture { root, files, program, request, id }))
}

fn mutations(plan: &Plan<'_>, raw: &[u8], rc: i32, mode: &str) -> Result<()> {
    let reject = |x: &Value, status: i32, expected: &str| -> Result<()> {
        let Err(why) = plan.read(&serde_json::to_vec(x)?, status) else {
            bail!("accepted {expected}")
        };
        ensure!(why.to_string() == expected, "expected {expected}, got {why}");
        eprintln!("REJECT reply {why}");
        Ok(())
    };
    let answer: Value = serde_json::from_slice(raw)?;
    for (i, v, why) in [
        (0, json!(6), "version"),
        (1, json!("other"), "request binding"),
        (4, json!("partial"), "scope"),
        (5, json!(["pending"]), "scope"),
        (7, json!([]), "duties"),
    ] {
        let mut bad = answer.clone();
        bad[0][i] = v;
        reject(&bad, rc, why)?;
    }
    for (i, v, why) in [
        (0, json!(99), "binding order"),
        (2, json!(["other"]), "target"),
        (3, json!(["other"]), "mapping"),
        (4, json!("other"), "target"),
        (5, json!("other"), "mapping"),
        (6, json!("other"), "actions"),
        (7, json!("other"), "actions"),
    ] {
        let mut bad = answer.clone();
        bad[0][8][0][i] = v;
        reject(&bad, rc, why)?;
    }
    if mode == "ordered" {
        let mut bad = answer.clone();
        bad[0][8].as_array_mut().context("bindings")?.pop();
        reject(&bad, rc, "binding count")?;
        let mut bad = answer.clone();
        if answer[0][8][0][2] != answer[0][8][1][2] {
            bad[0][8][0][2] = answer[0][8][1][2].clone();
            bad[0][8][1][2] = answer[0][8][0][2].clone();
            reject(&bad, rc, "target")?;
        }
        let mut bad = answer.clone();
        bad[0][8][0][3] = answer[0][8][1][3].clone();
        bad[0][8][1][3] = answer[0][8][0][3].clone();
        reject(&bad, rc, "mapping")?;
        let mut bad = answer.clone();
        bad[1] = json!(["step", plan.slot, 1, []]);
        reject(&bad, 1, "pending")?;
    }
    if rc == 1 {
        let mut bad = answer.clone();
        bad[1][2] = json!(42);
        reject(&bad, rc, "occurrence")?;
        let mut bad = answer.clone();
        bad[1][0] = json!("unknown");
        reject(&bad, rc, "fault kind")?;
        let mut bad = answer.clone();
        bad[1][3][0]["extra"] = json!(0);
        ensure!(plan.read(&serde_json::to_vec(&bad)?, rc).is_err(), "extra state field");
        // Mutate the outer state. Its arguments may themselves be tagged values.
        let (header, body): (Value, Box<RawValue>) = serde_json::from_slice(raw)?;
        let (tag, pos, index, mut states): (String, usize, usize, Vec<Box<RawValue>>) =
            serde_json::from_str(body.get())?;
        let first = states.first_mut().context("first trace state")?;
        let fields = first.get().strip_prefix('{').context("state object")?;
        *first = RawValue::from_string(format!("{{\"k\":0,{fields}"))?;
        let duplicate = serde_json::to_string(&(header, (tag, pos, index, states)))?;
        let Err(why) = plan.read(duplicate.as_bytes(), rc) else { bail!("duplicate tag") };
        ensure!(why.to_string().contains("duplicate field `k`"), "wrong duplicate refusal: {why}");
        eprintln!("REJECT reply {why}");
        if mode == "revisit" {
            let mut bad = answer.clone();
            // 0 -> 1 -> 4 is concrete, but both images on the last edge are 0.
            bad[1][3][1]["a"][0] = json!(1);
            reject(&bad, rc, "unconfirmed refinement")?;
            let mut bad = answer.clone();
            bad[1][3].as_array_mut().context("path")?.remove(1);
            reject(&bad, rc, "unconfirmed refinement")?;
        }
    }
    ensure!(plan.read(raw, 1 - rc).is_err(), "wrong status");
    ensure!(plan.read(raw, 2).is_err(), "refusal drift");
    ensure!(plan.read(&[raw, b"[]"].concat(), rc).is_err(), "extra reply");
    ensure!(plan.read(&[raw, b" "].concat(), rc).is_err(), "trailing byte");
    Ok(())
}

fn main() -> Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let [binary, entry, model, expected, mode] = args.as_slice() else {
        bail!("CHECKER ENTRY MODEL EXPECTED MODE")
    };
    let started = Instant::now();
    let corpus = mode == "corpus";
    let Some(fixture) = freeze(entry, model, corpus)? else {
        println!("NO_REFINEMENT");
        return Ok(());
    };
    if corpus {
        let m = &fixture.program.model;
        let n = m.refinements.len();
        ensure!(n != 0, "refinement request lost during lowering");
        // Lowering generates one step and one initial property per request,
        // plus one temporal property per spec fairness condition.
        let fair: usize = m.refinements.iter().map(|r| r.fairness.len()).sum();
        println!(
            "REQUEST maps={n} spec_fair={fair} invariants={} assumptions={} properties={} steps={} fairness={} constraints={} step_constraints={} deadlock={} terminal={} inductive={} symmetry={} view={}",
            m.invariants.len(),
            m.assumptions.len(),
            m.properties.len() - n - fair,
            m.step_properties.len() - n,
            m.fairness.len(),
            m.constraints.len(),
            m.step_constraints.len(),
            m.deadlock,
            m.terminal.is_some(),
            m.inductive.len(),
            m.symmetry.len(),
            m.view.is_some()
        );
    }
    let plan = match Plan::bind(&fixture.files, &fixture.root, &fixture.program, &fixture.id) {
        Err(why) if corpus => {
            println!("REFUSED binding {why}");
            return Ok(());
        }
        other => other?,
    };
    let mut child =
        Command::new(binary).arg(mode).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
    child.stdin.take().context("pipe")?.write_all(&fixture.request)?;
    let mut raw = Vec::new();
    child.stdout.take().context("output")?.take(REPLY as u64 + 1).read_to_end(&mut raw)?;
    let rc = child.wait()?.code().context("signal")?;
    if matches!(mode.as_str(), "pending" | "concrete") {
        ensure!(
            rc == 15 && raw.is_empty() && plan.check(&raw, rc, started).is_err(),
            "expected refusal"
        );
        println!("PASS refused {mode} with no reply");
        return Ok(());
    }
    if corpus && rc == 2 && raw.is_empty() {
        // The checker prints the exact refusal on stderr.
        return Ok(());
    }
    let checked = plan.check(&raw, rc, started)?;
    if !corpus {
        ensure!(rc == expected.parse::<i32>()?, "ordinary disagreement");
    }
    let count = match checked.finding() {
        Finding::Safe(n) => *n,
        Finding::Step { trace, .. } | Finding::Start { trace, .. } => trace.events.len(),
    };
    if corpus {
        let kind = match checked.finding() {
            Finding::Safe(_) => "ok",
            Finding::Step { .. } => "step_property",
            Finding::Start { .. } => "property",
        };
        println!("CHECKED {rc} {kind} {count} {}", fixture.id);
        return Ok(());
    }
    let header = checked.header();
    println!(
        "PASS {entry} {model} status={rc} states={count} slot={} maps={} statement={} id={}",
        plan.slot,
        fixture.program.model.refinements.len(),
        header,
        fixture.id
    );
    mutations(&plan, &raw, rc, mode)?;
    let expired =
        Instant::now().checked_sub(Duration::from_millis(TIMEOUT + 1)).context("clock")?;
    let Err(why) = plan.check(&raw, rc, expired) else { bail!("accepted late answer") };
    ensure!(why.to_string() == "timeout", "wrong timeout refusal");
    eprintln!("PASS reply controls {model} elapsed_ms={}", started.elapsed().as_millis());
    Ok(())
}
