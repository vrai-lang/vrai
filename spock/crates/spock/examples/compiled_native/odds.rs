//! Experimental v11. One pinned transaction over one frozen model.
//! The checker proves the outcomes. This boundary independently inventories
//! the request, checks delivery, and corroborates initial observations.
use crate::{Checker, Constructor, Delivery, Request, Selection, Snapshot, WireValue};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use spock_engine::trace;
use spock_ir::{ProbabilityOp, Program, Seen, Temporal};
use spock_syntax::ast::{self, ExprKind, Item, ModelEntry};
use std::collections::{HashMap, HashSet};
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;
use std::time::Duration;

pub(crate) const VERSION: u8 = 11;
const NOTICE: &str = "Spock used a prebuilt checker for this fixed-model scope and generated no kernel proof to replay. This result relies on faithful source translation and decoding, accurate delivery, and the checker’s compiler, linker and runtime. Spock checked every listed probability question in order. Each result stands on its own. A refutation names a legal start where that question fails.";

pub(crate) fn selected(p: &Program) -> bool {
    p.model.properties.iter().any(|q| matches!(q.formula, Temporal::Probability(..)))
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

// The source snapshot stores dependencies in postorder after the entry.
// ModuleResolve visits them first, then the entry. ModelCompose alone
// instead appends valued declarations after the local settings.
fn bindings(snapshot: &Snapshot) -> Result<(Vec<String>, Vec<String>)> {
    let ((entry, root), deps) = snapshot.trees.split_first().context("missing source")?;
    let linked =
        !deps.is_empty() || root.items.iter().any(|i| matches!(i, Item::Spec(_) | Item::Use(_)));
    let mut names = Vec::new();
    let files = snapshot
        .graph
        .get("files")
        .and_then(serde_json::Value::as_array)
        .context("source files")?;
    let mut modules = HashMap::new();
    for file in files {
        if let Some(name) = file.get("module").and_then(serde_json::Value::as_str) {
            let path =
                file.get("path").and_then(serde_json::Value::as_str).context("source path")?;
            ensure!(modules.insert(name, path).is_none(), "ambiguous module");
        }
    }
    for (path, file) in deps.iter().chain(snapshot.trees.first()) {
        for item in &file.items {
            if let Item::Use(u) = item {
                for arg in &u.givens {
                    let ast::Given::Const { name, .. } = arg else { bail!("type argument") };
                    let dst =
                        modules.get(u.module.text().as_str()).context("missing given module")?;
                    names.push(format!("const:{dst}#{}", name.text));
                }
            }
        }
        for item in &file.items {
            if let Item::Const(c) = item
                && c.value.is_some()
            {
                let name = &c.name.text;
                names.push(if path == entry {
                    format!("const:{name}")
                } else {
                    format!("const:{path}#{name}")
                });
            }
        }
    }
    Ok(if linked { (names, Vec::new()) } else { (Vec::new(), names) })
}

#[derive(Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Operator {
    PositivelyExists,
    PositivelyAll,
    AlmostSurely,
}

impl From<ProbabilityOp> for Operator {
    fn from(op: ProbabilityOp) -> Self {
        match op {
            ProbabilityOp::PositivelyExists => Self::PositivelyExists,
            ProbabilityOp::PositivelyAll => Self::PositivelyAll,
            ProbabilityOp::AlmostSurely => Self::AlmostSurely,
        }
    }
}

#[derive(Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Sign {
    Yes,
    No,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Answer {
    position: usize,
    index: usize,
    operator: Operator,
    result: Sign,
    #[serde(deserialize_with = "Option::deserialize")]
    start: Option<WireValue>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Reply {
    schema_version: u8,
    request_id: String,
    model: String,
    settings: Vec<String>,
    omitted: Vec<(String, usize)>,
    assumptions: usize,
    invariants: usize,
    deadlock: bool,
    bounded: bool,
    terminal: bool,
    #[serde(deserialize_with = "crate::objects")]
    answers: Vec<Answer>,
}

#[derive(Serialize, PartialEq, Eq, Clone, Copy)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Duty {
    NoStepFault,
    Range,
    NoDeadlock,
    Assumption { position: usize, index: usize },
    Invariant { position: usize, index: usize },
    Probability { position: usize, index: usize, operator: Operator },
}

// A partial sequence of answers cannot be serialized as a decision.
#[derive(Serialize)]
#[serde(rename_all = "lowercase")]
enum ResultKind {
    Pass,
    Failure,
}

#[derive(Serialize)]
struct Decision {
    #[serde(flatten)]
    duty: Duty,
    result: ResultKind,
}

struct Inventory {
    settings: Vec<String>,
    omitted: Vec<(String, usize)>,
    bounded: bool,
    base: Vec<Duty>,
    questions: Vec<Duty>,
}

impl Inventory {
    fn read(snapshot: &Snapshot) -> Result<Self> {
        let p = &snapshot.program;
        let m = &p.model;
        ensure!(p.probability_model().map_err(anyhow::Error::msg)?, "expected probability model");
        ensure!(!p.has_ops() && p.traits.is_empty() && p.opaque_fields.is_empty(), "composition");
        ensure!(
            m.refinements.is_empty() && m.step_properties.is_empty() && m.covers.is_empty(),
            "other obligations"
        );
        let mut bounded = false;
        for field in p.state_fields() {
            p.ty_consts(field.ty, &mut |_| bounded = true);
        }
        let mut base = vec![Duty::NoStepFault];
        if bounded {
            base.push(Duty::Range);
        }
        if m.deadlock {
            base.push(Duty::NoDeadlock);
        }

        let files = &snapshot.trees;
        let root = &files.first().context("missing source")?.1;
        let (mut settings, suffix) = bindings(snapshot)?;
        let mut omitted = Vec::new();
        let mut questions = Vec::new();
        for entry in merged(root, &m.name)? {
            let position = settings.len();
            match entry {
                ModelEntry::Atoms { ty, .. } => settings.push(format!("atoms:{}", ty.text)),
                ModelEntry::Const { name, .. } => settings.push(format!("const:{}", name.text)),
                ModelEntry::Type { .. } | ModelEntry::Refines { .. } | ModelEntry::Spec { .. } => {
                    bail!("unsupported model binding")
                }
                ModelEntry::Set { key, value, .. } => {
                    let count = match &value.kind {
                        ExprKind::Seq(xs) => xs.len(),
                        _ => 1,
                    };
                    let name = key.text.as_str();
                    match name {
                        "init" | "next" | "deadlock" | "terminal" => {}
                        "expect" | "inductive" | "hidden" => {
                            omitted.push((key.text.clone(), position))
                        }
                        "assumptions" => {
                            ensure!(m.assumptions.len() == count, "assumption count");
                            base.extend(
                                (0..count).map(|index| Duty::Assumption { position, index }),
                            );
                        }
                        "invariants" => {
                            ensure!(m.invariants.len() == count, "invariant count");
                            base.extend(
                                (0..count).map(|index| Duty::Invariant { position, index }),
                            );
                        }
                        "properties" => {
                            ensure!(m.properties.len() == count, "property count");
                            for (index, q) in m.properties.iter().enumerate() {
                                let Temporal::Probability(op, _) = q.formula else {
                                    bail!("mixed families")
                                };
                                questions.push(Duty::Probability {
                                    position,
                                    index,
                                    operator: op.into(),
                                });
                            }
                        }
                        _ => bail!("unsupported probability setting {name}"),
                    }
                    settings.push(key.text.clone());
                }
            }
        }
        settings.extend(suffix);
        ensure!(
            !questions.is_empty() && questions.len() == m.properties.len(),
            "empty or missing properties"
        );
        for (key, present) in [
            ("assumptions", !m.assumptions.is_empty()),
            ("invariants", !m.invariants.is_empty()),
            ("terminal", m.terminal.is_some()),
            ("hidden", !m.hidden.is_empty()),
            ("inductive", !m.inductive.is_empty()),
        ] {
            ensure!(!present || settings.iter().any(|s| s == key), "unbound {key}");
        }
        Ok(Self { settings, omitted, bounded, base, questions })
    }
}

// A probability counterexample is one initial state, never a sample path.
// The Lean replay also checks that this particular legal start loses.
fn confirm_start(r: &Request<'_>, raw: &WireValue) -> Result<()> {
    let s: Constructor = raw.object()?;
    ensure!(s.k == 0, "invalid state constructor");
    let p = &r.snapshot.program;
    let args = crate::fields(p, &s.a, p.state_fields())?;
    let event = crate::event(0, Seen::Fields(args.into_iter().map(Seen::Is).collect()))?;
    let trace = spock_ir::Trace { events: vec![event], ..Default::default() };
    let options = trace::Options { max_states: r.limits.max_states };
    let mut visible;
    let model = if p.model.hidden.is_empty() && p.model.inductive.is_empty() {
        p
    } else {
        // The engine adds inductive predicates to its invariant list.
        // This replay covers the declared invariants and the exact initial
        // observation. Both omitted settings were matched before replay.
        // Keep the source snapshot and its public omission list intact.
        visible = p.clone();
        visible.model.hidden.clear();
        visible.model.inductive.clear();
        &visible
    };
    let report = trace::validate_support(model, &trace, &options);
    ensure!(
        matches!(report.outcome, trace::Outcome::Matches { behavior }
            if behavior.len() == 1 && behavior.first().is_some_and(|s| s.event == Some(0))),
        "unconfirmed start"
    );
    Ok(())
}

#[derive(Serialize)]
struct Published<'a> {
    #[serde(flatten)]
    reply: &'a Reply,
    build: &'a str,
    experimental: bool,
    unsigned: bool,
    scope: &'static str,
    notice: &'static str,
    base_safety: &'static str,
    required_checks: Vec<Decision>,
    all_decided: bool,
    all_settings_included: bool,
    pending: [(); 0],
    fully_checked: bool,
    verdict: &'static str,
}

struct Checked {
    bytes: Vec<u8>,
    status: u8,
}

fn decode(d: &Delivery) -> Result<Reply> {
    ensure!(matches!(d.status, 0 | 1), "probability checker refused");
    serde_json::from_slice::<WireValue>(&d.body)?.object()
}

fn bind(
    r: &Request<'_>,
    inventory: &Inventory,
    delivery: Delivery,
    digest: &str,
) -> Result<Checked> {
    let reply = decode(&delivery)?;
    ensure!(
        matches!(r.selection, Selection::Odds)
            && r.schema_version == VERSION
            && reply.schema_version == VERSION
            && reply.model == r.model
            && reply.request_id == r.request_id
            && r.id()? == r.request_id,
        "foreign probability reply"
    );
    let m = &r.snapshot.program.model;
    ensure!(
        reply.settings == inventory.settings && reply.omitted == inventory.omitted,
        "settings drift"
    );
    ensure!(
        reply.assumptions == m.assumptions.len()
            && reply.invariants == m.invariants.len()
            && reply.deadlock == m.deadlock
            && reply.bounded == inventory.bounded
            && reply.terminal == m.terminal.is_some(),
        "base duties drift"
    );
    ensure!(reply.answers.len() == inventory.questions.len(), "answer count");
    let mut decisions = inventory
        .base
        .iter()
        .map(|&duty| Decision { duty, result: ResultKind::Pass })
        .collect::<Vec<_>>();
    let mut failed = false;
    for (answer, expected) in reply.answers.iter().zip(&inventory.questions) {
        let duty = Duty::Probability {
            position: answer.position,
            index: answer.index,
            operator: answer.operator,
        };
        ensure!(&duty == expected, "wrong probability occurrence");
        let result = match (answer.result, &answer.start) {
            (Sign::Yes, None) => ResultKind::Pass,
            (Sign::No, Some(start)) => {
                confirm_start(r, start)?;
                failed = true;
                ResultKind::Failure
            }
            _ => bail!("wrong probability witness"),
        };
        decisions.push(Decision { duty, result });
    }
    let status = u8::from(failed);
    ensure!(delivery.status == i32::from(status), "exit disagrees with probability report");
    let all_decided = !reply.answers.is_empty()
        && decisions.iter().map(|d| &d.duty).eq(inventory.base.iter().chain(&inventory.questions));
    ensure!(all_decided, "incomplete probability report");
    let all_settings_included = reply.omitted.is_empty();
    // No pending refinements or open checks can cross the two readers.
    let fully_checked = all_decided && all_settings_included;
    let verdict = match (fully_checked, failed) {
        (true, true) => "fully checked, fails",
        (true, false) => "fully checked, passes",
        (false, true) => "partially checked, fails",
        (false, false) => "partially checked, listed questions pass",
    };
    let output = Published {
        reply: &reply,
        build: digest,
        experimental: true,
        unsigned: true,
        scope: "fixed model",
        notice: NOTICE,
        base_safety: "checked",
        required_checks: decisions,
        all_decided,
        all_settings_included,
        pending: [],
        fully_checked,
        verdict,
    };
    let mut buf = crate::Bounded(Vec::new());
    serde_json::to_writer(&mut buf, &output)?;
    ensure!(buf.0.len() <= crate::REPLY, "published reply too large");
    ensure!(
        r.snapshot.started.elapsed() < Duration::from_millis(r.limits.timeout_ms),
        "probability timeout"
    );
    Ok(Checked { bytes: buf.0, status })
}

fn transaction(
    s: &Snapshot,
    entry: &str,
    model: &str,
    program: &Path,
    digest: &str,
) -> Result<ExitCode> {
    let inventory = Inventory::read(s)?;
    let r = s.prepare(entry, model, Selection::Odds)?;
    let checker = Checker::pin(program, digest)?;
    let wire = s.frame(&r)?;
    let timeout =
        r.limits.timeout_ms.saturating_sub(u64::try_from(s.started.elapsed().as_millis())?);
    ensure!(timeout > 0, "probability timeout");
    let delivery = checker.run(wire, timeout)?;
    let checked = bind(&r, &inventory, delivery, digest)?;
    let mut out = io::stdout().lock();
    out.write_all(&checked.bytes)?;
    out.write_all(b"\n")?;
    out.flush()?;
    Ok(ExitCode::from(checked.status))
}

pub(crate) fn run(
    s: &Snapshot,
    entry: &str,
    model: &str,
    program: &Path,
    digest: &str,
) -> ExitCode {
    match transaction(s, entry, model, program, digest) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("probability refused: {e:#}");
            ExitCode::from(15)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires the pinned native executable and questions from the probability recipe"]
    fn checked_answers() -> Result<()> {
        let entry = std::env::var("QUESTIONS")?;
        let digest = std::env::var("NATIVE_SHA256")?;
        let checker = Checker::pin(Path::new(&std::env::var("NATIVE")?), &digest)?;
        let s = Snapshot::read(&entry, "junction")?;
        let r = s.prepare(&entry, "junction", Selection::Odds)?;
        let inventory = Inventory::read(&s)?;
        let real = checker.run(s.frame(&r)?, r.limits.timeout_ms)?;
        let reject = |why: &str, mutate: fn(&mut Reply)| -> Result<()> {
            let mut reply = decode(&real)?;
            mutate(&mut reply);
            let d = Delivery { status: real.status, body: serde_json::to_vec(&reply)? };
            let Err(e) = bind(&r, &inventory, d, &digest) else { panic!("accepted {why}") };
            assert_eq!(e.to_string(), why);
            println!("REFUSED {why}");
            Ok(())
        };
        reject("wrong probability occurrence", |d| d.answers.swap(0, 1))?;
        reject("answer count", |d| {
            d.answers.remove(1);
        })?;
        reject("answer count", |d| {
            d.answers.push(Answer {
                index: 4,
                position: d.answers[0].position,
                operator: Operator::PositivelyExists,
                result: Sign::Yes,
                start: None,
            });
        })?;
        reject("wrong probability occurrence", |d| d.answers[3].index = 0)?;
        reject("wrong probability occurrence", |d| d.answers[0].operator = Operator::AlmostSurely)?;
        reject("foreign probability reply", |d| d.model = "waiting".into())?;
        reject("foreign probability reply", |d| d.request_id = "0".repeat(64))?;
        reject("unconfirmed start", |d| {
            let other = Constructor {
                k: 0,
                a: vec![WireValue(serde_json::value::to_raw_value(&2).unwrap())],
            };
            d.answers[2].start = Some(WireValue(serde_json::value::to_raw_value(&other).unwrap()));
        })?;
        reject("wrong probability witness", |d| d.answers[2].start = None)?;
        reject("settings drift", |d| d.settings.swap(0, 1))?;
        reject("settings drift", |d| d.omitted.push(("expect".into(), 4)))?;
        reject("base duties drift", |d| d.deadlock = true)?;
        let wrong_exit = Delivery { status: 0, body: real.body.clone() };
        let Err(e) = bind(&r, &inventory, wrong_exit, &digest) else {
            panic!("accepted wrong status")
        };
        assert_eq!(e.to_string(), "exit disagrees with probability report");
        println!("REFUSED wrong exit");
        let checked = bind(&r, &inventory, real, &digest)?;
        assert_eq!(checked.status, 1);
        // Send these requests straight to Lean as well. An early refusal
        // by the Rust inventory alone would leave the second gate untested.
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Denied {
            schema_version: u8,
            request_id: String,
            model: String,
            outcome: crate::Outcome,
        }
        for name in ["empty_steps", "empty_refinements", "broken_last"] {
            let s = Snapshot::read(&entry, name)?;
            let r = s.prepare(&entry, name, Selection::Odds)?;
            let d = checker.run(s.frame(&r)?, r.limits.timeout_ms)?;
            assert_eq!(d.status, 15, "{name}");
            let denied: Denied = serde_json::from_slice(&d.body)?;
            assert_eq!(denied.schema_version, VERSION);
            assert_eq!(denied.model, name);
            assert_eq!(denied.request_id, r.request_id);
            let crate::Outcome::Refused(why) = denied.outcome else { panic!("accepted {name}") };
            println!("REFUSED {name}: {}", why.reason);
        }
        Ok(())
    }
}
