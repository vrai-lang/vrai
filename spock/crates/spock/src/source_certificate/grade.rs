//! Independent of witness selection. Compare the proved occurrence with the
//! ordinary finite run, including when the test asks only for a kind of bug.
use crate::source_certificate::{
    Disposition, FRONTEND, FiniteBudget, Model, Place, Reply, Run, Scope, Statement, Unmet,
    hunt_budget, last, record, spec_rank,
};
use crate::suite::assess::{Verdict, checked_verdict};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use spock_engine::{ErrorKind, Options, Outcome, Report};
use spock_types::{Disk, Expect, FileIdentity, FileIdentityError, Files};
use std::cell::RefCell;
use std::collections::HashMap;
use std::path::Path;
use std::process::{Command, Stdio};

/// Lowering and the graph reader must see the same imports, even if a
/// module changes during search. Preserve Disk's alias checks and misses
/// (a missing module can mean the last segment names an item instead).
#[derive(Default)]
pub(super) struct Imports {
    sources: RefCell<HashMap<String, String>>,
    identities: RefCell<HashMap<String, Option<FileIdentity>>>,
}

impl Files for Imports {
    fn read(&self, path: &str) -> Result<String, String> {
        if let Some(source) = self.sources.borrow().get(path) {
            return Ok(source.clone());
        }
        let source = Disk.read(path)?;
        self.sources.borrow_mut().insert(path.to_owned(), source.clone());
        Ok(source)
    }

    fn identity(&self, path: &str) -> Result<FileIdentity, FileIdentityError> {
        if let Some(id) = self.identities.borrow().get(path) {
            return id.clone().ok_or_else(|| FileIdentityError::Canonicalize {
                path: path.into(),
                source: std::io::ErrorKind::NotFound.into(),
            });
        }
        let id = Disk.identity(path);
        if id.is_ok()
            || matches!(&id, Err(FileIdentityError::Canonicalize { source, .. })
            if source.kind() == std::io::ErrorKind::NotFound)
        {
            self.identities.borrow_mut().insert(path.to_owned(), id.as_ref().ok().cloned());
        }
        id
    }
}

#[derive(Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Kind {
    Ok,
    EmptyInit,
    Deadlock,
    Invariant,
    StepProperty,
    Property,
    Assumption,
}

#[derive(Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Target {
    kind: Kind,
    name: Option<String>,
}

impl Target {
    fn agrees(&self, expected: &Expect) -> bool {
        let (kind, name) = match expected {
            Expect::Ok => (Kind::Ok, None),
            Expect::Deadlock => (Kind::Deadlock, None),
            Expect::Invariant(n) => (Kind::Invariant, n.as_ref()),
            Expect::StepProperty(n) => (Kind::StepProperty, n.as_ref()),
            Expect::Property(n) => (Kind::Property, n.as_ref()),
            Expect::Assumption(n) => (Kind::Assumption, n.as_ref()),
            Expect::EmptyInit => (Kind::EmptyInit, None),
        };
        self.kind == kind && self.name.as_ref() == name
    }

    fn first(&self, outcome: &Outcome) -> bool {
        let (kind, name) = match outcome {
            Outcome::Ok => (Kind::Ok, None),
            Outcome::Deadlock { .. } => (Kind::Deadlock, None),
            Outcome::InvariantViolated { name, .. } => (Kind::Invariant, Some(name)),
            Outcome::PropertyViolated { name, .. } => (Kind::StepProperty, Some(name)),
            Outcome::TemporalViolated { name, .. } => (Kind::Property, Some(name)),
            Outcome::AssumptionViolated { name } => (Kind::Assumption, Some(name)),
            Outcome::Error { .. } => return false,
        };
        self.kind == kind && self.name.as_ref() == name
    }
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Grade {
    position: usize,
    expected: Target,
    actual: Target,
    setting: Option<String>,
    occurrence: Option<Place>,
    matched: bool,
}

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Proof {
    statement: String,
    request: String,
    slot: Option<usize>,
    grade: Grade,
}

// Lean listings omit the type qualifier. The grade still has to match the
// full path in the lowered model, even when two methods have the same leaf.
fn listed_name(listed: &str, full: &str) -> bool {
    listed == full || listed == last(full)
}

/// As in GradeStatementV11.predicate, the range check precedes the written
/// invariants. Only the first occurrence of a new inductive predicate adds a slot.
fn invariant_name<'a>(
    model: &'a Model,
    reply: &Reply,
    slot: usize,
    setting: &str,
    k: Place,
) -> Option<&'a str> {
    let program = &model.program;
    let bounded = program.state_fields().iter().any(|field| {
        let mut has_range = false;
        program.ty_consts(field.ty, &mut |_| has_range = true);
        has_range
    });
    let index = slot.checked_sub(usize::from(bounded))?;
    let m = &program.model;
    if let Some(&id) = m.invariants.get(index) {
        return (setting == "invariants" && k.index == index).then(|| model.name(id));
    }

    let listed = reply.attested.inductive.as_ref()?;
    let mut seen: std::collections::HashSet<_> = m.invariants.iter().copied().collect();
    let (source_index, id) = m
        .inductive
        .iter()
        .copied()
        .enumerate()
        .filter(|(_, id)| seen.insert(*id))
        .nth(index - m.invariants.len())?;
    let name = model.name(id);
    (setting == "inductive"
        && k.position == listed.position
        && k.index == source_index
        && listed_name(listed.names.get(k.index)?, name))
    .then_some(name)
}

impl Proof {
    fn binds(&self, reply: &Reply, model: &Model) -> bool {
        let Some(receipt) = &reply.attested.receipt else { return false };
        let Ok(Some(statement)) = reply.statement() else { return false };
        if receipt.request != self.request
            || receipt.statement != statement.claim()
            || reply.attested.hidden.is_some()
            || reply.attested.trace.is_some()
            || reply.attested.continuation.is_some()
            || (statement == Statement::Assumptions) != model.program.model.assumptions_only
        {
            return false;
        }
        // Exactly the outcomes of GradeStatementV11.Raw. A temporal claim
        // cannot be used as a state or step counterexample.
        let g = &self.grade;
        let supported = match statement {
            Statement::Assumptions => matches!(g.actual.kind, Kind::Ok | Kind::Assumption),
            Statement::Source => {
                matches!(g.actual.kind, Kind::Ok | Kind::Deadlock | Kind::Invariant)
            }
            Statement::Step | Statement::Refine => matches!(
                g.actual.kind,
                Kind::Ok | Kind::Deadlock | Kind::Invariant | Kind::StepProperty
            ),
            Statement::Temporal | Statement::Past | Statement::Branch | Statement::Confined => {
                matches!(g.actual.kind, Kind::Ok | Kind::Property)
            }
            _ => false,
        };
        let result = &reply.result;
        if g.expected.kind == Kind::EmptyInit
            && (g.actual.kind != Kind::Ok
                || g.matched
                || !matches!(result, Disposition::VerifiedProjected { .. }))
        {
            return false;
        }
        let omitted = match result {
            Disposition::AssumptionsChecked { omitted, .. }
            | Disposition::AssumptionsRefuted { omitted, .. } => omitted,
            Disposition::VerifiedProjected { scope, .. } | Disposition::Refuted { scope, .. }
                if scope.pending.is_empty() =>
            {
                &scope.omitted
            }
            _ => return false,
        };
        if !supported
            || !matches!(omitted.as_slice(), [(key, i)] if key == "expect" && *i == g.position)
        {
            return false;
        }
        let name = g.actual.name.as_deref();
        match (result, &g.actual.kind, g.setting.as_deref(), g.occurrence, self.slot) {
            (
                Disposition::VerifiedProjected { .. } | Disposition::AssumptionsChecked { .. },
                Kind::Ok,
                None,
                None,
                None,
            ) => name.is_none(),
            (
                Disposition::AssumptionsRefuted { assumptions, failure: Unmet::False(i), .. },
                Kind::Assumption,
                Some("assumptions"),
                Some(k),
                Some(slot),
            ) => {
                slot == *i
                    && k.index == slot
                    && assumptions.get(slot).is_some_and(|a| {
                        a.position == k.position && Some(&a.name) == g.actual.name.as_ref()
                    })
            }
            (Disposition::Refuted { failure, .. }, Kind::Deadlock, None, None, None) => {
                name.is_none() && failure == "deadlock"
            }
            (
                Disposition::Refuted { failure, .. },
                Kind::Invariant,
                Some(setting),
                Some(k),
                Some(slot),
            ) => {
                *failure == serde_json::json!({"predicateFalse":{"slot":slot}})
                    && name
                        .is_some_and(|n| invariant_name(model, reply, slot, setting, k) == Some(n))
            }
            (
                Disposition::Refuted { failure, step_properties: Some(steps), .. },
                Kind::StepProperty,
                Some("step_properties"),
                Some(k),
                Some(slot),
            ) => {
                steps.position == k.position
                    && k.index == slot
                    && *failure == serde_json::json!({"stepPropertyFalse":{"slot":slot}})
                    && steps.names.get(slot).zip(name).is_some_and(|(s, n)| listed_name(s, n))
                    && model
                        .program
                        .model
                        .step_properties
                        .get(slot)
                        .is_some_and(|&id| Some(model.name(id)) == name)
            }
            (
                Disposition::Refuted { failure, .. },
                Kind::Property,
                Some("properties"),
                Some(k),
                None,
            ) => {
                *failure == serde_json::json!({"propertyFalse":k})
                    && model
                        .program
                        .model
                        .properties
                        .get(k.index)
                        .is_some_and(|p| Some(p.name.as_str()) == name)
            }
            _ => false,
        }
    }

    /// Check inherited positions independently of the grade reply.
    fn placed(&self, model: &Model, graph: &serde_json::Value) -> bool {
        let (position, key) = if self.grade.expected.kind == Kind::EmptyInit {
            (self.grade.position, "expect")
        } else if self.grade.setting.as_deref() == Some("invariants") {
            let Some(k) = self.grade.occurrence else { return false };
            (k.position, "invariants")
        } else {
            return true;
        };
        graph["files"]
            .as_array()
            .and_then(|files| spec_rank::slots(files, &model.program.model.name))
            .is_some_and(|entries| {
                entries.get(position).is_some_and(|e| e["Set"]["key"]["text"] == key)
            })
    }

    fn agrees(&self, expect: &Expect, report: &Report) -> bool {
        self.grade.expected.agrees(expect)
            && self.grade.actual.first(&report.outcome)
            && match checked_verdict(expect, report) {
                Verdict::Matched => self.grade.matched,
                Verdict::Mismatch => !self.grade.matched,
                Verdict::Error | Verdict::Incomplete => false,
            }
    }
}

/// A limit during comparison preserves the completed raw response, including
/// an admission refusal. Never set this during search or raw validation.
pub(super) type Fallback = std::sync::OnceLock<(serde_json::Value, u8)>;

/// Check the original program with ordinary finite Spock, without a cache or
/// the state proof's reductions. Neither proof route gets to supply this report.
fn ordinary(model: &Model, budget: FiniteBudget) -> Report {
    let options = Options {
        max_distinct: Some(hunt_budget(budget.limit)),
        max_memory_bytes: Some(budget.memory),
        ..Options::default()
    };
    spock_check::check_in(&model.program, &options, None).report
}

fn zero_candidates(report: &Report) -> bool {
    matches!(report.outcome, Outcome::Error { kind: ErrorKind::EmptyInit, .. })
        && report.generated == 0
        && report.distinct == 0
        && report.depth == 0
        && report.distinct_by_depth.is_empty()
        && report.unchecked.is_empty()
        && matches!(checked_verdict(&Expect::EmptyInit, report), Verdict::Matched)
}

/// Private audit output. Only the comparison may be published. This is
/// deliberately not a state receipt, and cannot be read as one.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Initializer {
    model: String,
    statement: String,
    scope: Scope,
    proof: Proof,
}

impl Initializer {
    fn read(audited: &[u8], output: &[u8]) -> Option<Self> {
        if audited != output {
            return None;
        }
        let job: Self = serde_json::from_slice(audited).ok()?;
        // Missing fields must not silently become an explicit null.
        let wire: serde_json::Value = serde_json::from_slice(audited).ok()?;
        (wire == serde_json::to_value(&job).ok()?).then_some(job)
    }

    fn binds(&self, model: &Model, graph: &serde_json::Value, request: &str) -> bool {
        let m = &model.program.model;
        let g = &self.proof.grade;
        let Some(slots) =
            graph["files"].as_array().and_then(|files| spec_rank::slots(files, &m.name))
        else {
            return false;
        };
        !m.assumptions_only
            && model.expect == Expect::EmptyInit
            && self.model == m.name
            && self.statement == "EmptyInitStatementV11.Claim"
            && self.proof.statement == "GradeStatementV11.Claim"
            && self.proof.request == request
            && self.proof.slot.is_none()
            && g.expected.agrees(&model.expect)
            && g.actual == g.expected
            && g.matched
            && g.occurrence.is_none()
            && g.setting.is_none()
            && self.scope.pending.is_empty()
            && matches!(self.scope.omitted.as_slice(), [(key, i)] if key == "expect" && *i == g.position)
            && slots.get(g.position).is_some_and(|e| e["Set"]["key"]["text"] == "expect")
            && slots.iter().enumerate().all(|(i, entry)| {
                i == g.position
                    || spec_rank::state_entry(entry)
                    || matches!(
                        entry["Set"]["key"]["text"].as_str(),
                        Some("constraints" | "step_constraints")
                    )
            })
            && spec_rank::constraints(&slots, m).is_some_and(|ks| self.scope.constraints == ks)
    }
}

/// Only an opted-in, typed empty admission refusal reaches this job. No raw
/// proof was produced, so it must never use the settled-receipt directory.
pub(super) fn initializer(
    run: &Run,
    request: &serde_json::Value,
    model: &Model,
    budget: FiniteBudget,
) -> Option<Proof> {
    if run.overdue() || !zero_candidates(&ordinary(model, budget)) || run.overdue() {
        return None;
    }
    let bytes = serde_json::to_vec(request).ok()?;
    let mut checker = Command::new("python3");
    checker
        .args(["-I", "-B", &format!("{FRONTEND}/cli/check.py"), "--empty-init-grade"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped());
    let output = run.output(&mut checker, &bytes).ok()?;
    if !output.status.success() || run.overdue() {
        return None;
    }
    let dir = checker.get_envs().find_map(|(k, v)| (k == "TMPDIR").then_some(v).flatten())?;
    let audited = std::fs::read(Path::new(dir).join("initializer/grade.json")).ok()?;
    let job = Initializer::read(&audited, &output.stdout)?;
    let digest = format!("{:x}", Sha256::digest(&bytes));
    job.binds(model, &request["graph"], &digest).then_some(job.proof)
}

fn kernel(run: &Run, reply: &Reply) -> Option<Proof> {
    let mut checker = Command::new("python3");
    checker
        .args(["-I", "-B", &format!("{FRONTEND}/cli/check.py"), "--grade"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped());
    let output = run.output(&mut checker, reply.sent.as_bytes()).ok()?;
    if !output.status.success() {
        return None;
    }
    serde_json::from_slice(&output.stdout).ok()
}

pub(super) fn finish(
    run: &Run,
    raw: &Fallback,
    reply: &mut Reply,
    model: &Model,
    graph: &serde_json::Value,
    budget: FiniteBudget,
) {
    if reply.attested.receipt.is_none() || reply.engine_unanswered || run.overdue() {
        return;
    }
    if raw.set(record(Some(&model.program.model.name), reply)).is_err() {
        return;
    }
    reply.grade = kernel(run, reply);
    compare(reply, model, graph, budget);
}

/// Use the full program. The state replay search deliberately removes some
/// duties and therefore cannot establish the first outcome of an ordinary run.
fn compare(reply: &mut Reply, model: &Model, graph: &serde_json::Value, budget: FiniteBudget) {
    reply.grade = reply.grade.take().filter(|proof| {
        if proof.statement != "GradeStatementV11.Claim"
            || proof.request != reply.sent
            || reply.engine_unanswered
            || !proof.binds(reply, model)
            || !proof.placed(model, graph)
            || matches!(model.expect, Expect::Assumption(_))
                && !model.program.model.assumptions_only
        {
            return false;
        }
        proof.agrees(&model.expect, &ordinary(model, budget))
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_certificate::{
        Attested, Branching, Engine, Judging, LIMIT, Limits, Property, Receipt, Scope, Semantics,
        Steps, Temporal, ask, graph, load,
    };
    use serde_json::json;
    use spock_types::{Disk, Entry, SourceRoot};

    // This crate disables Cargo test discovery. Exercise the private typed
    // boundary in the same binary test target as the other grade controls.
    mod empty_init_grade {
        include!("../../tests/empty_init_grade.rs");
    }

    const TWO: &str = "
struct State { n: Int }
impl State {
    action init() -> State { any { State { n: 0 }, State { n: 2 } } }
    action next(self) -> State { State { n: 1 } }
    fn small(self) -> Bool { self.n < 2 }
    fn even(self) -> Bool { self.n % 2 == 0 }
}
model both {
    init = State::init;
    next = State::next;
    invariants = [State::small, State::even];
    expect = invariant(State::even);
}";

    struct Case {
        model: Model,
        graph: serde_json::Value,
    }

    fn loaded(source: &str, name: &str) -> Case {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/grade.spock");
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let input = Entry { path, source, root: &root, files: &Disk };
        Case { model: load(input, name).unwrap(), graph: graph(input, name).unwrap() }
    }

    fn scope(position: usize) -> Scope {
        Scope { omitted: vec![("expect".into(), position)], constraints: vec![], pending: vec![] }
    }

    fn reply(
        result: Disposition,
        statement: Statement,
        grade: Grade,
        slot: Option<usize>,
    ) -> Reply {
        Reply {
            sent: "sent".into(),
            engine_unanswered: false,
            attested: Attested {
                receipt: Some(Receipt {
                    trace: None,
                    statement: statement.claim().into(),
                    request: "sent".into(),
                    excluded_successor: None,
                    conditional_recurrence: None,
                    fair_reach: None,
                    invariants: None,
                    continuation: None,
                }),
                ..Attested::default()
            },
            result,
            grade: Some(Proof {
                statement: "GradeStatementV11.Claim".into(),
                request: "sent".into(),
                slot,
                grade,
            }),
        }
    }

    fn refuted(failure: serde_json::Value, position: usize) -> Disposition {
        Disposition::Refuted {
            engine: Engine::Finite,
            semantics: Semantics::Current,
            scope: scope(position),
            failure,
            states: 2,
            step_properties: None,
            handlers: None,
            generics: None,
            refinements: None,
            temporal: None,
            past: None,
            branching: None,
            chances: None,
            confined: None,
            fair: None,
            behavior: None,
        }
    }

    fn credited(mut reply: Reply, case: &Case) -> bool {
        compare(&mut reply, &case.model, &case.graph, FiniteBudget::new(LIMIT, u64::MAX));
        reply.grade.is_some()
    }

    fn invariant(slot: usize, setting: &str, occurrence: Place) -> Reply {
        let grade = Grade {
            position: 3,
            expected: Target { kind: Kind::Invariant, name: Some("State::even".into()) },
            actual: Target { kind: Kind::Invariant, name: Some("State::small".into()) },
            matched: false,
            setting: Some(setting.into()),
            occurrence: Some(occurrence),
        };
        reply(
            refuted(json!({"predicateFalse":{"slot":slot}}), 3),
            Statement::Source,
            grade,
            Some(slot),
        )
    }

    fn assert_raw_only(case: &Case, reply: Reply, failure: serde_json::Value) {
        let mut raw = reply.reported();
        raw["failure"] = failure;
        let mut checked = Reply::read(&serde_json::to_vec(&raw).unwrap(), reply.sent).unwrap();
        checked.attests().unwrap();
        checked.grade = reply.grade;
        compare(&mut checked, &case.model, &case.graph, FiniteBudget::new(LIMIT, u64::MAX));
        let (output, code) = record(Some(&case.model.program.model.name), &checked);
        assert_eq!(code, 1);
        assert_eq!(output["result"], raw);
        assert!(output.get("test_grade").is_none(), "unexpected grade for {}", raw["failure"]);
    }

    #[test]
    fn invariant_grade_requires_a_single_failure() {
        let model = loaded(TWO, "both");
        let case = || invariant(0, "invariants", Place { position: 2, index: 0 });
        assert!(credited(case(), &model));
        assert_raw_only(
            &model,
            case(),
            json!({"predicateFalse":{"slot":0}, "predicateFault":{"slot":1}}),
        );
    }

    #[test]
    fn invariant_grade_rejects_extra_fields_beside_the_slot() {
        let model = loaded(TWO, "both");
        let case = invariant(0, "invariants", Place { position: 2, index: 0 });
        assert_raw_only(&model, case, json!({"predicateFalse":{"slot":0, "index":1}}));
    }

    #[test]
    fn later_invariant_cannot_borrow_the_first_failures_name() {
        let model = loaded(TWO, "both");
        let case = |slot| invariant(slot, "invariants", Place { position: 2, index: slot });
        assert!(credited(case(0), &model));
        assert!(!credited(case(1), &model));
    }

    #[test]
    fn invariant_cannot_claim_an_inductive_setting() {
        let model = loaded(TWO, "both");
        assert!(!credited(invariant(0, "inductive", Place { position: 2, index: 0 }), &model));
    }

    #[test]
    fn invariant_cannot_claim_an_unrelated_occurrence() {
        let model = loaded(TWO, "both");
        assert!(!credited(invariant(0, "invariants", Place { position: 99, index: 99 }), &model));
        assert!(!credited(invariant(0, "invariants", Place { position: 99, index: 0 }), &model));
    }

    #[test]
    fn range_check_precedes_invariants_and_only_new_inductive_predicates_get_slots() {
        let source = TWO
            .replace("n: Int", "n: 0..3")
            .replace("[State::small, State::even]", "[State::even]")
            .replace("expect =", "inductive = [State::even, State::small]; expect =");
        let model = loaded(&source, "both");
        let case = |slot, position, index| {
            let mut r = invariant(slot, "inductive", Place { position, index });
            let Disposition::Refuted { scope, .. } = &mut r.result else { unreachable!() };
            scope.omitted[0].1 = 4;
            r.grade.as_mut().unwrap().grade.position = 4;
            r.attested.inductive =
                Some(Steps { position: 3, names: vec!["even".into(), "small".into()] });
            r
        };
        assert!(credited(case(2, 3, 1), &model));
        assert!(!credited(case(0, 3, 1), &model));
        assert!(!credited(case(1, 3, 1), &model));
        assert!(!credited(case(2, 99, 1), &model));
        assert!(!credited(case(2, 3, 0), &model));
        let mut renamed = case(2, 3, 1);
        renamed.attested.inductive.as_mut().unwrap().names[1] = "Other::small".into();
        assert!(!credited(renamed, &model));
        let mut missing = case(2, 3, 1);
        missing.attested.inductive = None;
        assert!(!credited(missing, &model));
    }

    const DUTIES: &str = "
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    fn s0(self, after: State) -> Bool { after.n == self.n }
    fn s1(self, after: State) -> Bool { after.n < self.n }
    fn p0() -> Temporal { !eventually(fn(s: State) { s.n == 1 }) }
    fn p1() -> Temporal { !eventually(fn(s: State) { s.n == 0 }) }
}
model base { init = State::init; next = State::next; }
model safe { ..base; expect = ok; }
model steps { ..base; step_properties = [State::s0, State::s1]; expect = step_property; }
model props { ..base; properties = [State::p0, State::p1]; expect = property; }
model empty { ..base; expect = empty_init; }
fn yes() -> Bool { true }
model stateful { ..base; assumptions = [yes]; expect = assumption; }
model stateless { assumptions = [yes]; }
";

    #[test]
    fn step_grade_requires_one_failure_agreeing_with_the_listing_and_model_slot() {
        let model = loaded(DUTIES, "steps");
        let case = |slot, names: [&str; 2]| {
            let mut result = refuted(json!({"stepPropertyFalse":{"slot":slot}}), 3);
            let Disposition::Refuted { step_properties, .. } = &mut result else { unreachable!() };
            *step_properties = Some(Steps { position: 2, names: names.map(String::from).into() });
            reply(
                result,
                Statement::Step,
                Grade {
                    position: 3,
                    setting: Some("step_properties".into()),
                    expected: Target { kind: Kind::StepProperty, name: None },
                    actual: Target { kind: Kind::StepProperty, name: Some("State::s0".into()) },
                    occurrence: Some(Place { position: 2, index: slot }),
                    matched: true,
                },
                Some(slot),
            )
        };
        let listed = ["State::s0", "State::s1"];
        let swapped = ["State::s1", "State::s0"];
        assert!(credited(case(0, listed), &model));
        assert!(credited(case(0, ["s0", "s1"]), &model));
        assert!(!credited(case(0, ["Other::s0", "s1"]), &model));
        assert!(!credited(case(1, listed), &model));
        assert!(!credited(case(1, swapped), &model));
        assert!(!credited(case(0, swapped), &model));
        assert_raw_only(
            &model,
            case(0, listed),
            json!({"stepPropertyFalse":{"slot":0}, "stepPropertyFault":{"slot":1}}),
        );
        assert_raw_only(&model, case(0, listed), json!({"stepPropertyFalse":{"slot":0,"index":1}}));
    }

    #[test]
    fn property_grade_requires_one_failure_at_the_proved_occurrence() {
        let model = loaded(DUTIES, "props");
        let case = |index| {
            let k = Place { position: 2, index };
            let mut result = refuted(json!({"propertyFalse": k}), 3);
            let Disposition::Refuted { temporal, .. } = &mut result else { unreachable!() };
            *temporal = Some(Temporal {
                request: "sent".into(),
                lasso: None,
                properties: (0..2)
                    .map(|i| Property {
                        position: 2,
                        index: i,
                        standing: Judging::Selected,
                        open: i != index,
                    })
                    .collect(),
            });
            reply(
                result,
                Statement::Temporal,
                Grade {
                    position: 3,
                    setting: Some("properties".into()),
                    expected: Target { kind: Kind::Property, name: None },
                    actual: Target { kind: Kind::Property, name: Some("State::p0".into()) },
                    occurrence: Some(k),
                    matched: true,
                },
                None,
            )
        };
        assert!(credited(case(0), &model));
        assert!(!credited(case(1), &model));
        assert_raw_only(&model, case(0), json!({"propertyFalse":{"position":3,"index":0}}));
        assert_raw_only(&model, case(0), json!({"propertyFalse":{"position":2,"index":1}}));
        assert_raw_only(
            &model,
            case(0),
            json!({"propertyFalse":{"position":2,"index":0}, "predicateFault":{"slot":0}}),
        );
    }

    #[test]
    fn probability_receipt_cannot_authorize_a_grade() {
        let model = loaded(
            include_str!("../../../../examples/retry_delivery.spock"),
            "scheduler_can_refuse",
        );
        let k = Place { position: 3, index: 0 };
        let mut result = refuted(json!({"propertyFalse":k}), 4);
        let Disposition::Refuted { chances, .. } = &mut result else { unreachable!() };
        *chances = Some(Branching { request: "sent".into(), properties: vec![], failing: None });
        let target =
            || Target { kind: Kind::Property, name: Some("State::delivery_guaranteed".into()) };
        let r = reply(
            result,
            Statement::Prob,
            Grade {
                position: 4,
                setting: Some("properties".into()),
                expected: target(),
                actual: target(),
                occurrence: Some(k),
                matched: true,
            },
            None,
        );
        assert!(!credited(r, &model));
    }

    fn success() -> Reply {
        let ok = || Target { kind: Kind::Ok, name: None };
        reply(
            Disposition::VerifiedProjected {
                engine: Engine::Finite,
                semantics: Semantics::Current,
                scope: scope(2),
                step_properties: None,
                handlers: None,
                generics: None,
                refinements: None,
                temporal: None,
                past: None,
                branching: None,
                chances: None,
                confined: None,
                fair: None,
                behavior: None,
            },
            Statement::Source,
            Grade {
                position: 2,
                expected: ok(),
                actual: ok(),
                matched: true,
                setting: None,
                occurrence: None,
            },
            None,
        )
    }

    #[test]
    fn implicit_ok_on_a_full_receipt_is_not_a_test() {
        let mut r = success();
        r.result = Disposition::VerifiedFull {
            engine: Engine::Finite,
            semantics: Semantics::Current,
            step_properties: None,
            handlers: None,
            generics: None,
            refinements: None,
            temporal: None,
            past: None,
            branching: None,
            chances: None,
            fair: None,
            behavior: None,
        };
        assert!(!credited(r, &loaded(DUTIES, "base")));
    }

    #[test]
    fn only_a_single_explicit_expect_omission_can_be_graded() {
        let model = loaded(DUTIES, "safe");
        assert!(credited(success(), &model));
        for omitted in [vec![], vec![("expect".into(), 2); 2], vec![("expect".into(), 99)]] {
            let mut r = success();
            let Disposition::VerifiedProjected { scope, .. } = &mut r.result else {
                unreachable!()
            };
            scope.omitted = omitted;
            assert!(!credited(r, &model));
        }
    }

    #[test]
    fn stateless_success_without_expect_does_not_authorize_a_grade() {
        let mut r = success();
        r.attested.receipt.as_mut().unwrap().statement = Statement::Assumptions.claim().into();
        r.result = Disposition::AssumptionsChecked {
            semantics: Semantics::Current,
            assumptions: vec![crate::source_certificate::Assumption {
                position: 0,
                index: 0,
                name: "yes".into(),
            }],
            omitted: vec![],
        };
        assert!(!credited(r, &loaded(DUTIES, "stateless")));
    }

    #[test]
    fn grade_requires_a_raw_receipt() {
        let mut r = success();
        r.attested.receipt = None;
        assert!(!credited(r, &loaded(DUTIES, "safe")));
    }

    #[test]
    fn grade_requires_the_same_request_as_the_raw_receipt() {
        let mut r = success();
        r.attested.receipt.as_mut().unwrap().request = "other".into();
        assert!(!credited(r, &loaded(DUTIES, "safe")));
    }

    #[test]
    fn hidden_and_continuation_wrappers_are_outside_the_grade_statement() {
        let model = loaded(DUTIES, "safe");
        let mut hidden = success();
        hidden.attested.hidden = Some(Steps { position: 3, names: vec!["State::next".into()] });
        let mut continued = success();
        continued.attested.continuation = Some(vec![]);
        assert_eq!([credited(hidden, &model), credited(continued, &model)], [false; 2]);
    }

    #[test]
    fn empty_init_cannot_borrow_an_ok_expectation_and_stateful_assumptions_stay_open() {
        assert!(!credited(success(), &loaded(DUTIES, "empty")));
        let mut r = success();
        let g = &mut r.grade.as_mut().unwrap().grade;
        g.expected.kind = Kind::Assumption;
        g.matched = false;
        g.position = 3;
        let Disposition::VerifiedProjected { scope, .. } = &mut r.result else { unreachable!() };
        scope.omitted[0].1 = 3;
        assert!(!credited(r, &loaded(DUTIES, "stateful")));
    }

    #[test]
    fn unchecked_or_different_first_failure_withholds_even_a_bare_match() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/both.spock");
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let model = load(Entry { path, source: TWO, root: &root, files: &Disk }, "both").unwrap();
        let mut report = spock_engine::check(&model.program, &Options::default());
        assert!(
            matches!(&report.outcome, Outcome::InvariantViolated { name, .. } if name == "State::small")
        );
        let bare = Expect::Invariant(None);
        let mut proof = Proof {
            request: String::new(),
            statement: "GradeStatementV11.Claim".into(),
            slot: Some(0),
            grade: Grade {
                expected: Target { kind: Kind::Invariant, name: None },
                actual: Target { kind: Kind::Invariant, name: Some("State::small".into()) },
                position: 3,
                setting: Some("invariants".into()),
                occurrence: Some(Place { position: 2, index: 0 }),
                matched: true,
            },
        };
        assert!(proof.agrees(&bare, &report));
        report.unchecked.push("properties".into());
        assert!(!proof.agrees(&bare, &report));
        report.unchecked.clear();
        proof.grade.actual.name = Some("State::even".into());
        assert!(!proof.agrees(&bare, &report));
    }

    // Run separately with the checkout-local Lean toolchain, after building the CLI.
    #[test]
    #[ignore = "requires the experimental Lean checker, exercised by just grades"]
    fn earlier_small_withholds_a_kernel_proof_of_even() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/both.spock");
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let input = Entry { path, source: TWO, root: &root, files: &Disk };
        let model = load(input, "both").unwrap();
        let run = Run::begin(Limits::PROVE, |_| 15).unwrap();
        // A second, reachable branch. The engine stops on the other initial
        // state, 2. The kernel must check the whole 0 -> 1 path on this graph.
        let request = json!({"graph": graph(input, "both").unwrap(), "model":"both",
            "limit": LIMIT, "consent": true, "hint": null,
            "engine": {"trace":[{"state":{"n":0}}, {"state":{"n":1}}]}});
        let mut reply = ask(&run, &request, true).unwrap();
        reply.attests().unwrap();
        reply.grade = kernel(&run, &reply);
        run.finish().unwrap();
        let proof = reply.grade.as_ref().unwrap();
        assert_eq!(proof.request, reply.sent);
        assert!(proof.binds(&reply, &model) && proof.grade.matched);
        assert_eq!(proof.grade.actual.name.as_deref(), Some("State::even"));
        assert_eq!(proof.slot, Some(1));
        compare(&mut reply, &model, &request["graph"], FiniteBudget::new(LIMIT, u64::MAX));
        assert!(reply.grade.is_none());
        assert!(matches!(reply.result, Disposition::Refuted { states: 2, .. }));
    }
}
