//! Independent of witness selection. Compare the proved occurrence with the
//! ordinary finite run, including when the test asks only for a kind of bug.
use crate::source_certificate::{
    Disposition, FRONTEND, FiniteBudget, Model, Place, Reply, Run, Unmet, hunt_budget, record,
};
use crate::suite::assess::{Verdict, checked_verdict};
use serde::{Deserialize, Serialize};
use spock_engine::{Options, Outcome, Report};
use spock_types::Expect;
use std::process::{Command, Stdio};

#[derive(Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Kind {
    Ok,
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
            Expect::EmptyInit => return false,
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

impl Proof {
    fn binds(&self, result: &Disposition) -> bool {
        let g = &self.grade;
        let scope = match result {
            Disposition::AssumptionsChecked { omitted, .. }
            | Disposition::AssumptionsRefuted { omitted, .. } => Some(omitted),
            _ => result.claimed().and_then(|c| c.scope).map(|s| &s.omitted),
        };
        if scope.is_some_and(|xs| xs.iter().any(|(k, i)| k != "expect" || *i != g.position))
            || result.claimed().and_then(|c| c.scope).is_some_and(|s| !s.pending.is_empty())
        {
            return false;
        }
        match (result, &g.actual.kind, g.setting.as_deref(), g.occurrence, self.slot) {
            (
                Disposition::VerifiedFull { .. }
                | Disposition::VerifiedFullConstrained { .. }
                | Disposition::VerifiedProjected { .. }
                | Disposition::AssumptionsChecked { .. },
                Kind::Ok,
                None,
                None,
                None,
            ) => true,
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
                failure == "deadlock"
            }
            (
                Disposition::Refuted { failure, .. },
                Kind::Invariant,
                Some("invariants" | "inductive"),
                Some(_),
                Some(slot),
            ) => failure["predicateFalse"]["slot"] == slot,
            (
                Disposition::Refuted { failure, step_properties: Some(steps), .. },
                Kind::StepProperty,
                Some("step_properties"),
                Some(k),
                Some(slot),
            ) => {
                steps.position == k.position
                    && k.index == slot
                    && failure["stepPropertyFalse"]["slot"] == slot
            }
            (
                Disposition::Refuted { failure, .. },
                Kind::Property,
                Some("properties"),
                Some(k),
                None,
            ) => failure["propertyFalse"] == serde_json::json!(k),
            _ => false,
        }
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

/// Per-run fallback. A limit during the optional comparison cannot revoke a
/// completed, checked receipt. Never set it during search or raw validation.
pub(super) type Fallback = std::sync::OnceLock<(serde_json::Value, u8)>;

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
    budget: FiniteBudget,
) {
    if reply.attested.receipt.is_none() || reply.engine_unanswered || run.overdue() {
        return;
    }
    if raw.set(record(Some(&model.program.model.name), reply)).is_err() {
        return;
    }
    reply.grade = kernel(run, reply);
    compare(reply, model, budget);
}

/// Use the full program. The state replay search deliberately removes some
/// duties and therefore cannot establish the first outcome of an ordinary run.
pub(super) fn compare(reply: &mut Reply, model: &Model, budget: FiniteBudget) {
    reply.grade = reply.grade.take().filter(|proof| {
        if proof.statement != "GradeStatementV11.Claim"
            || proof.request != reply.sent
            || reply.engine_unanswered
            || !proof.binds(&reply.result)
            || matches!(model.expect, Expect::Assumption(_))
                && !model.program.model.assumptions_only
        {
            return false;
        }
        let options = Options {
            max_distinct: Some(hunt_budget(budget.limit)),
            max_memory_bytes: Some(budget.memory),
            ..Options::default()
        };
        let report = spock_check::check_in(&model.program, &options, None).report;
        proof.agrees(&model.expect, &report)
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_certificate::{LIMIT, Limits, ask, graph, load};
    use serde_json::json;
    use spock_types::{Disk, Entry, SourceRoot};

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
        assert!(proof.binds(&reply.result) && proof.grade.matched);
        assert_eq!(proof.grade.actual.name.as_deref(), Some("State::even"));
        assert_eq!(proof.slot, Some(1));
        compare(&mut reply, &model, FiniteBudget::new(LIMIT, u64::MAX));
        assert!(reply.grade.is_none());
        assert!(matches!(reply.result, Disposition::Refuted { states: 2, .. }));
    }
}
