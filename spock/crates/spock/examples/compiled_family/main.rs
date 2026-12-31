//! Experimental v3 counterpart. No process launch, model search or exit
//! decision. The sole caller must authenticate the checker and snapshot.
#![deny(warnings)]

#[path = "../trace_values/collections.rs"]
mod collections;
pub mod plan;
pub mod replay;
#[path = "../compiled_route/route.rs"]
pub mod route;

use plan::{Description, Family, Label, Occurrence, Plan};
use serde::{Deserialize, Serialize};

const MAX_BYTES: usize = 16 << 20;
pub const VERSION: u8 = 3;

// JSON projection of CheckFamilyBytes.FamilyReply. Follow NativeMain's
// snake_case keys, full scope, physical duty slots and V constructors.
// Behavior preserves instances and projects asks and debts to positions.
// The native v3 JSON writer is a separate connection.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Reply {
    schema_version: u8,
    request_id: String,
    model: String,
    statement: Family,
    scope: Scope,
    labels: Vec<Label>,
    duties: Vec<Duty>,
    place: Occurrence,
    description: Description,
    finding: Finding,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Scope {
    Full,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
enum Duty {
    Named(Named),
    At(Predicate, usize),
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Named {
    Step,
    Range,
    Deadlock,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Predicate {
    Invariant,
    Terminal,
}

impl From<&route::Duty> for Duty {
    fn from(d: &route::Duty) -> Self {
        use route::Duty::*;
        match d {
            Step => Self::Named(Named::Step),
            Range => Self::Named(Named::Range),
            Deadlock => Self::Named(Named::Deadlock),
            Invariant(i) => Self::At(Predicate::Invariant, *i),
            Terminal(i) => Self::At(Predicate::Terminal, *i),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct State {
    k: u64,
    a: Vec<Value>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
enum Value {
    Bool(bool),
    Int(i64),
    List(Vec<Value>),
    Con(State),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Finding {
    Holds,
    Loop { slot: usize, path: Vec<State>, back: usize },
    Start { slot: usize, state: State },
    Path { slot: usize, states: Vec<State> },
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum Outcome {
    Held(Reply),
    Failed { reply: Reply, replay: replay::Label },
}

// No Deserialize: the writer cannot supply its own replay classification.
#[derive(Debug, Serialize)]
pub struct Published(Outcome);

impl Published {
    pub fn finding(&self) -> &Finding {
        match &self.0 {
            Outcome::Held(r) | Outcome::Failed { reply: r, .. } => &r.finding,
        }
    }
    pub fn replay(&self) -> Option<replay::Label> {
        match &self.0 {
            Outcome::Held(_) => None,
            Outcome::Failed { replay, .. } => Some(*replay),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Limit,
    Malformed,
    Version,
    Identity,
    Statement,
    Labels,
    Duties,
    Place,
    Description,
    WrongSlot,
    Witness,
    Replay(replay::Error),
}

/// Consume exactly the JSON payload (the caller removes the line frame).
/// Both malformed replies and failed replays are hard errors.
pub fn check(
    plan: &Plan<'_>,
    request_id: &str,
    bytes: &[u8],
    max_states: usize,
) -> Result<Published, Error> {
    if bytes.len() > MAX_BYTES || max_states == 0 {
        return Err(Error::Limit);
    }
    if bytes.first() != Some(&b'{') || bytes.last() != Some(&b'}') {
        return Err(Error::Malformed);
    }
    // Decode directly from bytes first, so duplicate fields cannot collapse.
    // Reject positional structs, omitted keys and unit-tag objects.
    let r: Reply = serde_json::from_slice(bytes).map_err(|_| Error::Malformed)?;
    if serde_json::to_value(&r).map_err(|_| Error::Malformed)?
        != serde_json::from_slice::<serde_json::Value>(bytes).map_err(|_| Error::Malformed)?
    {
        return Err(Error::Malformed);
    }
    if r.schema_version != VERSION {
        return Err(Error::Version);
    }
    if request_id.len() != 64
        || !request_id.bytes().all(|c| c.is_ascii_digit() || matches!(c, b'a'..=b'f'))
        || r.request_id != request_id
        || r.model != plan.program.model.name
    {
        return Err(Error::Identity);
    }
    if r.statement != plan.family() {
        return Err(Error::Statement);
    }
    if r.labels != plan.labels() {
        return Err(Error::Labels);
    }
    if r.duties != plan.duties().iter().map(Duty::from).collect::<Vec<_>>() {
        return Err(Error::Duties);
    }
    if r.place != plan.place() {
        return Err(Error::Place);
    }
    if &r.description != plan.description() {
        return Err(Error::Description);
    }
    let (slot, path, back) = match (&r.finding, r.statement) {
        (Finding::Holds, _) => return Ok(Published(Outcome::Held(r))),
        (
            Finding::Loop { slot, path, back },
            Family::Temporal | Family::Behavior | Family::Past,
        ) => (*slot, path.as_slice(), Some(*back)),
        (Finding::Start { slot, state }, Family::Branch) => {
            (*slot, std::slice::from_ref(state), None)
        }
        (Finding::Path { slot, states }, Family::Branch) => (*slot, states.as_slice(), None),
        _ => return Err(Error::Witness),
    };
    if slot != r.place.index {
        return Err(Error::WrongSlot);
    }
    let replay = replay::validate(plan, path, back, max_states).map_err(Error::Replay)?;
    Ok(Published(Outcome::Failed { reply: r, replay }))
}

fn main() {
    eprintln!(
        "compiled_family is an experimental reply reader. Run the check recipe for controls."
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use replay::Label as Replay;
    use sha2::{Digest, Sha256};
    use spock_engine::{Backend, Ending, Options, Outcome as Stock};
    use spock_ir::{Program, Value as Ir};
    use spock_syntax::ast::File;
    use spock_types::{Constants, Disk, Entry, SourceRoot};
    use std::process::Command;

    const LINEAR: &str = "ci/language_coverage/linear.spock";
    const ID: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    const LIMIT: usize = 100000;

    // Keep the matrix names for comparison with Lean. Cargo tests read only
    // spock/ inputs, including the copies checked by the fixtures recipe.
    fn fixture_path(file: &str) -> String {
        if let Some(name) = file.strip_prefix("ci/") {
            format!("tests/fixtures/compiled/{name}")
        } else {
            format!("../../{}", file.strip_prefix("spock/").unwrap())
        }
    }

    fn load(file: &str, model: &str) -> (File, Program) {
        let path = fixture_path(file);
        let source = std::fs::read_to_string(&path).unwrap();
        let ast = spock_syntax::parse(&source).unwrap();
        let root = SourceRoot::infer_on_disk(&path).unwrap();
        let entry = Entry { path: &path, source: &source, root: &root, files: &Disk };
        let p =
            spock_types::load_parsed(&ast, entry, Some(model), Constants::Bound).unwrap().program;
        (ast, p)
    }

    fn fixture(plan: &Plan<'_>, finding: Finding) -> Reply {
        Reply {
            schema_version: 3,
            request_id: ID.into(),
            model: plan.program.model.name.clone(),
            statement: plan.family(),
            scope: Scope::Full,
            labels: plan.labels().to_vec(),
            duties: plan.duties().iter().map(Duty::from).collect(),
            place: plan.place(),
            description: plan.description().clone(),
            finding,
        }
    }
    fn read(p: &Plan<'_>, r: &Reply) -> Result<Published, Error> {
        check(p, ID, &serde_json::to_vec(r).unwrap(), LIMIT)
    }

    fn value(v: &Ir) -> Value {
        match v {
            Ir::Bool(b) => Value::Bool(*b),
            Ir::Int(i) => Value::Int(*i),
            Ir::Ctor(_, k, args) => {
                Value::Con(State { k: (*k).into(), a: args.iter().map(value).collect() })
            }
            _ => panic!("unexpected fixture value {v:?}"),
        }
    }
    fn state(s: &spock_engine::State) -> State {
        State { k: 0, a: s.fields.iter().map(value).collect() }
    }

    // The ordinary trace supplies the concrete states. A finite prefix
    // has no closing action, so name its last state for infinite stuttering.
    // This exercises the reader, never constructs a Lean certificate.
    fn finding(p: &Program, out: &Stock, family: Family) -> Finding {
        let path: Vec<_> = out.trace().iter().map(state).collect();
        let ending = match out {
            Stock::Ok => return Finding::Holds,
            Stock::TemporalViolated { name, ending, .. } => {
                assert_eq!(name, &p.model.properties[0].name);
                ending
            }
            Stock::PropertyViolated { name, .. } => {
                assert_eq!(name, &p.model.properties[0].name);
                &Ending::Prefix
            }
            _ => panic!("unexpected ordinary outcome {out:?}"),
        };
        let back = match ending {
            // The ordinary engine lowers within/leads_to to a branching
            // diagnostic. Retain its finite prefix for the Past reader.
            Ending::Branch if family == Family::Past => path.len() - 1,
            Ending::Branch => {
                return if path.len() == 1 {
                    Finding::Start { slot: 0, state: path[0].clone() }
                } else {
                    Finding::Path { slot: 0, states: path }
                };
            }
            Ending::Back { to, step } => {
                assert_eq!(state(step), path[*to]);
                *to
            }
            Ending::Stutters | Ending::Prefix => path.len() - 1,
            Ending::Probability => panic!("mixed"),
        };
        Finding::Loop { slot: 0, path, back }
    }

    fn ordinary(p: &Program) -> spock_engine::Report {
        spock_engine::check_on(p, &Options { workers: 1, ..Options::exact() }, Backend::Vm)
    }

    fn stock(file: &str, model: &str, code: &str, kind: &str, plan: &Plan<'_>) -> Finding {
        let p = plan.program;
        let expected = ordinary(p);
        let report: serde_json::Value =
            serde_json::from_str(&spock_report::json::report(file, p, &expected, None)).unwrap();
        assert_eq!(report["outcome"]["kind"], kind, "{model} {report}");
        // The recipe builds the CLI first. Compare its complete trace,
        // including action arguments, closing step and return index.
        if let Some(cli) = std::env::var_os("FAMILY_SPOCK") {
            let cmd = Command::new(cli)
                .args([
                    "check",
                    &fixture_path(file),
                    "--model",
                    model,
                    "--json",
                    "--no-cache",
                    "--workers",
                    "1",
                    "--local",
                    "--no-config",
                ])
                .output()
                .unwrap();
            assert_eq!(cmd.status.code(), Some(code.parse().unwrap()), "{model} {cmd:?}");
            let actual: serde_json::Value = serde_json::from_slice(&cmd.stdout).unwrap();
            for key in ["model", "outcome", "trace", "back_to", "back_step"] {
                assert_eq!(actual[key], report[key], "{model} {key}");
            }
        }
        let f = finding(p, &expected.outcome, plan.family());
        if let (Family::Branch, Finding::Loop { path, back, .. }) = (plan.family(), &f) {
            // Spock may explain inevitability by an avoiding loop. Verify
            // even that diagnostic's closing edge. BranchAnswer carries
            // the failing start, with the closed graph checked in Lean.
            assert_eq!(
                replay::validate(plan, path, Some(*back), LIMIT),
                Ok(Replay::ClosedGraphByProvedChecker)
            );
            println!("BRANCH DIAGNOSTIC {model} {path:?} back {back}");
            return Finding::Start { slot: 0, state: path[0].clone() };
        }
        f
    }

    fn pair_group(family: Family, expected: usize) {
        let mut count = 0;
        for row in MATRIX.lines() {
            let cols: Vec<_> = row.split('\t').collect();
            let [id, tag, good, yes, c0, k0, bad, no, c1, k1] = cols[..] else { panic!("{row}") };
            if tag != format!("{family:?}") {
                continue;
            }
            for (file, model, code, kind) in [(good, yes, c0, k0), (bad, no, c1, k1)] {
                let (ast, p) = load(file, model);
                let plan =
                    plan::derive(&ast, model, &p).unwrap_or_else(|e| panic!("{id} {model} {e:?}"));
                assert_eq!(plan.family(), family, "{id} {model}");
                assert_eq!(plan.place().index, 0);
                let f = stock(file, model, code, kind, &plan);
                let r = fixture(&plan, f.clone());
                let out = read(&plan, &r).unwrap_or_else(|e| panic!("{id} {model} {f:?} {e:?}"));
                assert_eq!(out.finding(), &f);
                let label = if code == "0" {
                    None
                } else if family == Family::Branch {
                    Some(Replay::ClosedGraphByProvedChecker)
                } else {
                    Some(Replay::StepsReplayedFairnessAndPropertyByProvedChecker)
                };
                assert_eq!(out.replay(), label, "{id} {model}");
                println!("SIDE {id} {family:?} {model} {code}/{kind} {f:?} {label:?}");
                count += 1;
            }
        }
        assert_eq!(count, expected);
    }
    #[test]
    fn time() {
        pair_group(Family::Temporal, 32)
    }
    #[test]
    fn behavior() {
        pair_group(Family::Behavior, 22)
    }
    #[test]
    fn branching() {
        pair_group(Family::Branch, 28)
    }
    #[test]
    fn history() {
        pair_group(Family::Past, 26)
    }

    fn run(xs: &[i64], back: usize) -> Finding {
        Finding::Loop {
            slot: 0,
            path: xs.iter().map(|n| State { k: 0, a: vec![Value::Int(*n)] }).collect(),
            back,
        }
    }

    // Export only test inputs and independently derived Rust observations.
    // Lean receives the source and model, never these expected fields.
    fn record_plan(dir: &std::path::Path, id: &str, file: &str, model: &str, plan: &Plan<'_>) {
        let labels: Vec<_> =
            plan.labels().iter().map(|l| (&l.key, l.position, &l.methods)).collect();
        let row = serde_json::to_string(&(
            file,
            model,
            format!("{:?}", plan.family()),
            labels,
            plan.place().position,
            plan.place().index,
        ))
        .unwrap();
        std::fs::write(dir.join(format!("{id}.row")), format!("{file}\t{model}\t{row}\n")).unwrap();
    }

    // lift_action uses the body span of a closure. A named action is
    // declared outside the clause. Inspect the selected IR, including
    // inherited settings, independently of the route code under test.
    fn binder_free_closure(p: &Program) -> bool {
        p.model.fairness.iter().any(|f| {
            let body = &p.actions[f.action.index()].span;
            f.binders.is_empty()
                && f.args.is_empty()
                && f.changes.is_none()
                && body.file == f.span.file
                && body.lo >= f.span.lo
                && body.hi <= f.span.hi
        })
    }

    fn valued_constant(ast: &File) -> bool {
        ast.items
            .iter()
            .any(|i| matches!(i, spock_syntax::ast::Item::Const(c) if c.value.is_some()))
    }

    // Use the corpus language profile for inventory only. Abstract
    // constants let us inspect even an unbound model without running it.
    #[cfg(all(
        feature = "experimental-source-certificate",
        feature = "experimental-generic-functions",
        feature = "experimental-struct-lets"
    ))]
    #[test]
    fn review_shape_inventory() {
        let corpus = include_str!("../../tests/fixtures/compiled/family_inventory.tsv");
        let matrix = MATRIX.lines().flat_map(|row| {
            let c: Vec<_> = row.split('\t').collect();
            [(c[2], c[3]), (c[6], c[7])]
        });
        let entries = corpus.lines().skip(1).map(|row| {
            let mut c = row.split('\t');
            (c.next().unwrap(), c.next().unwrap())
        });
        for (group, rows) in [("matrix", matrix.collect::<Vec<_>>()), ("corpus", entries.collect())]
        {
            let mut counts = [0usize; 2];
            for &(file, model) in &rows {
                let path = fixture_path(file);
                let source = std::fs::read_to_string(&path).unwrap();
                let ast = spock_syntax::parse(&source).unwrap();
                let root = SourceRoot::infer_on_disk(&path).unwrap();
                let imports = spock_types::used_files(&ast, &path, &root, &Disk).unwrap();
                let imported = imports.iter().any(|(_, a)| valued_constant(a));
                let entry = Entry { path: &path, source: &source, root: &root, files: &Disk };
                let p = spock_types::load_parsed(&ast, entry, Some(model), Constants::Abstract)
                    .unwrap_or_else(|e| panic!("{file} {model}: {e:?}"))
                    .program;
                let closure = binder_free_closure(&p);
                let valued = valued_constant(&ast);
                counts[0] += usize::from(closure);
                counts[1] += usize::from(valued);
                if closure || valued || imported {
                    println!(
                        "SHAPE {group} {file} {model} B2={closure} B3={valued} imported={imported} properties={} plan={}",
                        p.model.properties.len(),
                        plan::derive(&ast, model, &p).is_ok()
                    );
                }
            }
            println!("INVENTORY {group} rows={} B2={} B3={}", rows.len(), counts[0], counts[1]);
        }
    }

    fn inline(source: &str) -> (File, Program) {
        let path = "clock.spock";
        let ast = spock_syntax::parse(source).unwrap();
        let root = SourceRoot::infer(path);
        let entry = Entry { path, source, root: &root, files: &Disk };
        let p = spock_types::load_parsed(&ast, entry, Some("m"), Constants::Bound).unwrap().program;
        if let Some(dir) = std::env::var_os("FAMILY_PLANS") {
            let dir = std::path::Path::new(&dir);
            let id = format!("repro_{:x}", Sha256::digest(source));
            let file = format!("{id}.spock");
            std::fs::write(dir.join(&file), source).unwrap();
            record_plan(dir, &id, &file, "m", &plan::derive(&ast, "m", &p).unwrap());
        }
        (ast, p)
    }

    const CLOCK: &str = r#"
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action toggle(self) -> State { State { n: 1 - self.n } }
    action stop(self) -> State { require self.n == 1; self }
    action fault(self) -> State { State { n: 1 / self.n } }
    action pause(self) -> State { any { self.toggle(), self } }
    fn zero(self) -> Bool { self.n == 0 }
    fn one(self) -> Bool { self.n == 1 }
    fn starts_one() -> Temporal { fn(s: State) { s.n == 1 } }
    fn arrives() -> Temporal { eventually(State::one) }
    fn stays() -> Temporal { always_branch(State::zero) }
}
"#;

    #[test]
    fn fair_prefix_is_not_complete_replay() {
        let (ast, p) = load(LINEAR, "starts_bad");
        let plan = plan::derive(&ast, "starts_bad", &p).unwrap();
        for witness in [run(&[1], 0), run(&[1, 0], 0)] {
            assert_eq!(
                read(&plan, &fixture(&plan, witness)).unwrap().replay(),
                Some(Replay::StepsReplayedFairnessAndPropertyByProvedChecker)
            );
        }

        // Isolate fairness from the deadlock and standing-still guards.
        let (ast, p) = inline(&format!(
            "{CLOCK}model m {{ init = State::init; next = State::toggle; deadlock = false; fairness = [weakly_fair(State::toggle)]; properties = [State::starts_one]; }}"
        ));
        let plan = plan::derive(&ast, "m", &p).unwrap();
        assert_eq!(
            read(&plan, &fixture(&plan, run(&[0, 1], 0))).unwrap().replay(),
            Some(Replay::StepsReplayedFairnessAndPropertyByProvedChecker)
        );
    }

    #[test]
    fn complete_requires_clean_steps() {
        for (next, deadlock, path, expected) in [
            ("toggle", false, vec![0, 1], Replay::ReplayedCompletely),
            ("stop", true, vec![0], Replay::StepsReplayedFairnessAndPropertyByProvedChecker),
            ("fault", false, vec![0], Replay::StepsReplayedFairnessAndPropertyByProvedChecker),
            ("stop", false, vec![0], Replay::StepsReplayedFairnessAndPropertyByProvedChecker),
            ("toggle", true, vec![0, 1], Replay::StepsReplayedFairnessAndPropertyByProvedChecker),
        ] {
            let (ast, p) = inline(&format!(
                "{CLOCK}model m {{ init = State::init; next = State::{next}; deadlock = {deadlock}; properties = [State::starts_one]; }}"
            ));
            let plan = plan::derive(&ast, "m", &p).unwrap();
            assert_eq!(
                read(&plan, &fixture(&plan, run(&path, 0))).unwrap().replay(),
                Some(expected),
                "{next} deadlock={deadlock}"
            );
        }
    }

    #[test]
    fn closure_fairness_needs_behavior() {
        let (ast, p) = inline(&format!(
            "{CLOCK}model m {{ init = State::init; next = State::toggle; fairness = [weakly_fair(fn(s: State) {{ s.toggle() }})]; properties = [State::arrives]; }}"
        ));
        let plan = plan::derive(&ast, "m", &p).unwrap();
        assert!(binder_free_closure(&p));
        assert_eq!(plan.family(), Family::Behavior);
        let Description::Behavior { lists } = plan.description() else { panic!() };
        assert_eq!(
            lists.model,
            [plan::Instance {
                at_: Occurrence { position: 2, index: 0 },
                strong: false,
                names: vec![],
                values: vec![]
            }]
        );
    }

    #[test]
    fn direct_valued_constant_has_a_label() {
        let (ast, p) = inline(
            r#"
            const K: Int = 2;
            struct State { n: Int }
            impl State {
                action init() -> State { State { n: 0 } }
                action toggle(self) -> State { State { n: K - self.n } }
                fn done(self) -> Bool { self.n == K }
                fn arrives() -> Temporal { eventually(State::done) }
            }
            model m {
                init = State::init;
                next = State::toggle;
                properties = [State::arrives];
            }
        "#,
        );
        let plan = plan::derive(&ast, "m", &p).unwrap();
        let keys: Vec<_> = plan.labels().iter().map(|l| (l.key.as_str(), l.position)).collect();
        assert_eq!(keys, [("init", 0), ("next", 1), ("properties", 2), ("const:K", 3)]);
        assert_eq!(plan.place(), Occurrence { position: 2, index: 0 });
    }

    #[test]
    fn valued_constants_follow_inherited_settings() {
        let (ast, p) = inline(&format!("const K: Int = 2; const A: Int = 3; {CLOCK}
            model base {{ init = State::init; next = State::toggle; properties = [State::starts_one]; }}
            model m {{ ..base; properties = [State::arrives]; }}"));
        let plan = plan::derive(&ast, "m", &p).unwrap();
        assert!(valued_constant(&ast));
        let keys: Vec<_> = plan.labels().iter().map(|l| (l.key.as_str(), l.position)).collect();
        assert_eq!(
            keys,
            [("init", 0), ("next", 1), ("properties", 2), ("const:K", 3), ("const:A", 4)]
        );
        assert_eq!(plan.place(), Occurrence { position: 2, index: 0 });
    }

    #[test]
    fn closing_stutter_at_earlier_position() {
        let (ast, p) = load("ci/language_coverage/history_pairs.spock", "initial_or_safe_bad");
        let plan = plan::derive(&ast, "initial_or_safe_bad", &p).unwrap();
        let f = run(&[0, 3, 3], 1);
        assert_eq!(
            read(&plan, &fixture(&plan, f)).unwrap().replay(),
            Some(Replay::StepsReplayedFairnessAndPropertyByProvedChecker)
        );
    }

    #[test]
    fn branch_repetition_requires_real_next() {
        for next in ["toggle", "pause"] {
            let (ast, p) = inline(&format!(
                "{CLOCK}model m {{ init = State::init; next = State::{next}; properties = [State::stays]; }}"
            ));
            let plan = plan::derive(&ast, "m", &p).unwrap();
            let path = |xs: &[i64]| Finding::Path {
                slot: 0,
                states: xs.iter().map(|n| State { k: 0, a: vec![Value::Int(*n)] }).collect(),
            };
            for (bad, why) in [
                (path(&[1]), replay::Error::LateStart),
                (path(&[0, 2]), replay::Error::MissingStep(1)),
            ] {
                assert_eq!(read(&plan, &fixture(&plan, bad)).unwrap_err(), Error::Replay(why));
            }
            let result = read(&plan, &fixture(&plan, path(&[0, 0, 1])));
            if next == "toggle" {
                assert_eq!(result.unwrap_err(), Error::Replay(replay::Error::MissingStep(1)));
            } else {
                assert_eq!(result.unwrap().replay(), Some(Replay::ClosedGraphByProvedChecker));
            }
        }
    }

    #[test]
    fn checkpoint() {
        assert_eq!(MATRIX.lines().count(), 54);
        assert_eq!(
            format!("{:x}", Sha256::digest(MATRIX)),
            "61d93ddd7f63245b3f8317d9ec88419d03bc28f28a9363b871045134f7d4a55e"
        );
        for (number, row) in MATRIX.lines().enumerate() {
            let c: Vec<_> = row.split('\t').collect();
            for i in [2, 6] {
                let (ast, p) = load(c[i], c[i + 1]);
                let plan =
                    plan::derive(&ast, c[i + 1], &p).unwrap_or_else(|e| panic!("{row} {e:?}"));
                assert_eq!(format!("{:?}", plan.family()), c[1], "{row}");
                if let Some(dir) = std::env::var_os("FAMILY_PLANS") {
                    record_plan(
                        std::path::Path::new(&dir),
                        &format!("pair{number:02}_{i}"),
                        c[i],
                        c[i + 1],
                        &plan,
                    );
                }
            }
        }
        let (ast, p) = load(LINEAR, "arrives_bad");
        let plan = plan::derive(&ast, "arrives_bad", &p).unwrap();
        let f = finding(&p, &ordinary(&p).outcome, plan.family());
        assert_eq!(f, run(&[0, 2], 0));
        assert_eq!(
            read(&plan, &fixture(&plan, f)).unwrap().replay(),
            Some(Replay::StepsReplayedFairnessAndPropertyByProvedChecker)
        );
        for (bad, why) in [
            (run(&[0, 3], 0), replay::Error::MissingStep(1)),
            (run(&[0, 2], 2), replay::Error::WrongReturnIndex),
            (run(&[2, 0], 0), replay::Error::LateStart),
        ] {
            assert_eq!(read(&plan, &fixture(&plan, bad)).unwrap_err(), Error::Replay(why));
            println!("FORGED {why:?}");
        }
        // Returning to an equal observation is a legal stutter. For a
        // genuine open loop, bypass takes 0 to 3 but 3 can only go to 2.
        let (hist, program) =
            load("ci/language_coverage/history_pairs.spock", "initial_or_safe_bad");
        let past = plan::derive(&hist, "initial_or_safe_bad", &program).unwrap();
        assert_eq!(
            read(&past, &fixture(&past, run(&[0, 3], 0))).unwrap_err(),
            Error::Replay(replay::Error::OpenLoop)
        );
        println!("FORGED OpenLoop");
        let mut r = fixture(&plan, run(&[0, 2], 0));
        if let Finding::Loop { slot, .. } = &mut r.finding {
            *slot = 1
        }
        assert_eq!(read(&plan, &r).unwrap_err(), Error::WrongSlot);
        println!("CHECKPOINT 108 plans, Temporal.Eventually 0 2 back 0, wrong slot refused");
    }

    #[test]
    fn strict() {
        let (ast, p) = load(LINEAR, "arrives_bad");
        let plan = plan::derive(&ast, "arrives_bad", &p).unwrap();
        let r = fixture(&plan, run(&[0, 2], 0));
        assert_eq!(
            r.labels.iter().map(|x| x.key.as_str()).collect::<Vec<_>>(),
            ["init", "next", "fairness", "properties"]
        );
        assert_eq!(r.labels[2].methods, ["weakly_fair(State::jump)"]);
        assert_eq!(r.labels[3].methods, ["State::arrives"]);
        assert_eq!(r.place.position, 3);
        assert_eq!(r.duties, [Duty::Named(Named::Step), Duty::Named(Named::Deadlock)]);
        let raw = serde_json::to_string(&r).unwrap();
        for x in [
            raw.clone() + " ",
            raw.clone() + "{}",
            raw.replacen("loop", "unknown", 1),
            raw.replacen("{", "{\"unexpected\":true,", 1),
            raw.replacen("{", "{\"schema_version\":3,", 1),
            raw.replacen("\"slot\":0", "\"slot\":0,\"slot\":0", 1),
            raw.replacen("\"k\":0", "\"k\":0,\"k\":0", 1),
            raw.replacen("\"full\"", "{\"full\":null}", 1),
            raw.replacen("\"description\"", "\"unrecognized\"", 1),
        ] {
            assert_ne!(x, raw);
            assert_eq!(check(&plan, ID, x.as_bytes(), LIMIT).unwrap_err(), Error::Malformed, "{x}");
        }
        let reject = |edit: fn(&mut Reply), why| {
            let mut bad = r.clone();
            edit(&mut bad);
            assert_eq!(read(&plan, &bad).unwrap_err(), why);
        };
        reject(|x| x.schema_version = 2, Error::Version);
        reject(|x| x.model.push('x'), Error::Identity);
        reject(|x| x.request_id.clear(), Error::Identity);
        reject(|x| x.statement = Family::Past, Error::Statement);
        reject(|x| x.labels.swap(1, 2), Error::Labels);
        reject(|x| x.labels[2].methods.clear(), Error::Labels);
        reject(|x| x.labels[2].position += 1, Error::Labels);
        reject(|x| x.place.index += 1, Error::Place);
        reject(|x| x.duties.reverse(), Error::Duties);
        reject(|x| x.finding = Finding::Path { slot: 0, states: vec![] }, Error::Witness);
        assert_eq!(
            check(&plan, ID, raw.as_bytes(), 1).unwrap_err(),
            Error::Replay(replay::Error::Limit)
        );
    }

    #[test]
    fn changed_return_and_stutter() {
        let (ast, p) = load("ci/language_coverage/history_pairs.spock", "seen_before_bad");
        let plan = plan::derive(&ast, "seen_before_bad", &p).unwrap();
        let stand = fixture(&plan, run(&[0, 3, 2], 2));
        assert_eq!(read(&plan, &stand).unwrap().finding(), &stand.finding);
        for back in [0, 1] {
            let r = fixture(&plan, run(&[0, 3, 2], back));
            assert_eq!(read(&plan, &r).unwrap_err(), Error::Replay(replay::Error::OpenLoop));
        }
    }

    #[test]
    fn descriptions() {
        let (ast, p) = load("ci/language_coverage/history_pairs.spock", "on_time_ok");
        let plan = plan::derive(&ast, "on_time_ok", &p).unwrap();
        let mut r = fixture(&plan, Finding::Holds);
        let Description::Past { kind, .. } = &mut r.description else { panic!() };
        assert_eq!(*kind, plan::Kind::Within(1));
        *kind = plan::Kind::Within(2);
        assert_eq!(read(&plan, &r).unwrap_err(), Error::Description);
        let (ast, p) = load(LINEAR, "both_ok");
        let plan = plan::derive(&ast, "both_ok", &p).unwrap();
        let mut r = fixture(&plan, Finding::Holds);
        let Description::Temporal { parts } = &mut r.description else { panic!() };
        assert_eq!(parts.as_slice(), [plan::Part::Live, plan::Part::Live]);
        parts.pop();
        assert_eq!(read(&plan, &r).unwrap_err(), Error::Description);
    }

    #[test]
    fn instances_and_views() {
        let (ast, p) = load("ci/language_pairs/first/bound.spock", "bound_ok");
        let plan = plan::derive(&ast, "bound_ok", &p).unwrap();
        let mut r = fixture(&plan, Finding::Holds);
        let Description::Behavior { lists } = &mut r.description else { panic!() };
        let xs = &mut lists.model;
        assert_eq!(xs.len(), 2);
        assert_eq!(xs[0].at_, Occurrence { position: 2, index: 0 });
        assert_eq!(xs[0].names, ["i"]);
        assert_eq!(xs[0].values, [1]);
        assert_eq!(xs[1].values, [2]);
        xs.reverse();
        assert_eq!(read(&plan, &r).unwrap_err(), Error::Description);
        let (ast, p) = load("ci/language_pairs/last/schedule.spock", "changes_bad");
        let plan = plan::derive(&ast, "changes_bad", &p).unwrap();
        let mut r = fixture(&plan, Finding::Holds);
        let Description::Behavior { lists } = &mut r.description else { panic!() };
        assert_eq!(lists.views, [Occurrence { position: 3, index: 1 }]);
        assert!(lists.model[1].strong);
        lists.views.clear();
        assert_eq!(read(&plan, &r).unwrap_err(), Error::Description);
    }

    #[test]
    fn finite_property_and_replay_boundaries() {
        let (ast, p) = load("ci/language_pairs/last/two_state.spock", "unit_steps_ok");
        let plan = plan::derive(&ast, "unit_steps_ok", &p).unwrap();
        assert_eq!(
            read(&plan, &fixture(&plan, run(&[0, 1], 0))).unwrap_err(),
            Error::Replay(replay::Error::Property)
        );
        let (ast, p) = load("ci/language_pairs/last/two_state.spock", "unit_steps_bad");
        let plan = plan::derive(&ast, "unit_steps_bad", &p).unwrap();
        assert_eq!(
            read(&plan, &fixture(&plan, run(&[0, 2, 3], 0))).unwrap_err(),
            Error::Replay(replay::Error::MissingStep(2))
        );
        // Legal observations cannot distinguish an unfair stutter or a
        // satisfying lasso from a refutation. Never claim complete replay.
        for (m, path) in [("arrives_bad", run(&[0], 0)), ("arrives_ok", run(&[0, 1], 0))] {
            let (ast, p) = load(LINEAR, m);
            let plan = plan::derive(&ast, m, &p).unwrap();
            let out = read(&plan, &fixture(&plan, path)).unwrap();
            assert_eq!(out.replay(), Some(Replay::StepsReplayedFairnessAndPropertyByProvedChecker));
            let json = serde_json::to_value(&out).unwrap();
            assert_eq!(
                json["failed"]["replay"],
                "steps_replayed_fairness_and_property_by_proved_checker"
            );
        }
    }

    #[test]
    fn family_rejects_imports_and_local_specs_before_routing() {
        for (file, model) in [
            ("ci/language_coverage/imported.spock", "below_ok"),
            ("ci/language_coverage/spec_decl.spock", "safe_spec_ok"),
        ] {
            let (ast, p) = load(file, model);
            assert_eq!(plan::derive(&ast, model, &p).err(), Some(route::Refusal::SpecSettings));
        }
    }

    #[test]
    fn reserved_and_mixed() {
        for (file, model) in [
            ("ci/language_coverage/pilot.spock", "step"),
            ("ci/language_coverage/visits.spock", "bounded_ok"),
            ("ci/language_coverage/pilot.spock", "option"),
        ] {
            let (ast, p) = load(file, model);
            assert!(plan::derive(&ast, model, &p).is_err());
        }
    }

    // Test-only snapshot of compiled/families/expected.tsv at
    // c95630fef19a0a92e14ac5a30b0d09d39548f096 (absent on the Rust base).
    const MATRIX: &str = r#"Temporal.Eventually	Temporal	ci/language_coverage/linear.spock	arrives_ok	0	ok	ci/language_coverage/linear.spock	arrives_bad	1	property
Temporal.All	Behavior	ci/language_coverage/linear.spock	exchanges_ok	0	ok	ci/language_coverage/linear.spock	exchanges_bad	1	property
BranchOp.Possibly	Branch	ci/language_pairs/last/paths.spock	can_visit_ok	0	ok	ci/language_pairs/last/paths.spock	can_visit_bad	1	property
PastFormula.Once	Past	ci/language_coverage/history_pairs.spock	seen_before_ok	0	ok	ci/language_coverage/history_pairs.spock	seen_before_bad	1	property
fair.property	Behavior	ci/language_coverage/pilot.spock	fair	0	ok	ci/language_coverage/pilot.spock	unfair	1	property
branch.recover	Branch	spock/examples/recovery_routes.spock	every_site_recoverable	0	ok	ci/language_coverage/stranded.spock	every_site_recoverable	1	property
fair.moves	Behavior	ci/language_coverage/pilot.spock	moving	0	ok	ci/language_coverage/pilot.spock	missing	1	property
fair.visits	Behavior	ci/language_coverage/visits.spock	visits_ok	0	ok	ci/language_coverage/visits.spock	visits_bad	1	property
fairness.weak	Behavior	ci/language_coverage/weak_visits.spock	visits_ok	0	ok	ci/language_coverage/weak_visits.spock	visits_bad	1	property
Temporal.LeadsTo	Temporal	ci/language_coverage/linear.spock	responds_ok	0	ok	ci/language_coverage/linear.spock	responds_bad	1	property
Temporal.Always	Temporal	ci/language_coverage/linear.spock	returns_ok	0	ok	ci/language_coverage/linear.spock	returns_bad	1	property
Temporal.Implies	Temporal	ci/language_coverage/linear.spock	conditional_ok	0	ok	ci/language_coverage/linear.spock	conditional_bad	1	property
Temporal.And	Temporal	ci/language_coverage/linear.spock	both_ok	0	ok	ci/language_coverage/linear.spock	both_bad	1	property
Temporal.Not	Temporal	ci/language_coverage/linear.spock	avoids_ok	0	ok	ci/language_coverage/linear.spock	avoids_bad	1	property
Temporal.Or	Temporal	ci/language_coverage/linear.spock	either_ok	0	ok	ci/language_coverage/linear.spock	either_bad	1	property
Temporal.Any	Behavior	ci/language_coverage/linear.spock	odd_ok	0	ok	ci/language_coverage/linear.spock	odd_bad	1	property
Temporal.State	Temporal	ci/language_coverage/linear.spock	starts_ok	0	ok	ci/language_coverage/linear.spock	starts_bad	1	property
PastFormula.Historically	Past	ci/language_coverage/history_pairs.spock	clean_prefix_ok	0	ok	ci/language_coverage/history_pairs.spock	clean_prefix_bad	1	property
PastFormula.Since	Past	ci/language_coverage/history_pairs.spock	unbroken_ok	0	ok	ci/language_coverage/history_pairs.spock	unbroken_bad	1	property
PastFormula.PrevDistinct	Past	ci/language_coverage/history_pairs.spock	last_change_ok	0	ok	ci/language_coverage/history_pairs.spock	last_change_bad	1	property
PastFormula.Previously	Past	ci/language_coverage/history_pairs.spock	preceded_ok	0	ok	ci/language_coverage/history_pairs.spock	preceded_bad	1	property
PastFormula.WeakPreviously	Past	ci/language_coverage/history_pairs.spock	initial_or_safe_ok	0	ok	ci/language_coverage/history_pairs.spock	initial_or_safe_bad	1	property
PastFormula.Implies	Past	ci/language_coverage/history_pairs.spock	after_start_ok	0	ok	ci/language_coverage/history_pairs.spock	after_start_bad	1	property
PastFormula.Not	Past	ci/language_coverage/history_pairs.spock	excluded_ok	0	ok	ci/language_coverage/history_pairs.spock	excluded_bad	1	property
PastFormula.And	Past	ci/language_coverage/history_pairs.spock	both_seen_ok	0	ok	ci/language_coverage/history_pairs.spock	both_seen_bad	1	property
PastFormula.Or	Past	ci/language_coverage/history_pairs.spock	alternative_ok	0	ok	ci/language_coverage/history_pairs.spock	alternative_bad	1	property
PastFormula.State	Past	ci/language_coverage/history_pairs.spock	direct_ok	0	ok	ci/language_coverage/history_pairs.spock	direct_bad	1	property
within.deadline	Past	ci/language_coverage/history_pairs.spock	on_time_ok	0	ok	ci/language_coverage/history_pairs.spock	on_time_bad	1	property
bounded.leads_to	Past	ci/language_coverage/history_pairs.spock	respond_again_ok	0	ok	ci/language_coverage/history_pairs.spock	respond_again_bad	1	property
helper.qualified	Temporal	ci/language_coverage/via_helper.spock	via_helper_ok	0	ok	ci/language_coverage/via_helper.spock	via_helper_bad	1	property
predicate.closure	Temporal	ci/language_coverage/via_closure.spock	via_closure_ok	0	ok	ci/language_coverage/via_closure.spock	via_closure_bad	1	property
predicate.explicit-return	Temporal	ci/language_coverage/via_result.spock	via_result_ok	0	ok	ci/language_coverage/via_result.spock	via_result_bad	1	property
property.free	Temporal	ci/language_coverage/free_goal.spock	free_goal_ok	0	ok	ci/language_coverage/free_goal.spock	free_goal_bad	1	property
property.inline	Temporal	ci/language_coverage/inline_goal.spock	inline_goal_ok	0	ok	ci/language_coverage/inline_goal.spock	inline_goal_bad	1	property
fairness.weak-formula	Behavior	ci/language_coverage/weak_exit.spock	weak_exit_ok	0	ok	ci/language_coverage/weak_exit.spock	weak_exit_bad	1	property
fairness.strong-formula	Behavior	ci/language_coverage/strong_exit.spock	strong_exit_ok	0	ok	ci/language_coverage/strong_exit.spock	strong_exit_bad	1	property
BranchFormula.And	Branch	ci/language_pairs/last/paths.spock	both_ok	0	ok	ci/language_pairs/last/paths.spock	both_bad	1	property
BranchFormula.Implies	Branch	ci/language_pairs/last/paths.spock	implies_goal_ok	0	ok	ci/language_pairs/last/paths.spock	implies_goal_bad	1	property
BranchFormula.Not	Branch	ci/language_pairs/last/paths.spock	avoids_ok	0	ok	ci/language_pairs/last/paths.spock	avoids_bad	1	property
BranchFormula.Or	Branch	ci/language_pairs/last/paths.spock	either_ok	0	ok	ci/language_pairs/last/paths.spock	either_bad	1	property
BranchFormula.State	Branch	ci/language_pairs/last/paths.spock	at_goal_ok	0	ok	ci/language_pairs/last/paths.spock	at_goal_bad	1	property
BranchOp.Always	Branch	ci/language_pairs/last/paths.spock	stays_small_ok	0	ok	ci/language_pairs/last/paths.spock	stays_small_bad	1	property
BranchOp.Inevitably	Branch	ci/language_pairs/last/paths.spock	must_visit_ok	0	ok	ci/language_pairs/last/paths.spock	must_visit_bad	1	property
BranchOp.PossiblyNext	Branch	ci/language_pairs/last/paths.spock	immediate_ok	0	ok	ci/language_pairs/last/paths.spock	immediate_bad	1	property
BranchOp.PotentiallyAlways	Branch	ci/language_pairs/last/paths.spock	safe_cycle_ok	0	ok	ci/language_pairs/last/paths.spock	safe_cycle_bad	1	property
bounded.binary	Branch	ci/language_pairs/last/paths.spock	both_soon_ok	0	ok	ci/language_pairs/last/paths.spock	both_soon_bad	1	property
bounded.possibly	Branch	ci/language_pairs/last/paths.spock	before_limit_ok	0	ok	ci/language_pairs/last/paths.spock	before_limit_bad	1	property
Temporal.Step	Behavior	ci/language_pairs/last/two_state.spock	unit_steps_ok	0	ok	ci/language_pairs/last/two_state.spock	unit_steps_bad	1	step_property
setting.properties	Temporal	ci/language_pairs/last/duties.spock	monitored_ok	0	ok	ci/language_pairs/last/duties.spock	monitored_bad	1	property
fairness.strong	Temporal	ci/language_pairs/last/schedule.spock	strong_ok	0	ok	ci/language_pairs/last/schedule.spock	strong_bad	1	property
fairness.changes	Behavior	ci/language_pairs/last/schedule.spock	changes_ok	0	ok	ci/language_pairs/last/schedule.spock	changes_bad	1	property
setting.fairness	Temporal	ci/language_pairs/last/schedule.spock	scheduled_ok	0	ok	ci/language_pairs/last/schedule.spock	scheduled_bad	1	property
fairness.bound	Behavior	ci/language_pairs/first/bound.spock	bound_ok	0	ok	ci/language_pairs/first/bound.spock	bound_bad	1	property
branch.deadline	Branch	ci/language_pairs/first/branch.spock	branch_ok	0	ok	ci/language_pairs/first/branch.spock	branch_bad	1	property
"#;
}
