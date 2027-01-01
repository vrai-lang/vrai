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

// Preserve each field token through replay AND publication. The typed
// reader checks constructor shape, duplicates and wide tags recursively.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(transparent)]
struct Value(Box<serde_json::value::RawValue>);

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        self.0.get() == other.0.get()
    }
}
impl Eq for Value {}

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
    Failed {
        reply: Reply,
        replay: replay::Label,
        #[serde(skip_serializing_if = "Option::is_none")]
        base_safety: Option<BaseSafety>,
    },
}

// A time counterexample proves a property failure on its path. The
// echoed duties identify the request, not a verdict on all states.
#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum BaseSafety {
    UnprovedByRefutation,
}

// No Deserialize: the writer cannot supply its own replay classification.
#[derive(Debug, Serialize)]
pub struct Published(Outcome);

impl Published {
    // The caller may narrow complete replay when a conjunct is unchecked.
    // Keep values typed instead of round-tripping wide tags through f64.
    pub fn steps_only(mut self) -> Self {
        if let Outcome::Failed { replay, .. } = &mut self.0
            && *replay == replay::Label::ReplayedCompletely
        {
            *replay = replay::Label::StepsReplayedFairnessAndPropertyByProvedChecker;
        }
        self
    }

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
    let base_safety = back.map(|_| BaseSafety::UnprovedByRefutation);
    Ok(Published(Outcome::Failed { reply: r, replay, base_safety }))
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
        if std::path::Path::new(file).is_absolute() {
            // Generated ordinary-Spock controls already live in a private directory.
            file.to_owned()
        } else if let Some(name) = file.strip_prefix("ci/") {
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

    fn field(v: impl Serialize) -> Value {
        Value(serde_json::value::to_raw_value(&v).unwrap())
    }

    fn value(v: &Ir) -> Value {
        match v {
            Ir::Bool(b) => field(b),
            Ir::Int(i) => field(i),
            Ir::Atom(_, k) => field(State { k: (*k).into(), a: vec![] }),
            Ir::Struct(_, args) => field(State { k: 0, a: args.iter().map(value).collect() }),
            Ir::Map(entries) => field(
                entries
                    .iter()
                    .map(|(k, v)| State { k: 0, a: vec![value(k), value(v)] })
                    .collect::<Vec<_>>(),
            ),
            Ir::Ctor(_, k, args) => {
                field(State { k: (*k).into(), a: args.iter().map(value).collect() })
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

    fn ordinary_checked(file: &str, model: &str, code: &str, kind: &str, p: &Program) -> Stock {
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
        expected.outcome
    }

    fn stock(file: &str, model: &str, code: &str, kind: &str, plan: &Plan<'_>) -> Finding {
        let p = plan.program;
        let f = finding(p, &ordinary_checked(file, model, code, kind, p), plan.family());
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
                let json = serde_json::to_value(&out).unwrap();
                let safety = json.pointer("/failed/base_safety");
                if matches!(f, Finding::Loop { .. }) {
                    assert_eq!(safety.and_then(|v| v.as_str()), Some("unproved_by_refutation"));
                } else {
                    assert!(safety.is_none());
                }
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
            path: xs.iter().map(|n| State { k: 0, a: vec![field(*n)] }).collect(),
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
            &labels,
            plan.place().position,
            plan.place().index,
        ))
        .unwrap();
        let duties: Vec<_> = plan.duties().iter().map(Duty::from).collect();
        let full = serde_json::to_value((
            file,
            model,
            format!("{:?}", plan.family()),
            labels,
            plan.place().position,
            plan.place().index,
            duties,
            plan.description(),
        ))
        .unwrap();
        full_row(dir, id, file, model, full);
        std::fs::write(dir.join(format!("{id}.row")), format!("{file}\t{model}\t{row}\n")).unwrap();
    }

    // The check recipe's staged imports and graph exports are sufficient for
    // a full comparison. The only inputs to Lean are requests and graphs.
    const COMPARE: &str = r#"
import CheckFamilyBytes
import Surface.Json
open Lean F0.V11 F0.V11.Compiled F0.V11.Compiled.Family

def dutyJson : Duty → Json
  | .step => .str "step"
  | .range => .str "range"
  | .invariant i => .arr #[.str "invariant", toJson i]
  | .terminal i => .arr #[.str "terminal", toJson i]
  | .deadlock => .str "deadlock"

def placeJson (k : Occurrence) : Json :=
  Json.mkObj [("position", toJson k.position), ("index", toJson k.index)]

partial def valJson : V → Json
  | .bool b => .bool b
  | .int i => toJson i
  | .list xs => .arr (xs.map valJson).toArray
  | .con k xs => Json.mkObj [("k", toJson k), ("a", .arr (xs.map valJson).toArray)]

def partName : Part → String
  | .initial => "initial"
  | .invariant => "invariant"
  | .live => "live"

def descJson : Description → Json
  | .temporal ps => Json.mkObj [("temporal", Json.mkObj [("parts", toJson (ps.map partName))])]
  | .behavior b =>
    let instances := b.model.map fun i => Json.mkObj [("at_", placeJson i.at_), ("strong", toJson i.strong),
      ("names", toJson i.names), ("values", toJson (i.values.map valJson))]
    let lists := Json.mkObj [("asked", toJson (b.asked.map fun x => placeJson x.1)),
      ("owed", toJson (b.owed.map fun x => placeJson x.1)), ("model", toJson instances),
      ("vacant", toJson (b.vacant.map placeJson)), ("views", toJson (b.views.map placeJson))]
    Json.mkObj [("behavior", Json.mkObj [("lists", lists)])]
  | .branch (.unsupported _) => Json.mkObj [("branch", Json.mkObj [("asked", .str "unsupported")])]
  | .past (.unsupported _) k =>
    let time : Json := match k with
      | .past => .str "past"
      | .within n => Json.mkObj [("within", toJson n)]
    Json.mkObj [("past", Json.mkObj [("asked", .str "unsupported"), ("kind", time)])]
  | _ => .null

def main : IO Unit := do
  for request in ← IO.FS.lines "requests" do
    let [file, model] := request.splitOn "\t" | throw (IO.userError "bad request")
    let raw ← IO.FS.readFile ("graphs/" ++ file ++ ".json")
    let g ← IO.ofExcept (Json.parse raw >>= Surface.decodeGraph)
    match deriveRoute g model with
    | .error why => IO.println (Json.arr #[toJson file, toJson model, toJson why]).compress
    | .ok p =>
      let labels := p.labels.map fun l => Json.arr #[toJson l.key, toJson l.position, toJson l.methods]
      let duties := (dutiesOf p.target.base.steps.context.base).map dutyJson
      let some desc := p.target.description | throw (IO.userError "missing description")
      IO.println (Json.arr #[toJson file, toJson model, toJson p.target.kind.name, toJson labels,
        toJson p.place.position, toJson p.place.index, toJson duties, descJson desc]).compress
"#;

    fn full_row(dir: &std::path::Path, id: &str, file: &str, model: &str, row: serde_json::Value) {
        std::fs::write(dir.join(format!("{id}.full")), format!("{file}\t{model}\t{row}\n"))
            .unwrap();
    }

    fn corpus_plan(row: usize, file: &str, model: &str, result: &Result<Plan<'_>, route::Refusal>) {
        let Some(dir) = std::env::var_os("FAMILY_PLANS") else { return };
        let dir = std::path::Path::new(&dir);
        export_plan(dir, &format!("corpus{row:03}"), file, model, result);
    }

    fn export_plan(
        dir: &std::path::Path,
        id: &str,
        file: &str,
        model: &str,
        result: &Result<Plan<'_>, route::Refusal>,
    ) {
        match result {
            Ok(plan) => record_plan(dir, id, file, model, plan),
            Err(why) => {
                let reason = match why {
                    route::Refusal::Length => "product limit".to_owned(),
                    route::Refusal::Duties => "property count".to_owned(),
                    route::Refusal::Mixed => "fairness".to_owned(),
                    route::Refusal::Shape => "unsupported".to_owned(),
                    route::Refusal::Unknown(name) => format!(
                        "route F0.V11.Compiled.Routing.Problem.invalid \"modules: unresolved name {name}\""
                    ),
                    _ => panic!("{file} {model} {why:?}"),
                };
                full_row(
                    dir,
                    id,
                    file,
                    model,
                    serde_json::to_value((file, model, reason)).unwrap(),
                );
            }
        }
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

    fn parsed(source: &str) -> (File, Program) {
        let path = "clock.spock";
        let ast = spock_syntax::parse(source).unwrap();
        let root = SourceRoot::infer(path);
        let entry = Entry { path, source, root: &root, files: &Disk };
        let p = spock_types::load_parsed(&ast, entry, Some("m"), Constants::Bound).unwrap().program;
        (ast, p)
    }

    fn inline(source: &str) -> (File, Program) {
        let (ast, p) = parsed(source);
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

    // Test-only fixture. Export the exact bytes supplied to ordinary Spock,
    // including negative requests, for the independent deriveRoute comparison.
    fn compare_source(source: &str, expected: Result<Family, route::Refusal>, holds: bool) {
        let (ast, p) = parsed(source);
        let result = plan::derive(&ast, "m", &p);
        let id = format!("extra_{:x}", Sha256::digest(source));
        let name = format!("repro_{id}.spock");
        let temp = tempfile::tempdir().unwrap();
        let file = temp.path().join(&name);
        std::fs::write(&file, source).unwrap();
        let (code, kind) = if holds { ("0", "ok") } else { ("1", "property") };
        println!("EXPECTED {id} {code}/{kind} {expected:?} {source}");
        let outcome = ordinary_checked(file.to_str().unwrap(), "m", code, kind, &p);
        assert_eq!(result.as_ref().map(Plan::family), expected.as_ref().copied());
        if let Ok(plan) = &result {
            let answer = finding(&p, &outcome, plan.family());
            assert_eq!(read(plan, &fixture(plan, answer.clone())).unwrap().finding(), &answer);
        }
        println!("ORDINARY {id} {code}/{kind}");
        if let Some(dir) = std::env::var_os("FAMILY_PLANS") {
            let dir = std::path::Path::new(&dir);
            std::fs::write(dir.join(&name), source).unwrap();
            export_plan(dir, &id, &name, "m", &result);
        }
    }

    #[test]
    fn product_counts_bodies_after_domain_expansion() {
        for (n, predicate, holds, expected) in [
            (4, "s.n < i", true, Ok(Family::Behavior)),
            (4, "s.n == i", false, Ok(Family::Behavior)),
            (5, "s.n < i", true, Err(route::Refusal::Length)),
        ] {
            compare_source(
                &format!(
                    "{CLOCK}
                type Id = 1..={n};
                fn visits() -> Temporal {{
                    all i: Id {{ always(eventually(fn(s: State) {{ {predicate} }})) }}
                }}
                model m {{
                    init = State::init; next = State::toggle;
                    fairness = [all i: Id {{ weakly_fair(State::toggle) }}];
                    properties = [visits];
                }}"
                ),
                expected,
                holds,
            );
        }
    }

    #[test]
    fn typed_and_computed_fairness() {
        use plan::Binding::{Atom, Int};
        let atom = |k| Atom { k, a: [] };
        for (row, name, model, values) in [
            (99, "chang_roberts", "three", vec![Int(1), Int(2), Int(3)]),
            (122, "dijkstra_mutex", "three", vec![atom(0), atom(1), atom(2)]),
            (126, "dining_philosophers_pcal", "five", vec![]),
            (223, "prisoner", "three", vec![atom(0), atom(1), atom(2)]),
            (224, "prisoner", "three_light_unknown", vec![atom(0), atom(1), atom(2)]),
            (225, "prisoner", "solo", vec![atom(0)]),
            (226, "prisoner", "solo_light_unknown", vec![atom(0)]),
            (227, "prisoners", "four", vec![atom(1), atom(2), atom(3)]),
        ] {
            let file = format!("spock/specs/{name}.spock");
            let (ast, p) = load(&file, model);
            println!("EXPECTED {row} {file} {model} 0 ok");
            assert!(matches!(ordinary_checked(&file, model, "0", "ok", &p), Stock::Ok));
            println!("ORDINARY {row} {model} 0 ok");
            let result = plan::bind(&ast, model, &p);
            corpus_plan(row, &file, model, &result);
            if row == 126 {
                // Five copies of always(eventually(..)) need ten product bodies.
                assert_eq!(result.unwrap_err(), route::Refusal::Length);
                continue;
            }
            let plan = plan::derive(&ast, model, &p).unwrap();
            assert_eq!(plan.duties(), result.unwrap().duties());
            let Description::Behavior { lists } = plan.description() else { panic!("{file}") };
            let bound: Vec<_> = lists.model.iter().flat_map(|i| i.values.iter().copied()).collect();
            assert_eq!(bound, values, "{file} {model}");
            let reply = fixture(&plan, Finding::Holds);
            read(&plan, &reply).unwrap();
            for reorder in [false, true] {
                let mut bad = reply.clone();
                let Description::Behavior { lists } = &mut bad.description else { panic!() };
                if reorder {
                    if lists.model.len() < 2 {
                        continue;
                    }
                    lists.model.swap(0, 1);
                } else {
                    lists.model.last_mut().unwrap().values[0] = Int(-1);
                }
                assert_eq!(read(&plan, &bad).unwrap_err(), Error::Description);
            }
        }
    }

    #[test]
    fn named_fairness_keeps_the_written_method_and_expands_its_leaves() {
        for (goal, holds) in [("arrives", true), ("starts_one", false)] {
            for (setting, family) in
                [("schedule()", Family::Temporal), ("State::rules", Family::Behavior)]
            {
                compare_source(&format!(
                    "{CLOCK}
                    fn schedule() -> Fairness {{ [weakly_fair(State::toggle)] }}
                    impl State {{
                        fn rules() -> Fairness {{
                            [schedule, all i in 1..=2 {{ strongly_fair(fn(s: State) {{ s.toggle() }}) }}]
                        }}
                    }}
                    model m {{ init = State::init; next = State::toggle;
                        fairness = {setting}; properties = [State::{goal}]; }}"
                ), Ok(family), holds);
            }
        }
    }

    fn imported(source: &str, library: &str) -> (File, Program) {
        let temp = tempfile::tempdir().unwrap();
        let file = temp.path().join("entry.spock");
        let path = file.to_str().unwrap();
        std::fs::write(temp.path().join("library.spock"), library).unwrap();
        std::fs::write(path, source).unwrap();
        let ast = spock_syntax::parse(source).unwrap();
        let root = SourceRoot::infer_on_disk(path).unwrap();
        let entry = Entry { path, source, root: &root, files: &Disk };
        let p = spock_types::load_parsed(&ast, entry, Some("m"), Constants::Bound).unwrap().program;
        (ast, p)
    }

    #[test]
    fn foreign_fairness_is_not_a_same_named_local_helper() {
        let (ast, p) = imported(
            &format!(
                "use library;
            {CLOCK}
            fn rules() -> Fairness {{ [weakly_fair(State::toggle)] }}
            model m {{ init = State::init; next = State::toggle;
                fairness = library::rules; properties = [State::arrives]; }}"
            ),
            "fn rules() -> Fairness { [] }",
        );
        assert!(p.model.fairness.is_empty());
        assert_eq!(plan::derive(&ast, "m", &p).unwrap_err(), route::Refusal::Owner);
    }

    #[test]
    fn helper_must_be_local_present_and_in_order() {
        let source = format!(
            "{CLOCK}
            fn rules() -> Fairness {{ [weakly_fair(State::toggle), strongly_fair(State::toggle)] }}
            model m {{ init = State::init; next = State::toggle;
                fairness = rules(); properties = [State::arrives]; }}"
        );
        let (ast, mut program) = parsed(&source);
        assert_eq!(plan::derive(&ast, "m", &program).unwrap().family(), Family::Temporal);
        // Keep the same name and byte offsets, vary just the lowering's source file.
        program.model.fairness[0].span.file = 1;
        assert_eq!(plan::derive(&ast, "m", &program).unwrap_err(), route::Refusal::Owner);
        program.model.fairness[0].span.file = 0;
        let missing = spock_syntax::parse(&source.replace("= rules()", "= other()")).unwrap();
        assert_eq!(plan::derive(&missing, "m", &program).unwrap_err(), route::Refusal::Method);
        program.model.fairness.swap(0, 1);
        assert_eq!(plan::derive(&ast, "m", &program).unwrap_err(), route::Refusal::Position);
    }

    #[test]
    fn malformed_helper_declarations_are_not_fairness() {
        let declaration = "fn rules() -> Fairness { [weakly_fair(State::toggle)] }";
        let source = format!(
            "{CLOCK}{declaration}
            model m {{ init = State::init; next = State::toggle;
                fairness = rules(); properties = [State::arrives]; }}"
        );
        let (_, p) = parsed(&source);
        for (replacement, why) in [
            (format!("{declaration} {declaration}"), route::Refusal::Duplicate),
            (declaration.replace("rules()", "rules(n: Int)"), route::Refusal::Method),
            ("fn rules() -> Fairness { rules() }".into(), route::Refusal::Cycle),
        ] {
            let ast = spock_syntax::parse(&source.replace(declaration, &replacement)).unwrap();
            assert_eq!(plan::derive(&ast, "m", &p).unwrap_err(), why);
        }
    }

    #[test]
    fn empty_fairness_still_blocks_a_deadline() {
        compare_source(
            &format!(
                "{CLOCK}
            fn quick() -> Temporal {{ within(1) {{ leads_to(State::zero, State::one) }} }}
            model m {{ init = State::init; next = State::toggle;
                fairness = []; properties = [quick]; }}"
            ),
            Err(route::Refusal::Mixed),
            true,
        );
    }

    #[test]
    fn quantified_empty_fairness_does_not_select_branch() {
        compare_source(
            &format!(
                "{CLOCK}
            model m {{ init = State::init; next = State::toggle;
                fairness = [all i in 1..=2 {{ [] }}]; properties = [State::stays]; }}"
            ),
            Err(route::Refusal::Shape),
            false,
        );
    }

    #[test]
    fn fairness_views_strength_and_count_must_match_lowering() {
        let model = "changes_ok";
        let (ast, mut p) = load("ci/language_pairs/last/schedule.spock", model);
        assert_eq!(plan::derive(&ast, model, &p).unwrap().family(), Family::Behavior);
        let view = p.model.fairness[1].changes.take().unwrap();
        assert_eq!(plan::derive(&ast, model, &p).unwrap_err(), route::Refusal::Method);
        p.model.fairness[1].changes = Some(view);
        p.model.fairness[0].changes = Some(view);
        assert_eq!(plan::derive(&ast, model, &p).unwrap_err(), route::Refusal::Method);
        p.model.fairness[0].changes = None;
        p.model.fairness[1].strong = false;
        assert_eq!(plan::derive(&ast, model, &p).unwrap_err(), route::Refusal::Method);
        p.model.fairness[1].strong = true;
        let clause = p.model.fairness.pop().unwrap();
        assert_eq!(plan::derive(&ast, model, &p).unwrap_err(), route::Refusal::Duties);
        p.model.fairness.extend([clause.clone(), clause]);
        assert_eq!(plan::derive(&ast, model, &p).unwrap_err(), route::Refusal::Duties);
    }

    #[test]
    fn explicit_empty_fairness_keeps_its_slot() {
        for (goal, expected, holds) in [
            ("begins", Ok(Family::Temporal), true),
            ("starts_one", Ok(Family::Temporal), false),
            ("stays", Ok(Family::Branch), false),
            ("history", Err(route::Refusal::Mixed), true),
        ] {
            compare_source(
                &format!(
                    "{CLOCK}
                impl State {{
                    fn begins() -> Temporal {{ fn(s: State) {{ s.n == 0 }} }}
                    fn history() -> Temporal {{ always(once(State::zero)) }}
                }}
                model m {{ init = State::init; next = State::toggle;
                    fairness = []; properties = [State::{goal}]; }}"
                ),
                expected,
                holds,
            );
        }
    }

    #[test]
    fn named_fairness_cannot_bypass_product_or_property_limits() {
        for (row, name, model, why) in [
            (124, "dining_philosophers", "five", route::Refusal::Duties),
            (234, "readers_writers", "three", route::Refusal::Length),
        ] {
            let file = format!("spock/specs/{name}.spock");
            let (ast, p) = load(&file, model);
            println!("EXPECTED {row} {file} {model} 0 ok");
            assert!(matches!(ordinary_checked(&file, model, "0", "ok", &p), Stock::Ok));
            println!("ORDINARY {row} {model} 0 ok");
            let result = plan::bind(&ast, model, &p);
            corpus_plan(row, &file, model, &result);
            assert_eq!(result.unwrap_err(), why);
        }
    }

    #[test]
    fn single_property_local_spec_files() {
        for (row, name, model, family, holds, needs_base) in [
            (67, "acp_nb", "all_commit", Family::Behavior, false, false),
            (68, "acp_nb", "all_abort", Family::Behavior, false, false),
            (69, "acp_nb", "decision_reached_no_fault", Family::Behavior, false, false),
            (74, "acp_sb", "valid", Family::Behavior, true, true),
            (75, "acp_sb", "decision_reached_no_fault", Family::Behavior, false, false),
            (77, "acp_sb", "ac5", Family::Behavior, false, false),
            (109, "consensus", "live", Family::Temporal, true, true),
            (233, "reachable", "mc", Family::Temporal, true, true),
        ] {
            let file = format!("spock/specs/{name}.spock");
            let (ast, p) = load(&file, model);
            let (code, kind) = if holds { ("0", "ok") } else { ("1", "property") };
            println!("EXPECTED {row} {file} {model} {code}/{kind}");
            let outcome = ordinary_checked(&file, model, code, kind, &p);
            println!("ORDINARY {row} {model} {code}/{kind}");
            let result = plan::bind(&ast, model, &p);
            corpus_plan(row, &file, model, &result);
            let question = result.unwrap();
            assert_eq!(question.family(), family);
            let routed = plan::derive(&ast, model, &p).unwrap();
            assert_eq!(routed.labels(), question.labels());
            assert_eq!(routed.description(), question.description());
            assert_eq!(routed.duties(), question.duties());
            if !needs_base {
                let answer = finding(&p, &outcome, family);
                let published = read(&routed, &fixture(&routed, answer.clone())).unwrap();
                assert_eq!(published.finding(), &answer);
                assert_eq!(
                    published.replay(),
                    Some(Replay::StepsReplayedFairnessAndPropertyByProvedChecker)
                );
            }
        }
    }

    fn linear_clock() -> String {
        CLOCK.replace("    fn stays() -> Temporal { always_branch(State::zero) }\n", "")
    }

    #[test]
    fn inherited_spec_replaces_behavior_at_its_surviving_slot() {
        for (goal, holds) in [("arrives", true), ("starts_one", false)] {
            let source = format!(
                "const K: Int = 1;
                {CLOCK}
                spec first {{ init = State::init; next = State::stop; }}
                spec second {{
                    next = State::toggle;
                    fairness = [weakly_fair(State::toggle)];
                    init = State::init;
                }}
                model parent {{ init = State::init; next = State::pause;
                    properties = [State::arrives]; fairness = []; }}
                model child {{ ..parent; spec = first; deadlock = false; }}
                model m {{ ..child; spec = second; properties = [State::{goal}]; }}"
            );
            // Identical model and selected methods. Module resolution also
            // sees the unrelated branching declaration in the full clock.
            compare_source(&source, Err(route::Refusal::Unknown("always_branch".into())), holds);
            compare_source(&source.replace(CLOCK, &linear_clock()), Ok(Family::Temporal), holds);
        }
    }

    #[test]
    fn spec_replacement_keeps_inherited_duties_and_rejects_moved_instances() {
        let clock = linear_clock();
        let source = format!(
            "const K: Int = 1;
             {clock}
             fn positive() -> Bool {{ K > 0 }}
             impl State {{ fn safe(self) -> Bool {{ self.n <= K }} }}
             spec second {{
                 next = State::toggle;
                 fairness = [all i in 1..=2 {{ weakly_fair(State::toggle) }}];
                 init = State::init;
             }}
             model parent {{
                 init = State::init; assumptions = [positive]; next = State::pause;
                 properties = [State::arrives]; fairness = [];
             }}
             model m {{ ..parent; spec = second; invariants = [State::safe, State::safe]; }}"
        );
        compare_source(&source, Ok(Family::Behavior), true);
        let (ast, p) = parsed(&source);
        let plan = plan::derive(&ast, "m", &p).unwrap();
        let keys: Vec<_> = plan.labels().iter().map(|l| l.key.as_str()).collect();
        assert_eq!(
            keys,
            ["const:K", "assumptions", "properties", "next", "fairness", "init", "invariants"]
        );
        assert_eq!(plan.place().position, 2);
        let mut reply = fixture(&plan, Finding::Holds);
        let Description::Behavior { lists } = &mut reply.description else { panic!() };
        assert_eq!(lists.model.len(), 2);
        assert!(lists.model.iter().all(|x| x.at_.position == 4));
        lists.model[1].at_.position -= 1;
        assert_eq!(read(&plan, &reply).unwrap_err(), Error::Description);
        let mut reply = fixture(&plan, Finding::Holds);
        reply.duties.swap(1, 2);
        assert_eq!(read(&plan, &reply).unwrap_err(), Error::Duties);
        let mut reply = fixture(&plan, Finding::Holds);
        reply.labels[6].methods.pop();
        assert_eq!(read(&plan, &reply).unwrap_err(), Error::Labels);
    }

    #[test]
    fn local_spec_rejects_conflicting_and_unknown_bindings() {
        let clock = linear_clock();
        let text = format!(
            "{clock}
            spec local_run {{ init = State::init; next = State::toggle;
                fairness = [weakly_fair(State::toggle)]; }}
            model m {{ spec = local_run; properties = [State::arrives]; }}"
        );
        let (ast, p) = parsed(&text);
        assert_eq!(plan::derive(&ast, "m", &p).unwrap().family(), Family::Temporal);
        for (setting, why) in [
            ("spec = absent;", route::Refusal::UnknownSpec),
            ("spec = local_run; fairness = [];", route::Refusal::ConflictingSpec),
            ("spec = local_run; next = State::toggle;", route::Refusal::ConflictingSpec),
            ("spec = local_run; init = State::init;", route::Refusal::ConflictingSpec),
        ] {
            let source = text.replace("spec = local_run;", setting);
            let ast = spock_syntax::parse(&source).unwrap();
            assert_eq!(plan::derive(&ast, "m", &p).unwrap_err(), why);
        }
        for (extra, why) in [
            ("fn local_run() -> Bool { true }", route::Refusal::Duplicate),
            (
                "fn unused() -> Fairness { once(State::zero) }",
                route::Refusal::Unknown("once".into()),
            ),
            (
                "fn unused() -> Temporal { fn(a: State, b: State) { a.n == b.n } }",
                route::Refusal::Shape,
            ),
            ("struct Extra { n: Int, twice: Int = self.n * 2 }", route::Refusal::Shape),
        ] {
            let ast = spock_syntax::parse(&format!("{text} {extra}")).unwrap();
            assert_eq!(plan::derive(&ast, "m", &p).unwrap_err(), why);
        }
        // Even unused specs must pass ModuleResolve's shape checks.
        for body in
            ["init = State::init;", "init = State::init; next = State::toggle; deadlock = false;"]
        {
            let source = format!("{text} spec unused {{ {body} }}");
            let ast = spock_syntax::parse(&source).unwrap();
            assert_eq!(plan::derive(&ast, "m", &p).unwrap_err(), route::Refusal::SpecSettings);
        }
        let (foreign, lowered) = imported(
            "use library; model m { spec = library::local_run; properties = [library::State::arrives]; }",
            &format!("{CLOCK} spec local_run {{ init = State::init; next = State::toggle; }}"),
        );
        assert_eq!(
            plan::derive(&foreign, "m", &lowered).unwrap_err(),
            route::Refusal::ImportedSpec
        );
    }

    #[test]
    fn spec_expansion_does_not_merge_independent_properties() {
        for (row, name, model) in [
            (256, "simple_allocator", "three_clients"),
            (273, "sync_termination_detection", "seven"),
        ] {
            let file = format!("spock/specs/{name}.spock");
            let (ast, p) = load(&file, model);
            println!("EXPECTED {row} {file} {model} 0 ok");
            assert!(matches!(ordinary_checked(&file, model, "0", "ok", &p), Stock::Ok));
            println!("ORDINARY {row} {model} 0 ok");
            let result = plan::bind(&ast, model, &p);
            corpus_plan(row, &file, model, &result);
            assert_eq!(result.unwrap_err(), route::Refusal::Duties);
        }
    }

    #[test]
    fn domain_failures_stop_binding() {
        for (domain, why) in [
            ("1..=1000000", route::Refusal::Length),
            ("1..=(2 / 0)", route::Refusal::Lowering),
            ("1..1", route::Refusal::Duties),
        ] {
            let (ast, p) = parsed(&format!(
                "{CLOCK}model m {{ init = State::init; next = State::toggle;
                fairness = [all i in {domain} {{ weakly_fair(State::toggle) }}];
                properties = [State::arrives]; }}"
            ));
            assert_eq!(plan::derive(&ast, "m", &p).unwrap_err(), why, "{domain}");
        }
    }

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
                states: xs.iter().map(|n| State { k: 0, a: vec![field(*n)] }).collect(),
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
        if let Some(dir) = std::env::var_os("FAMILY_PLANS") {
            std::fs::write(std::path::Path::new(&dir).join("CompareFull.lean"), COMPARE).unwrap();
        }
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
        assert_eq!(xs[0].values, [plan::Binding::Int(1)]);
        assert_eq!(xs[1].values, [plan::Binding::Int(2)]);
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
    fn family_rejects_imports_and_requires_a_property_after_spec_expansion() {
        for (file, model, why) in [
            ("ci/language_coverage/imported.spock", "below_ok", route::Refusal::Owner),
            ("ci/language_coverage/spec_decl.spock", "safe_spec_ok", route::Refusal::Duties),
        ] {
            let (ast, p) = load(file, model);
            assert_eq!(plan::derive(&ast, model, &p).err(), Some(why));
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
