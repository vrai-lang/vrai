//! FAMILYBASE structural adapter and cross-language controls. No publication.
#![deny(warnings)]
#[path = "../compiled_family/plan.rs"]
pub mod plan;
#[path = "../compiled_route/route.rs"]
pub mod route;
pub mod slots;

fn main() {
    eprintln!("Use the FAMILYBASE check recipe for the experimental adapter.");
}

#[cfg(test)]
#[path = "../trace_values/collections.rs"]
pub mod collections;
#[cfg(test)]
#[path = "../compiled_family/replay.rs"]
pub mod replay;
#[cfg(test)]
const MAX_BYTES: usize = 16 << 20;

#[cfg(test)]
#[derive(Debug, PartialEq, Eq, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct State {
    k: u64,
    a: Vec<serde_json::Value>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use plan::{Description, Family, Label, Occurrence};
    use route::{Duty, Listing, Refusal};
    use serde::Deserialize;
    use serde_json::json;
    use sha2::{Digest, Sha256};
    use spock_ir::Program;
    use spock_syntax::ast::File;
    use spock_types::{Constants, Disk, Entry, SourceRoot};
    use std::fs;

    const CLOCK: &str = "spock/specs/real_time_hour_clock.spock";
    const RESET: &str = "spock/examples/reset_cause.spock";
    const TREE: &str = "spock/specs/span_tree.spock";

    fn load(file: &str, model: &str) -> (File, Program) {
        let path = format!("{}/../../../{file}", env!("CARGO_MANIFEST_DIR"));
        let source = fs::read_to_string(&path).unwrap();
        let ast = spock_syntax::parse(&source).unwrap();
        let root = SourceRoot::infer_on_disk(&path).unwrap();
        let entry = Entry { path: &path, source: &source, root: &root, files: &Disk };
        let p =
            spock_types::load_parsed(&ast, entry, Some(model), Constants::Bound).unwrap().program;
        (ast, p)
    }

    fn expected(ast: &File, p: &Program) -> Result<slots::Binding, Refusal> {
        slots::derive(ast, &p.model.name, p)
    }

    #[test]
    fn checkpoint() {
        let (ast, mut p) = load(CLOCK, "mc");
        let b = expected(&ast, &p).unwrap();
        assert_eq!(b.place, Occurrence { position: 6, index: 0 });
        assert_eq!(b.labels[5].methods, ["rho_is_positive"]);
        assert_eq!(b.duties, [Duty::Step, Duty::Range, Duty::Deadlock]);
        println!("BOUND mc {b:?}");
        let i = p.model.assumptions[0].index();
        p.fns[i].span.lo += 1;
        assert_eq!(expected(&ast, &p), Err(Refusal::Lowered(Listing::Assumptions)));
    }

    #[test]
    fn local_spec_keeps_fairness_and_ordinary_positions() {
        for (file, model, family, fair, count, deadlock) in [
            ("spock/specs/acp_sb.spock", "valid", Family::Behavior, 3, 6, false),
            ("spock/specs/reachable.spock", "mc", Family::Temporal, 5, 5, true),
        ] {
            println!(
                "EXPECTED {file} {model} fairness={fair} invariants={count} deadlock={deadlock}"
            );
            let (ast, mut p) = load(file, model);
            let b = expected(&ast, &p).unwrap();
            assert_eq!(b.family, family);
            assert_eq!(b.labels[fair].key, "fairness");
            assert_eq!(b.labels[fair + 1].key, "invariants");
            assert_eq!(b.labels[fair + 1].methods.len(), count);
            assert_eq!(b.place, Occurrence { position: fair + 2, index: 0 });
            let mut duties = vec![Duty::Step];
            duties.extend((0..count).map(Duty::Invariant));
            if deadlock {
                duties.push(Duty::Deadlock);
            }
            assert_eq!(b.duties, duties);
            if let Description::Behavior { lists } = &b.description {
                let slots: Vec<_> = lists.model.iter().map(|i| i.at_).collect();
                let at = |index| Occurrence { position: fair, index };
                assert_eq!(slots, [at(0), at(0), at(0), at(1)]);
                assert_eq!(lists.asked, [b.place]);
            }
            println!("SPEC {file} {model} {b:?}");
            p.model.invariants.swap(0, 1);
            assert_eq!(expected(&ast, &p), Err(Refusal::Lowered(Listing::Invariants)));
            p.model.invariants.swap(0, 1);
            let id = p.model.invariants[0].index();
            p.fns[id].span.hi += 1;
            assert_eq!(expected(&ast, &p), Err(Refusal::Lowered(Listing::Invariants)));
            p.fns[id].span.hi -= 1;
            p.model.fairness.clear();
            assert_eq!(expected(&ast, &p), Err(Refusal::Duties));
        }
    }

    #[test]
    fn inherited_terminal_is_required_and_must_be_the_selected_method() {
        let (ast, mut p) = load(RESET, "same_open_reader");
        let b = expected(&ast, &p).unwrap();
        assert_eq!(b.labels[2].methods, ["State::closed"]);
        assert_eq!(b.place.position, 3);
        assert_eq!(b.duties, [Duty::Step, Duty::Terminal(0), Duty::Deadlock]);
        let terminal = p.model.terminal.take().unwrap();
        let err = Err(Refusal::Lowered(Listing::Terminal));
        assert_eq!(expected(&ast, &p), err);
        p.model.terminal = Some(terminal);
        p.fns[terminal.index()].name = "State::listening".into();
        assert_eq!(expected(&ast, &p), err);
    }

    #[test]
    fn every_invariant_in_order_and_no_foreign_model() {
        let (ast, mut p) = load(TREE, "five_nodes");
        let b = expected(&ast, &p).unwrap();
        assert_eq!(b.labels[7].methods, ["State::type_ok", "State::safety"]);
        assert_eq!(b.place.position, 8);
        let err = Err(Refusal::Lowered(Listing::Invariants));
        let id = p.model.invariants.pop().unwrap();
        assert_eq!(expected(&ast, &p), err);
        p.model.invariants.extend([id, id]);
        assert_eq!(expected(&ast, &p), err);
        p.model.invariants.pop();
        p.model.invariants.swap(0, 1);
        assert_eq!(expected(&ast, &p), err);
        p.model.invariants.swap(0, 1);
        p.model.assumptions.clear();
        assert_eq!(expected(&ast, &p), Err(Refusal::Lowered(Listing::Assumptions)));
        // The full plan checks the property span before the v1 predicates.
        let (_, other) = load("spock/specs/yo_yo_pruning.spock", "five_nodes");
        assert_eq!(expected(&ast, &other), Err(Refusal::Position));
    }

    // A projection for the comparison test, not a wire format or a way
    // to construct a published answer. All outputs come from FamilyReply.
    #[derive(Debug, Deserialize)]
    #[serde(rename_all = "snake_case", deny_unknown_fields)]
    enum Finding {
        Holds,
        Loop { slot: usize, path: Vec<State>, back: usize },
        Start { slot: usize, state: State },
        Path { slot: usize, states: Vec<State> },
    }

    #[derive(Debug, Deserialize)]
    #[serde(rename_all = "snake_case")]
    enum Name {
        Step,
        Range,
        Deadlock,
    }
    #[derive(Debug, Deserialize)]
    #[serde(rename_all = "snake_case")]
    enum Predicate {
        Invariant,
        Terminal,
    }
    #[derive(Debug, Deserialize)]
    #[serde(untagged)]
    enum WireDuty {
        Named(Name),
        At(Predicate, usize),
    }
    impl WireDuty {
        fn duty(&self) -> Duty {
            match self {
                Self::Named(Name::Step) => Duty::Step,
                Self::Named(Name::Range) => Duty::Range,
                Self::Named(Name::Deadlock) => Duty::Deadlock,
                Self::At(Predicate::Invariant, i) => Duty::Invariant(*i),
                Self::At(Predicate::Terminal, i) => Duty::Terminal(*i),
            }
        }
    }

    #[derive(Debug, Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Exhaustion {
        reason: String,
        statement: Family,
        labels: Vec<Label>,
        place: Occurrence,
        duties: Vec<WireDuty>,
        description: Description,
    }

    #[derive(Debug, Deserialize, PartialEq, Eq)]
    #[serde(rename_all = "snake_case")]
    enum BaseSafety {
        Proved,
        UnprovedByRefutation,
    }

    #[derive(Debug, Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Observation {
        schema_version: u8,
        request_id: String,
        model: String,
        statement: Family,
        labels: Vec<Label>,
        place: Occurrence,
        duties: Vec<WireDuty>,
        description: Description,
        finding: Finding,
        base_safety: BaseSafety,
        path_states: Option<usize>,
    }

    fn compare(b: &slots::Binding, o: &Observation) -> Result<(), Refusal> {
        let duties = o.duties.iter().map(WireDuty::duty).collect::<Vec<_>>();
        b.compare(o.statement, &o.description, o.place, &o.labels, &duties)
    }

    fn inspect(b: slots::Binding, plan: &plan::Plan<'_>, mut o: Observation, kind: &str) {
        compare(&b, &o).unwrap();
        let (slot, path, back) = match (&o.finding, b.family) {
            (Finding::Holds, _) => {
                assert_eq!(kind, "ok");
                (None, &[][..], None)
            }
            (
                Finding::Loop { slot, path, back },
                Family::Temporal | Family::Past | Family::Behavior,
            ) => (Some(*slot), path.as_slice(), Some(*back)),
            (Finding::Start { slot, state }, Family::Branch) => {
                (Some(*slot), std::slice::from_ref(state), None)
            }
            (Finding::Path { slot, states }, Family::Branch) => {
                (Some(*slot), states.as_slice(), None)
            }
            _ => panic!("wrong witness kind"),
        };
        // Only loop refutations lack a global base-safety projection.
        // Derive the scope and witness length independently of the renderer.
        let safety = if back.is_some() {
            assert_eq!(o.base_safety, BaseSafety::UnprovedByRefutation);
            "unproved_by_refutation"
        } else {
            assert_eq!(o.base_safety, BaseSafety::Proved);
            "proved"
        };
        assert_eq!(o.path_states, slot.map(|_| path.len()));
        if let Some(i) = slot {
            assert_eq!(kind, "property");
            assert_eq!(i, b.place.index);
            println!("REPLAY {:?}", replay::validate(plan, path, back, 100000).unwrap());
        }
        let length = o.path_states.map(|n| format!(" path_states={n}")).unwrap_or_default();
        println!("MATCH {} {kind} base_safety={safety}{length} {b:?}", o.model);
        // Perturb real checked observations, never a hand-authored positive.
        o.place.position += 1;
        assert_eq!(compare(&b, &o), Err(Refusal::Position));
        o.place.position -= 1;
        o.labels.swap(0, 1);
        assert_eq!(compare(&b, &o), Err(Refusal::Position));
        o.labels.swap(0, 1);
        o.duties.swap(0, 1);
        assert_eq!(compare(&b, &o), Err(Refusal::Duties));
        o.duties.swap(0, 1);
        let last = o.duties.pop().unwrap();
        assert_eq!(compare(&b, &o), Err(Refusal::Duties));
        o.duties.push(last);
        let i = o
            .labels
            .iter()
            .position(|l| matches!(l.key.as_str(), "assumptions" | "terminal" | "invariants"))
            .unwrap();
        o.labels[i].position += 1;
        assert_eq!(compare(&b, &o), Err(Refusal::Position));
        o.labels[i].position -= 1;
        o.labels[i].methods.pop();
        assert_eq!(compare(&b, &o), Err(Refusal::Method));
    }

    #[test]
    #[ignore = "requires the checked Lean replies produced by the recipe"]
    fn checked_observations() {
        let dir = std::env::var_os("BASE_ROWS").expect("missing checked replies");
        let root = std::path::PathBuf::from(dir);
        for line in fs::read_to_string(root.join("cases")).unwrap().lines() {
            let fields: Vec<_> = line.split_whitespace().collect();
            let [id, file, model, kind, outcome] = fields.as_slice() else { panic!("bad control") };
            let (ast, p) = load(file, model);
            let src = fs::read(root.join("inputs").join(file)).unwrap();
            assert_eq!(
                src,
                fs::read(format!("{}/../../../{file}", env!("CARGO_MANIFEST_DIR"))).unwrap()
            );
            let digest = format!("{:x}", Sha256::digest(&src));
            let request =
                json!([3, file, [[file, digest]], model, {}, [100000, 100000, 67108864, 30000]]);
            let rid = format!("{:x}", Sha256::digest(request.to_string()));
            if *outcome != "checked" {
                let why = *outcome;
                let plan: Exhaustion = serde_json::from_slice(
                    &fs::read(root.join(format!("{id}.exhausted"))).unwrap(),
                )
                .unwrap();
                assert_eq!(plan.reason, why);
                let b = expected(&ast, &p).unwrap();
                let duties = plan.duties.iter().map(WireDuty::duty).collect::<Vec<_>>();
                b.compare(plan.statement, &plan.description, plan.place, &plan.labels, &duties)
                    .unwrap();
                assert!(!root.join(format!("{id}.json")).exists());
                assert!(!root.join(format!("{id}.bin")).exists());
                println!("UNANSWERED {id} {why} confirmed plan {b:?}");
                continue;
            }
            let bytes = fs::read(root.join(format!("{id}.json"))).unwrap();
            assert!(bytes.len() <= MAX_BYTES);
            let o: Observation = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(o.schema_version, 3);
            assert_eq!(o.request_id, rid);
            assert_eq!(o.model, *model);
            slots::bind(&ast, model, &p, |b, plan| inspect(b, plan, o, kind)).unwrap();
        }
    }
}
