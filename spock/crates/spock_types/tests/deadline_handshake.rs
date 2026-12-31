//! F0030. Hand-derived expectations for the two drivers. These tests only check lowering.
//!
//! Advance always changes the state and stays enabled. Idling costs zero changes and
//! cannot discharge weak fairness. Every fair run therefore repeats the phase cycle
//! with arbitrary finite stretches of idle steps, and progresses from every phase.
//! In handshake_ok every request sees 0 -> 2 -> 3, even with idles in [0,0,2,2,3,0].
//! The ack on change two is timely. In handshake_bad take [0,0,1,2,3] and cycle.
//! From t=0 the change counts are 0,0,1,2,3. The first ack at far=4 crosses
//! the bound, and repeating 3 -> 0 -> 1 -> 2 -> 3 gives a fair progressing suffix.
#![cfg(feature = "experimental-certified-run")]

use spock_ir::{BranchFormula as B, BranchOp as Op, Program, Span, Temporal, Type};
use spock_syntax::ast::{ExprKind, Item, ModelEntry};
use spock_syntax::parse;
use spock_types::{Loaded, TemporalSource, lower_with_expect};

const SOURCE: &str = include_str!("files/deadline_handshake.spock");

fn load(source: &str, selected: &str) -> Loaded {
    let file = parse(source).unwrap();
    let loaded = lower_with_expect(&file, "deadline_handshake.spock", Some(selected)).unwrap();
    assert_eq!(loaded.program.model.name, selected);
    loaded
}

// Take the expectation from the original parent's syntax, even for modified inputs.
fn written_site() -> Span {
    let file = parse(SOURCE).unwrap();
    for item in &file.items {
        let Item::Model(model) = item else { continue };
        if model.name.text != "handshake_ok" {
            continue;
        }
        for entry in &model.entries {
            let ModelEntry::Set { key, value, .. } = entry else { continue };
            if key.text != "properties" {
                continue;
            }
            let ExprKind::Seq(items) = &value.kind else { panic!() };
            let [item] = items.as_slice() else { panic!() };
            let ExprKind::Path(path) = &item.kind else { panic!() };
            assert_eq!(path.text(), "State::response");
            return Span { file: 0, lo: item.span.lo, hi: item.span.hi };
        }
    }
    panic!("missing handshake_ok properties")
}

fn predicates(program: &Program) -> [&str; 2] {
    let [prop] = program.model.properties.as_slice() else { panic!("expected one property") };
    assert_eq!(prop.name, "State::response");
    let Temporal::Branch(tree) = &prop.formula else { panic!() };
    let B::Paths(Op::Always(None), body) = tree.as_ref() else { panic!() };
    let B::Implies(lhs, rhs) = body.as_ref() else { panic!() };
    let B::Paths(Op::Inevitably(Some(k)), goal) = rhs.as_ref() else { panic!() };
    assert_eq!(*k, 2_u32);
    let (B::State(p), B::State(q)) = (lhs.as_ref(), goal.as_ref()) else { panic!() };
    assert_ne!(p, q);
    [p, q].map(|id| {
        let f = &program.fns[id.index()];
        assert_eq!(f.params, 1);
        assert_eq!(program.tys[f.locals[0].ty.index()], Type::Def(program.state));
        assert_eq!(program.tys[f.ret.index()], Type::Bool);
        f.name.as_str()
    })
}

#[derive(Debug, PartialEq, Eq)]
enum Mismatch {
    Occurrence,
    PredicateOrder,
}

fn check(loaded: &Loaded) -> Result<(), Mismatch> {
    let predicates = predicates(&loaded.program);
    let prop = &loaded.program.model.properties[0];
    let [TemporalSource::Named(site)] = loaded.temporal_sources.as_slice() else {
        panic!("expected one named source")
    };
    if prop.span != written_site() || *site != prop.span {
        return Err(Mismatch::Occurrence);
    }
    if predicates != ["State::request", "State::ack"] {
        return Err(Mismatch::PredicateOrder);
    }
    Ok(())
}

#[test]
fn both_timings_use_the_same_fair_action_and_written_deadline() {
    let models = [("handshake_ok", "State::direct"), ("handshake_bad", "State::buffered")];
    for (name, init) in models {
        let loaded = load(SOURCE, name);
        let program = &loaded.program;
        let model = &program.model;
        assert_eq!(program.actions[model.init.index()].name, init);
        assert_eq!(program.actions[model.next.index()].name, "State::next");
        let [duty] = model.fairness.as_slice() else { panic!("expected one fair action") };
        assert!(!duty.strong);
        assert_eq!(program.actions[duty.action.index()].name, "State::advance");
        assert_eq!(check(&loaded), Ok(()));
    }
}

#[test]
fn rejects_exchanged_occurrence() {
    let source = SOURCE.replace(
        "init = State::buffered;",
        "init = State::buffered; properties = [State::response];",
    );
    let other = load(&source, "handshake_bad");
    let mut original = load(SOURCE, "handshake_bad");
    assert_eq!(check(&original), Ok(()));
    let old = &original.program.model.properties[0];
    let new = &other.program.model.properties[0];
    assert_eq!(old.formula, new.formula);
    assert_ne!(old.span, new.span);
    assert!(matches!(other.temporal_sources[..], [TemporalSource::Named(s)] if s == new.span));
    assert_eq!(check(&other), Err(Mismatch::Occurrence));

    // Exchange only the source occurrence, keeping the inherited IR untouched.
    original.temporal_sources = other.temporal_sources;
    assert_eq!(check(&original), Err(Mismatch::Occurrence));
}

#[test]
fn rejects_swapped_predicates() {
    let source = SOURCE.replace("State::request, State::ack", "State::ack, State::request");
    let swapped = load(&source, "handshake_bad");
    assert_eq!(swapped.program.model.properties[0].span, written_site());
    assert_eq!(predicates(&swapped.program), ["State::ack", "State::request"]);
    assert_eq!(check(&swapped), Err(Mismatch::PredicateOrder));
}
