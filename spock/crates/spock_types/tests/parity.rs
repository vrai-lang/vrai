//! F0019. Distinguish a refused feature from a broken lowering or an ignored annotation.
mod step;

use spock_ir::{Program, Temporal};
use spock_types::load;
use step::{Fault, Value, call, int, part, parts, reachable, successors};

const STRUCT_LET: &str = "unsupported struct patterns in let bindings";
const ACTION_GUARD: &str = "unsupported action match guards";
const PREDICATE_PATTERN: &str = "unsupported predicate patterns";

fn check(next: &str, property: &str) -> Result<Program, String> {
    let source = format!(
        "struct State {{ x: (Int, Int) }}
         impl State {{
             action init() -> State {{ State {{ x: (0, 1) }} }}
             action next(self) -> State {{ {next} }}
             fn check() -> Temporal {{ {property} }}
         }}
         model m {{ init = State::init; next = State::next; properties = [State::check]; }}"
    );
    load("m.spock", &source, None).map_err(|err| err.message)
}

#[test]
fn predicate_return_annotation_must_be_boolean() {
    let error = check("self", "always(fn(s: State) -> Int { s.x.0 == 0 })").unwrap_err();
    assert_eq!(error, "expected `Bool`, found `Int`");
}

fn check_arity(program: &Program, states: usize, captures: usize) {
    let mut formula = &program.model.properties[0].formula;
    if let Temporal::All(_, _, inner) = formula {
        formula = inner;
    }
    let Temporal::Always(inner) = formula else { panic!("expected always") };
    let (id, args) = match inner.as_ref() {
        Temporal::State(id, args) if states == 1 => (id, args),
        Temporal::Step(id, args) if states == 2 => (id, args),
        other => panic!("expected a predicate of {states} states, got {other:?}"),
    };
    assert_eq!(args.len(), captures);
    assert_eq!(program.fns[id.index()].params as usize, states + captures);
}

#[test]
fn a_state_parameter_shadows_the_quantifier() {
    let program = check("self", "all s in 0..=1 { always(fn(s: State) { s.x.0 == 0 }) }").unwrap();
    check_arity(&program, 1, 0);
}

#[test]
fn predicate_patterns_bind_locals_after_states_and_captures() {
    for (property, states, captures) in [
        ("always(fn(State { x: (a, b) }) -> Bool { a + 1 == b })", 1, 0),
        ("always(fn(State { x: (a, b) }, t: State) { a == t.x.0 })", 2, 0),
        ("all k in 0..=1 { always(fn(State { x: (a, b) }) { a <= k }) }", 1, 1),
        ("all a in 0..=1 { always(fn(State { x: (a, b) }) { a <= b }) }", 1, 0),
    ] {
        let result = check("self", property);
        if cfg!(feature = "experimental-predicate-patterns") {
            check_arity(&result.unwrap(), states, captures);
        } else {
            assert_eq!(result.unwrap_err(), PREDICATE_PATTERN);
        }
    }
}

#[test]
fn invalid_tuple_pattern_reports_the_pair_size_or_the_exclusion() {
    let error = check("self", "always(fn(State { x: (a, b, c) }) { true })").unwrap_err();
    if cfg!(feature = "experimental-predicate-patterns") {
        assert_eq!(error, "the tuple has 2 components");
    } else {
        assert_eq!(error, PREDICATE_PATTERN);
    }
}

#[test]
fn even_a_shadowed_action_guard_must_be_boolean_or_explicitly_refused() {
    let next = "match self.x.0 { n if true => self, n if n + 1 => self, _ => self }";
    let error = check(next, "always(fn(s: State) { true })").unwrap_err();
    if cfg!(feature = "experimental-action-guards") {
        assert_eq!(error, "expected `Bool`, found `Int`");
    } else {
        assert_eq!(error, ACTION_GUARD);
    }
}

#[cfg(feature = "experimental-predicate-patterns")]
#[test]
fn destructuring_does_not_expose_generated_state_names() {
    let error =
        check("self", "always(fn(State { x: (a, b) }) { __state_0.x.0 == a })").unwrap_err();
    assert!(error.contains("__state_0"), "{error}");
}

fn with_declarations(declarations: &str) -> Result<Program, String> {
    let src = format!(
        "{declarations}
         struct State {{ x: Int }}
         impl State {{
            action init() -> State {{ State {{ x: 0 }} }}
            action next(self) -> State {{ self }}
         }}
         model m {{ init = State::init; next = State::next; }}"
    );
    load("m.spock", &src, None).map_err(|e| e.message)
}

#[test]
fn rational_new_calls_the_user_function_with_the_original_arguments() {
    use spock_ir::{BinOp, ExprKind};
    let p = with_declarations(
        "struct Rational { x: Int }
         impl Rational { fn new(a: Int, b: Int) -> Int { a } }
         fn same() -> Bool { Rational::new(1, 2) == Rational::new(2, 4) }",
    )
    .unwrap();
    let same = p.fns.iter().find(|f| f.name == "same").unwrap();
    let ExprKind::Binary(BinOp::Eq, left, right) = &same.body.kind else {
        panic!("expected equality")
    };
    for (operand, first) in [(left, 1), (right, 2)] {
        let ExprKind::Call(id, args) = &operand.kind else { panic!("{:?}", operand.kind) };
        assert_eq!(p.fns[id.index()].name, "Rational::new");
        assert_eq!(args[0].kind, ExprKind::Int(first));
    }
}

#[test]
fn associated_builtins_do_not_override_user_constructors() {
    for (ty, name) in [
        ("Rational", "from_int"),
        ("String", "from_chars"),
        ("Char", "from_code"),
        ("f8", "nan"),
        ("f16", "inf"),
        ("f32", "neg_inf"),
        ("f64", "from_bits"),
        ("f32", "from_int"),
    ] {
        let src = format!(
            "struct {ty} {{ x: Int }}
             impl {ty} {{ fn {name}() -> Int {{ 17 }} }}
             fn user() -> Int {{ {ty}::{name}() }}"
        );
        let p = with_declarations(&src).unwrap_or_else(|e| panic!("{ty}::{name}: {e}"));
        let user = p.fns.iter().find(|f| f.name == "user").unwrap();
        let spock_ir::ExprKind::Call(id, _) = user.body.kind else { panic!("{ty}::{name}") };
        assert_eq!(p.fns[id.index()].name, format!("{ty}::{name}"));
    }
}

#[test]
fn unshadowed_constructors_still_lower_as_builtins() {
    let p = with_declarations(
        "fn ratio() -> Rational { Rational::new(1, 2) }
         fn as_string() -> String { String::from_chars(['a']) }
         fn as_char() -> Option<Char> { Char::from_code(97) }
         fn infinity() -> f32 { f32::inf() }",
    )
    .unwrap();
    p.validate().unwrap();
}

#[test]
fn action_guards_have_one_policy_in_steps_and_let_initializers() {
    let guarded = "match self.x.0 {
        n if n == 0 => State { x: (1, 2) },
        n if n <= 1 => State { x: (2, 3) },
        n if 1 / n == 1 => State { x: (3, 4) },
        _ => self,
    }";
    for next in [format!("let result = {guarded}; result"), guarded.to_owned()] {
        let result = check(&next, "always(fn(s: State) { true })");
        if cfg!(feature = "experimental-action-guards") {
            result.unwrap().validate().unwrap();
            let bad = next.replace("n <= 1", "n + 1");
            assert_eq!(
                check(&bad, "always(fn(s: State) { true })").unwrap_err(),
                "expected `Bool`, found `Int`"
            );
        } else {
            assert_eq!(result.unwrap_err(), ACTION_GUARD);
        }
    }
}

#[test]
fn first_class_closure_temporaries_are_not_source_bindings() {
    let src = "fn user() -> Int { let f = fn(_: Int) -> Int { __arg_0 }; f(1) }";
    let error = with_declarations(src).unwrap_err();
    assert_eq!(error, "there's no __arg_0 here");
    with_declarations("fn user() -> Int { let f = fn(__arg_0: Int) -> Int { __arg_0 }; f(1) }")
        .unwrap();
}

/// `source` when its flag is on. Otherwise its refusal is checked, and there is nothing to run.
fn gated(source: &str, model: &str, admitted: bool, refusal: &str) -> Option<Program> {
    match load("m.spock", source, Some(model)) {
        Ok(program) if admitted => {
            program.validate().unwrap();
            Some(program)
        }
        Err(error) if !admitted => {
            assert_eq!(error.message, refusal);
            None
        }
        Ok(_) => panic!("loaded without its flag"),
        Err(error) => panic!("{}", error.message),
    }
}

const ARMS: &str = "match self.kind {
    Small(n) if n < 0 => State { ..self, arm: 1 },
    Small(n) if n == 0 => { require self.arm == 0; State { ..self, arm: 2 } }
    Big(n) if 10 / n == 1 => State { ..self, arm: 3 },
    Small(n) => State { ..self, arm: 10 + n },
    Big(n) if n > 5 => State { ..self, arm: 5 },
    _ => State { ..self, arm: 6 },
}";

/// The same choice without a guard on any arm.
const BRANCHES: &str = "match self.kind {
    Small(n) => if n < 0 { State { ..self, arm: 1 } } else {
        if n == 0 { require self.arm == 0; State { ..self, arm: 2 } } else {
            State { ..self, arm: 10 + n }
        }
    },
    Big(n) => if 10 / n == 1 { State { ..self, arm: 3 } } else {
        if n > 5 { State { ..self, arm: 5 } } else { State { ..self, arm: 6 } }
    },
}";

fn kinds(next: &str) -> String {
    format!(
        "type Kind = Small(Int) | Big(Int);
         struct State {{ kind: Kind, arm: Int }}
         impl State {{
             action init() -> State {{ State {{ kind: Small(0), arm: 0 }} }}
             action next(self) -> State {{ {next} }}
         }}
         model m {{ init = State::init; next = State::next; }}"
    )
}

#[test]
fn a_guarded_action_takes_the_first_arm_whose_guard_holds() {
    let small = |n| Value::Parts(0, vec![int(n)]);
    let big = |n| Value::Parts(1, vec![int(n)]);
    let guarded =
        gated(&kinds(ARMS), "m", cfg!(feature = "experimental-action-guards"), ACTION_GUARD);
    let ordinary = load("m.spock", &kinds(BRANCHES), Some("m")).unwrap();
    for (kind, arm, expected) in [
        (small(-1), 0, Ok(Some(1))),
        (small(0), 0, Ok(Some(2))),
        // The arm is taken and its `require` fails. No later arm is tried.
        (small(0), 1, Ok(None)),
        (small(3), 0, Ok(Some(13))),
        // Guards that are false fall through, past arms of the other constructor.
        (big(10), 0, Ok(Some(3))),
        (big(20), 0, Ok(Some(5))),
        (big(4), 0, Ok(Some(6))),
        // The guard itself divides by zero. The arms after it do not hide that.
        (big(0), 0, Err(Fault)),
    ] {
        let expected = expected
            .map(|to| to.map(|to| parts([kind.clone(), int(to)])).into_iter().collect::<Vec<_>>());
        for program in guarded.iter().chain([&ordinary]) {
            let state = parts([kind.clone(), int(arm)]);
            assert_eq!(successors(program, program.model.next, vec![state]), expected, "{kind:?}");
        }
    }
}

#[test]
fn a_guard_runs_only_after_the_arms_before_it() {
    let run = |arms: &str| {
        let source = kinds(&format!("let n = self.arm; match n {{ {arms} }}"));
        let admitted = cfg!(feature = "experimental-action-guards");
        gated(&source, "m", admitted, ACTION_GUARD).map(|program| {
            successors(
                &program,
                program.model.next,
                vec![parts([Value::Parts(0, vec![int(0)]), int(0)])],
            )
            .map(|states| states.iter().map(|s| part(s, 1).clone()).collect::<Vec<_>>())
        })
    };
    let zero = "k if k == 0 => State { ..self, arm: 1 },";
    let divides = "k if 1 / k == 1 => State { ..self, arm: 2 },";
    let rest = "_ => State { ..self, arm: 3 },";
    if let Some(found) = run(&format!("{zero} {divides} {rest}")) {
        assert_eq!(found, Ok(vec![int(1)]));
    }
    if let Some(found) = run(&format!("{divides} {zero} {rest}")) {
        assert_eq!(found, Err(Fault));
    }
}

#[test]
fn predicate_patterns_read_the_states_in_order_and_then_the_captures() {
    let digits = |pattern: &str, names: [&str; 5]| {
        let [a, b, c, d, k] = names;
        format!(
            "all k in 0..=9 {{ always(fn({pattern}) {{
                10000 * {a} + 1000 * {b} + 100 * {c} + 10 * {d} + {k} == 12345
            }}) }}"
        )
    };
    let patterns = digits("State { x: (a, b) }, State { x: (c, d) }", ["a", "b", "c", "d", "k"]);
    let mixed = digits("State { x: (a, b) }, t: State", ["a", "b", "t.x.0", "t.x.1", "k"]);
    let names = digits("s: State, t: State", ["s.x.0", "s.x.1", "t.x.0", "t.x.1", "k"]);
    for (property, pattern) in [(patterns, true), (mixed, true), (names, false)] {
        let result = check("self", &property);
        if pattern && !cfg!(feature = "experimental-predicate-patterns") {
            assert_eq!(result.unwrap_err(), PREDICATE_PATTERN);
            continue;
        }
        let program = result.unwrap();
        check_arity(&program, 2, 1);
        let Temporal::All(_, _, always) = &program.model.properties[0].formula else {
            panic!("expected all")
        };
        let Temporal::Always(step) = always.as_ref() else { panic!("expected always") };
        let Temporal::Step(id, _) = step.as_ref() else { panic!("expected a step") };
        let state = |a, b| parts([parts([int(a), int(b)])]);
        let holds = |s, t, k| call(&program, *id, vec![s, t, int(k)]).unwrap();
        assert_eq!(holds(state(1, 2), state(3, 4), 5), Value::Bool(true), "{property}");
        assert_eq!(holds(state(3, 4), state(1, 2), 5), Value::Bool(false), "{property}");
        assert_eq!(holds(state(2, 1), state(3, 4), 5), Value::Bool(false), "{property}");
        assert_eq!(holds(state(1, 2), state(3, 4), 4), Value::Bool(false), "{property}");
    }
}

#[test]
fn a_predicate_pattern_keeps_the_fault_of_its_body() {
    let property = "always(fn(State { x: (a, b) }) { 1 / a == b })";
    let result = check("self", property);
    if !cfg!(feature = "experimental-predicate-patterns") {
        assert_eq!(result.unwrap_err(), PREDICATE_PATTERN);
        return;
    }
    let program = result.unwrap();
    let Temporal::Always(inner) = &program.model.properties[0].formula else {
        panic!("expected always")
    };
    let Temporal::State(id, _) = inner.as_ref() else { panic!("expected a state predicate") };
    let at = |a, b| call(&program, *id, vec![parts([parts([int(a), int(b)])])]);
    assert_eq!(at(1, 1), Ok(Value::Bool(true)));
    assert_eq!(at(0, 1), Err(Fault));
}

/// The charges `model` of `examples/order_pipeline.spock` can reach, with its struct `let` and
/// with a `match` in its place.
fn order_charges(model: &str) -> Vec<Vec<i64>> {
    let source = include_str!("../../../examples/order_pipeline.spock");
    let ordinary = source
        .replace(
            "let Order { subtotal, discount } = self.order;",
            "match self.order { Order { subtotal, discount } =>",
        )
        .replace(
            "charged: subtotal - discount,\n        }",
            "charged: subtotal - discount,\n        }}",
        );
    assert_ne!(source, ordinary);
    let admitted = cfg!(feature = "experimental-struct-lets");
    let ordinary =
        load("m.spock", &ordinary, Some(model)).unwrap_or_else(|e| panic!("{}", e.message));
    let gated = gated(source, model, admitted, STRUCT_LET);
    let states: Vec<_> = [Some(ordinary), gated]
        .into_iter()
        .flatten()
        .map(|program| {
            let states = reachable(&program).unwrap();
            for state in &states {
                let held = call(&program, program.model.invariants[0], vec![state.clone()]);
                assert_eq!(held, Ok(Value::Bool(*part(state, 1) >= int(0))));
            }
            states
        })
        .collect();
    assert!(states.windows(2).all(|pair| pair[0] == pair[1]), "the two sources differ");
    states
        .iter()
        .map(|states| {
            let mut charges: Vec<_> = states
                .iter()
                .map(|s| match part(s, 1) {
                    Value::Int(n) => *n,
                    other => panic!("{other:?}"),
                })
                .collect();
            charges.sort_unstable();
            charges.dedup();
            charges
        })
        .collect()
}

#[test]
fn validated_orders_never_charge_below_zero() {
    for charges in order_charges("validated_orders") {
        assert_eq!(charges, [0, 1, 2, 3, 4, 5]);
    }
}

#[test]
fn an_unchecked_discount_charges_below_zero() {
    for charges in order_charges("unchecked_discount") {
        assert_eq!(charges, [-3, -2, -1, 0, 1, 2, 3, 4, 5]);
    }
}

#[test]
fn a_let_still_binds_only_what_every_value_matches() {
    for pattern in ["Some(a)", "Box { kind: Small(a) }", "Small(a)", "(Small(a), b)", "0"] {
        let error = with_declarations(&format!(
            "type Kind = Small(Int) | Big(Int);
             struct Box {{ kind: Kind }}
             fn user(k: Kind) -> Int {{ let {pattern} = {}; 0 }}",
            match pattern {
                "Some(a)" => "Some(k)",
                "Small(a)" => "k",
                "(Small(a), b)" => "(k, 0)",
                "0" => "0",
                _ => "Box { kind: k }",
            }
        ))
        .unwrap_err();
        let refutable = "a `let` binds a name or a tuple of names; use `match` for the rest";
        if pattern.starts_with("Box") && !cfg!(feature = "experimental-struct-lets") {
            assert_eq!(error, STRUCT_LET, "{pattern}");
        } else {
            assert_eq!(error, refutable, "{pattern}");
        }
    }
}
