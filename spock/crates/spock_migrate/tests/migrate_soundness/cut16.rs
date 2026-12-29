//! Cut 16 importer controls from joshvera/spock 99622e10.
//! A typecheck failure is a refusal, never a checked violation.

use spock_engine::{Ending, Options, Outcome, Value, check};
use spock_migrate::{MigrateOptions, migrate_str};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

// State counts alone cannot tell a checked invariant from one lost at import.
#[derive(Clone, Copy, Debug)]
enum Expected {
    Holds(u64, u64), // distinct, generated
    InitialViolation,
    FirstStepViolation,
    SwapViolation,
    InitialDeadlock,
    RecordViolation,
    RecordChoiceViolation, // two legal initial states before the bad successor
    Stutters { distinct: u64, ys: &'static [i64] },
    Refused(&'static str),
}

use Expected::{Holds, InitialViolation, Refused, Stutters};

fn assert_case(tla: &str, cfg: &str, expected: Expected) {
    for optimize in [true, false] {
        let options = MigrateOptions { optimize, ..Default::default() };
        let result = migrate_str(tla, Some(cfg), &options)
            .unwrap_or_else(|e| panic!("optimize={optimize}: {e}\n{tla}"));
        let context =
            format!("optimize={optimize}, expected {expected:?}\n{tla}\n{cfg}\n{}", result.code);
        let loaded = spock_types::load("cut16.spock", &result.code, None);
        if let Refused(reason) = expected {
            assert!(
                result.typecheck_errors.iter().any(|e| e.contains(reason)),
                "{context}\n{:?}",
                result.typecheck_errors
            );
            assert!(loaded.is_err(), "{context}");
            continue;
        }
        assert!(result.typecheck_errors.is_empty(), "{context}\n{:?}", result.typecheck_errors);
        let program = loaded.unwrap_or_else(|e| panic!("{context}\n{e:?}"));
        assert_eq!(
            program.model.invariants.len(),
            cfg.lines().filter(|line| line.starts_with("INVARIANT ")).count(),
            "{context}"
        );
        assert_eq!(
            program.model.properties.len(),
            cfg.lines().filter(|line| line.starts_with("PROPERTY ")).count(),
            "{context}"
        );
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        assert!(report.unchecked.is_empty(), "{context}\n{:?}", report.unchecked);
        let counts = (report.distinct, report.generated);
        let matches = match (expected, &report.outcome) {
            (Holds(d, g), Outcome::Ok) => counts == (d, g),
            (InitialViolation, Outcome::InvariantViolated { name, trace }) => {
                name == "State::inv"
                    && counts == (1, 1)
                    && trace.len() == 1
                    && trace[0].action.is_none()
            }
            (Expected::FirstStepViolation, Outcome::InvariantViolated { name, trace }) => {
                name == "State::inv"
                    && counts == (2, 2)
                    && trace.len() == 2
                    && trace[0].fields == [Value::Int(0)]
                    && trace[1].fields == [Value::Int(1)]
            }
            (
                Expected::RecordViolation | Expected::RecordChoiceViolation,
                Outcome::InvariantViolated { name, trace },
            ) => {
                let states =
                    if matches!(expected, Expected::RecordChoiceViolation) { 3 } else { 2 };
                name == "State::inv"
                    && counts == (states, states)
                    && trace.len() == 2
                    && trace[0].fields != trace[1].fields
            }
            (Expected::InitialDeadlock, Outcome::Deadlock { trace }) => {
                counts == (1, 1) && trace.len() == 1 && trace[0].action.is_none()
            }
            (Expected::SwapViolation, Outcome::InvariantViolated { name, trace }) => {
                name == "State::inv"
                    && counts == (2, 2)
                    && trace.len() == 2
                    && matches!((&trace[0].fields[..], &trace[1].fields[..]),
                        ([x, y], [next_x, next_y]) if x != y && next_x == y && next_y == x)
            }
            (
                Stutters { distinct, ys },
                Outcome::TemporalViolated { name, trace, ending: Ending::Stutters },
            ) => {
                name == "State::live"
                    && report.distinct == distinct
                    && trace.len() == ys.len()
                    && trace
                        .iter()
                        .zip(ys)
                        .all(|(state, &y)| state.fields == [Value::Int(0), Value::Int(y)])
            }
            _ => false,
        };
        assert!(matches, "{context}\n{report:?}");
    }
}

const LENGTHS: &str = r"---- MODULE Lengths ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x = 0 \/ (PRED)
====";

#[test]
fn len_accepts_string_variables_and_fields() {
    let module = r#"---- MODULE Text ----
EXTENDS Naturals, Sequences
VARIABLES s, r
Init == s = "abc" /\ r = [msg |-> "hello"]
Next == UNCHANGED <<s, r>>
Inv == Len(s) = 3 /\ Len(r.msg) = 5
===="#;
    assert_case(module, &format!("{CFG}CHECK_DEADLOCK FALSE\n"), Holds(1, 2));
}

#[test]
fn len_accepts_string_expressions() {
    let module = LENGTHS.replace("Init ==", "S == \"abc\"\nInit ==");
    for pred in [
        r#"LET s == "abc" IN Len(s) = 3"#,
        r#"Len(LET a == "a" b == a \o "bc" IN b) = 3"#,
        r#"Len(IF x = 0 THEN "ab" ELSE "cd") = 2"#,
        r#"Len(CASE x = 0 -> "ab" [] OTHER -> "cd") = 2"#,
        r#"Len("a" \o "bc") = 3"#,
        "Len(S) = 3",
    ] {
        assert_case(&module.replace("PRED", pred), CFG, Holds(2, 3));
    }
}

#[test]
fn len_rejects_a_string_mixed_with_another_collection() {
    for other in [r"[i \in {1,3} |-> i]", "<<1,2>>"] {
        let pred = format!(r#"Len(IF x = 0 THEN "ab" ELSE {other}) = 2"#);
        assert_case(&LENGTHS.replace("PRED", &pred), CFG, Refused("expected `String`, found"));
    }
}

#[test]
fn len_keeps_the_declared_function_domain() {
    // Updating f would retain key 3, or insert it when the key is outside D.
    for (keys, domain, key) in [("{1,3}", "1..1", 1), ("{1,3}", "{1}", 1), ("{1}", "{1}", 3)] {
        let pred = format!(
            r"LET f == [i \in {keys} |-> i] IN Len([i \in {domain} |-> IF i = {key} THEN 9 ELSE f[i]]) = 2"
        );
        assert_case(&LENGTHS.replace("PRED", &pred), CFG, Expected::FirstStepViolation);
    }
}

#[test]
fn map_size_cannot_answer_len_or_cardinality() {
    // The second state demands the expression. A sparse function is
    // neither a 1-based sequence nor a set.
    for (op, reason) in
        [("Len", "found an empty sequence"), ("Cardinality", "doesn't apply to a `Map")]
    {
        let alias = format!(r"LET z == [i \in {{1,3}} |-> i] IN {op}(z) = 2");
        assert_case(&LENGTHS.replace("PRED", &alias), CFG, Refused(reason));
        for operand in [
            r"[i \in {1,3} |-> i]",
            r"LET a == [i \in {1,3} |-> 0] b == a IN b",
            r"IF x = 0 THEN [i \in 1..2 |-> 0] ELSE [i \in {1,3} |-> 0]",
            r"IF x = 1 THEN [i \in {1,3} |-> i] ELSE [i \in {1,2} |-> i]",
            r"CASE x = 1 -> [i \in {1,3} |-> i] [] OTHER -> [i \in {1,2} |-> i]",
            r"CHOOSE z \in {[i \in {1,3} |-> i]} : TRUE",
            r"[j \in {1} |-> [i \in {1,3} |-> i]][1]",
        ] {
            let pred = format!("{op}({operand}) = 2");
            assert_case(&LENGTHS.replace("PRED", &pred), CFG, Refused(reason));
        }
    }
}

#[test]
fn a_one_based_function_is_still_not_a_set() {
    let tla = LENGTHS.replace("PRED", r"LET s == [i \in 1..2 |-> i] IN Cardinality(s) = 2");
    assert_case(&tla, CFG, Refused("doesn't apply to a `Map"));
}

#[test]
fn an_action_cannot_use_a_sparse_length_through_an_alias() {
    let used = LENGTHS.replace("PRED", "TRUE").replace(
        "Next == x' = 1 - x",
        r"Next == LET z == [i \in {1,3} |-> i] n == Len(z) IN x' = n",
    );
    assert_case(&used, CFG, Refused("found an empty sequence"));
}

#[test]
fn tlc_eval_is_unresolved_before_a_size_can_be_checked() {
    for op in ["Len", "Cardinality"] {
        let pred = format!(r"{op}(TLCEval([i \in {{1,3}} |-> i])) = 2");
        assert_case(&LENGTHS.replace("PRED", &pred), CFG, Refused("no function tlc_eval"));
    }
}

#[test]
fn valid_sequences_sets_and_an_unused_length_still_check() {
    for pred in [
        r"LET z == [i \in 1..2 |-> i] IN Len(z) = 2",
        r"LET z == {1,3} IN Cardinality(z) = 2",
        r"Len([i \in {1,2} |-> i]) = 2",
        r"LET a == [i \in {2,1,2} |-> i] b == a IN Len(b) = 2 /\ b[2] = 2",
        r"Len(IF x = 1 THEN [i \in 1..2 |-> i] ELSE [i \in {2,1} |-> i]) = 2",
        r"Len(CASE x = 1 -> [i \in 1..2 |-> i] [] OTHER -> [i \in {1,2} |-> i]) = 2",
        r"Len(LET a == [i \in 1..2 |-> i] b == a IN b) = 2",
        r"Len(CHOOSE z \in {[i \in {1,2} |-> i]} : TRUE) = 2",
        r"Len([j \in {1} |-> [i \in 1..2 |-> i]][1]) = 2",
        r"Cardinality(IF x = 1 THEN {1,3} ELSE {1,2}) = 2",
        "Len(<<>>) = 0",
        "Cardinality({}) = 0",
        "Len(<<1,2>>) = 2",
        "Cardinality({1,3}) = 2",
    ] {
        assert_case(&LENGTHS.replace("PRED", pred), CFG, Holds(2, 3));
    }
    let unused = LENGTHS
        .replace("PRED", "TRUE")
        .replace("Next == ", r"Next == LET z == Len([i \in {1,3} |-> i]) IN ");
    assert_case(&unused, CFG, Holds(2, 3));
}

const SENTINELS: &str = r"---- MODULE Sentinels ----
EXTENDS FiniteSets, Integers
CONSTANTS Vals, None, NoValue
VARIABLES x, y
Init == x = None /\ y = NoValue
Next == UNCHANGED <<x,y>>
TypeOK == x \in Vals \cup {None, NoValue} /\ y \in Vals \cup {None, NoValue}
Inv == PRED
====";
const SENTINEL_CFG: &str = "CONSTANTS Vals = {a,b}\nNoValue = NoValue\nNone = None\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

#[test]
fn distinct_sentinels_reject_equality_and_cross_membership() {
    for pred in [
        "x = y",
        r"x \in {y}",
        r"y \in {x}",
        r"x \in Vals \cup {NoValue}",
        r"y \in Vals \cup {None}",
        r"x \notin Vals \cup {None}",
        r"y \notin Vals \cup {NoValue}",
    ] {
        assert_case(&SENTINELS.replace("PRED", pred), SENTINEL_CFG, InitialViolation);
    }
    let split = SENTINELS
        .replacen("{None, NoValue}", "{None}", 1)
        .replace("{None, NoValue}", "{NoValue}")
        .replace("PRED", "x = y");
    assert_case(&split, SENTINEL_CFG, InitialViolation);
}

#[test]
fn distinct_sentinels_preserve_cardinality_and_membership() {
    for pred in [
        "x # y",
        "Cardinality({x,y}) = 2",
        r"Cardinality(Vals \cup {None, NoValue}) = 4",
        r"x \in Vals \cup {None}",
        r"y \in Vals \cup {NoValue}",
        r"x \notin Vals \cup {NoValue}",
        r"y \notin Vals \cup {None}",
        r"x \notin {y} /\ y \notin {x}",
    ] {
        assert_case(&SENTINELS.replace("PRED", pred), SENTINEL_CFG, Holds(1, 2));
    }
}

#[test]
fn swapping_distinct_sentinels_violates_the_invariant() {
    let swap =
        SENTINELS.replace("UNCHANGED <<x,y>>", r"x' = y /\ y' = x").replace("PRED", "x = None");
    assert_case(&swap, SENTINEL_CFG, Expected::SwapViolation);
}

#[test]
fn distinct_sentinels_keep_case_sensitive_model_values() {
    let model = SENTINELS
        .replace("NoValue", "NONE")
        .replace("PRED", r"x # y /\ y \notin Vals /\ Cardinality(Vals \cup {x,y}) = 4");
    let cfg = SENTINEL_CFG.replace("NoValue", "NONE").replace("{a,b}", "{mv_NONE,none_atom}");
    assert_case(&model, &cfg, Holds(1, 2));
}

#[test]
fn distinct_sentinels_do_not_enlarge_the_original_set() {
    let model = SENTINELS
        .replace("x = None", r"x \in {NoValue, None} \cup Vals")
        .replace("PRED", r"Cardinality(Vals) = 2 /\ (x \in Vals <=> x # None /\ x # y)");
    assert_case(&model, SENTINEL_CFG, Holds(4, 8));
}

#[test]
fn distinct_sentinels_in_separate_domains() {
    let model = SENTINELS.replace("CONSTANTS Vals", "CONSTANTS Vals, Nodes").replace(
        r"Vals \cup {None, NoValue} /\ y \in Vals \cup {None, NoValue}",
        r"Vals \cup {None} /\ y \in Nodes \cup {NoValue}",
    );
    let cfg = SENTINEL_CFG.replace("Vals =", "Nodes = {c,d}\nVals =");
    assert_case(&model.replace("PRED", "x = y"), &cfg, InitialViolation);
    let pred =
        r"Cardinality({x,y}) = 2 /\ x \notin Nodes \cup {NoValue} /\ y \notin Vals \cup {None}";
    assert_case(&model.replace("PRED", pred), &cfg, Holds(1, 2));
    let swap = model.replace("UNCHANGED <<x,y>>", r"x' = y /\ y' = x").replace("PRED", "x = None");
    assert_case(&swap, &cfg, Expected::SwapViolation);
}

#[test]
fn distinct_sentinels_in_enum_unions() {
    let model = SENTINELS.replace("PRED", r"x # y /\ x \notin {y} /\ Cardinality({x,y}) = 2");
    assert_case(&model, &SENTINEL_CFG.replace("{a,b}", r#"{"a","b"}"#), Holds(1, 2));
}

#[test]
fn distinct_sentinels_with_an_alias() {
    let model = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, Empty")
        .replace("PRED", r"x = Empty /\ Cardinality({x, y, Empty}) = 2");
    let cfg = SENTINEL_CFG.replace("Vals =", "Empty = None\nVals =");
    assert_case(&model, &cfg, Holds(1, 2));
    assert_case(&model.replace("None", "NIL"), &cfg.replace("None", "NIL"), Holds(1, 2));
}

#[test]
fn promoted_sentinels_do_not_shadow_domain_atoms() {
    let cfg = SENTINEL_CFG.replace("{a,b}", "{NONE,b}");
    for (pred, expected) in [
        (r"x \in Vals", InitialViolation),
        (r"x \notin Vals", Holds(1, 2)),
        (r"Cardinality(Vals \cup {None, NoValue}) = 4", Holds(1, 2)),
        (r"Cardinality(Vals \cup {None, NoValue}) = 3", InitialViolation),
        ("x # y", Holds(1, 2)),
    ] {
        assert_case(&SENTINELS.replace("PRED", pred), &cfg, expected);
    }
    let from_domain = SENTINELS
        .replace(r"x = None /\ y = NoValue", r"x \in Vals /\ y = None")
        .replace("PRED", "x # y");
    assert_case(&from_domain, &cfg, Holds(2, 4));
}

#[test]
fn promoted_constants_reserve_normalized_and_suffixed_atom_names() {
    let model = SENTINELS.replace("PRED", r"y \in Vals");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{NO_VALUE,b}");
    assert_case(&model, &cfg, InitialViolation);

    let alias = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, Empty")
        .replace("x = None", "x = Empty")
        .replace("PRED", r"x \in Vals");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{EMPTY,b}\nEmpty = None");
    assert_case(&alias, &cfg, InitialViolation);

    let model = SENTINELS.replace("NoValue", "NONE").replace("PRED", r"x \in Vals \/ y \in Vals");
    let cfg = SENTINEL_CFG.replace("NoValue", "NONE").replace("{a,b}", "{NONE_,b}");
    assert_case(&model, &cfg, InitialViolation);
}

#[test]
fn promoted_bare_model_value_does_not_shadow_a_domain_atom() {
    let model = SENTINELS
        .replace("None, NoValue", "Other")
        .replace("x = None", "x = Other")
        .replace("y = NoValue", "y = Other")
        .replace("PRED", r"x \in Vals");
    let cfg = format!("CONSTANTS Vals = {{OTHER,b}}\nOther = other\n{CFG}CHECK_DEADLOCK FALSE\n");
    assert_case(&model, &cfg, InitialViolation);
}

#[test]
fn promoted_domains_keep_distinguished_elements() {
    let model = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, First")
        .replace("PRED", r"First \in Vals /\ x # First /\ y # First /\ x # y");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{a,b}\nFirst = a");
    assert_case(&model, &cfg, Holds(1, 2));

    let overridden = model.replace("VARIABLES", "CONSTANTS a, b\nMCVals == {a,b}\nVARIABLES");
    let cfg = cfg.replace("Vals = {a,b}", "a = a\nb = b\nVals <- MCVals");
    assert_case(&overridden, &cfg, Holds(1, 2));
}

#[test]
fn promoted_domain_can_already_contain_a_sentinel() {
    let model = SENTINELS.replace(
        "PRED",
        r"x \in Vals /\ y \notin Vals /\ x # y /\ Cardinality(Vals \cup {None, NoValue}) = 3",
    );
    assert_case(&model, &SENTINEL_CFG.replace("{a,b}", "{a,None}"), Holds(1, 2));
}

fn assert_one_and_two_sentinels(model: &str, cfg: &str, expected: Expected) {
    let single = model.replace(", NoValue", "").replace("y = NoValue", "y = None");
    assert_case(&single, &cfg.replace("NoValue = NoValue\n", ""), expected);
    assert_case(model, cfg, expected);
}

#[test]
fn sentinel_domain_map_override_uses_the_renamed_constant() {
    let model = SENTINELS
        .replace("Integers", "Integers, TLC")
        .replace("CONSTANTS Vals", "CONSTANTS Vals, First, M")
        .replace("VARIABLES", "MCM == (First :> 1) @@ (a :> 2) @@ (b :> 3)\nVARIABLES");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{FIRST,a,b}\nFirst = a\nM <- MCM");
    // First and a are equal. @@ keeps the left binding for that key.
    assert_one_and_two_sentinels(&model.replace("PRED", "M[First] = 2"), &cfg, InitialViolation);
    assert_one_and_two_sentinels(&model.replace("PRED", "M[First] = 1"), &cfg, Holds(1, 2));
}

#[test]
fn sentinel_domain_late_typed_override_cannot_shadow_an_atom() {
    let model = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, MyNone")
        .replace("VARIABLES", "MCMyNone == IF TRUE THEN b ELSE b\nVARIABLES");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{MY_NONE,b}\nMyNone <- MCMyNone");
    for (size, expected) in [(1, InitialViolation), (2, Holds(1, 2))] {
        let pred = format!(r"Cardinality(Vals) = {size} /\ MyNone \in Vals");
        assert_one_and_two_sentinels(&model.replace("PRED", &pred), &cfg, expected);
    }
}

#[test]
fn sentinel_domain_integer_constant_cannot_shadow_an_atom() {
    let model = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, K")
        .replace("PRED", r"Cardinality(Vals) = 2 /\ K = 5");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{K,b}\nK = 5");
    assert_one_and_two_sentinels(&model, &cfg, Holds(1, 2));
}

#[test]
fn sentinel_domain_string_constant_cannot_shadow_an_atom() {
    let model = SENTINELS
        .replace("x = None", r#"x = "none""#)
        .replacen("{None, NoValue}", r#"{None, NoValue} \cup {"none"}"#, 1)
        .replace("PRED", r"x \in Vals");
    assert_case(&model, &SENTINEL_CFG.replace("{a,b}", "{NONE,b}"), InitialViolation);
}

#[test]
fn sentinel_domain_renamed_atom_preserves_cardinality() {
    let cfg = SENTINEL_CFG.replace("{a,b}", "{a,None,none_atom}");
    for (size, expected) in [(2, InitialViolation), (3, Holds(1, 2))] {
        let pred = format!("Cardinality(Vals) = {size}");
        assert_case(&SENTINELS.replace("PRED", &pred), &cfg, expected);
    }
}

#[test]
fn sentinel_domain_record_fields_follow_promotion() {
    for (name, value, pred) in [
        ("R", "[v |-> a, n |-> 1]", r"R.v \in Vals /\ R.n = 1"),
        (
            "RS",
            "{[v |-> a, n |-> 1]}",
            r"Cardinality(RS) = 1 /\ \A r \in RS : r.v \in Vals /\ r.n = 1",
        ),
    ] {
        let model = SENTINELS
            .replace("CONSTANTS Vals", &format!("CONSTANTS Vals, {name}"))
            .replace("VARIABLES", &format!("MC{name} == {value}\nVARIABLES"))
            .replace("PRED", pred);
        let cfg = SENTINEL_CFG.replace("{a,b}", &format!("{{a,b}}\n{name} <- MC{name}"));
        assert_one_and_two_sentinels(&model, &cfg, Holds(1, 2));
    }
}

#[test]
fn sentinel_domain_keyword_atoms_survive_promotion() {
    let model = SENTINELS.replace("PRED", r"Cardinality(Vals) = 2 /\ x \notin Vals");
    for keyword in ["any", "all"] {
        let cfg = SENTINEL_CFG.replace("{a,b}", &format!("{{{keyword},b}}"));
        assert_one_and_two_sentinels(&model, &cfg, Holds(1, 2));
    }
}

#[test]
fn sentinel_binding_overrides_refer_to_the_configured_atom() {
    let model = SENTINELS
        .replace("Integers", "Integers, TLC")
        .replace("CONSTANTS Vals", "CONSTANTS Vals, Leader, M, S")
        .replace("VARIABLES", "MCM == (P1 :> 1) @@ (b :> 2)\nMCS == {P1}\nVARIABLES");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{P1,b}\nLeader = P1\nM <- MCM\nS <- MCS");
    for (pred, expected) in [
        (r"M[Leader] = 1 /\ Leader \in S", Holds(1, 2)),
        (r"M[Leader] = 2 \/ Leader \notin S", InitialViolation),
    ] {
        assert_one_and_two_sentinels(&model.replace("PRED", pred), &cfg, expected);
    }
}

#[test]
fn sentinel_binding_range_bounds_refer_to_the_integer() {
    for (domain, decl) in [("Ballot", ", Ballot"), ("Nat", "")] {
        let model = SENTINELS
            .replace("CONSTANTS Vals", &format!("CONSTANTS Vals, K{decl}"))
            .replace("VARIABLES", &format!("MCK == 5\nMC{domain} == 0..K\nVARIABLES"));
        for binding in ["K = 5", "K <- MCK"] {
            let cfg = SENTINEL_CFG
                .replace("{a,b}", &format!("{{K,b}}\n{binding}\n{domain} <- MC{domain}"));
            let pred = format!(r"5 \in {domain} /\ 6 \notin {domain} /\ Cardinality(Vals) = 2");
            assert_one_and_two_sentinels(&model.replace("PRED", &pred), &cfg, Holds(1, 2));
        }
    }
}

#[test]
fn sentinel_binding_chained_maps_keep_the_left_binding() {
    let cfg =
        SENTINEL_CFG.replace("{a,b}", "{FIRST,a,b}\nFirst = a\nSecond = b\nM <- MCM\nM2 <- MCM2");
    for (expr, left, right) in [("(b :> 9) @@ M", 9, 2), ("M @@ (b :> 9)", 2, 9)] {
        let model = SENTINELS
            .replace("Integers", "Integers, TLC")
            .replace("CONSTANTS Vals", "CONSTANTS Vals, First, Second, M, M2")
            .replace(
                "VARIABLES",
                &format!("MCM == (First :> 1) @@ (b :> 2)\nMCM2 == {expr}\nVARIABLES"),
            );
        for (value, expected) in [(left, Holds(1, 2)), (right, InitialViolation)] {
            let pred = format!("M2[Second] = {value}");
            assert_one_and_two_sentinels(&model.replace("PRED", &pred), &cfg, expected);
        }
    }
}

#[test]
fn sentinel_binding_record_maps_keep_the_left_binding() {
    let model = SENTINELS
        .replace("Integers", "Integers, TLC")
        .replace("CONSTANTS Vals", "CONSTANTS Vals, First, M")
        .replace(
            "VARIABLES",
            "MCM == (First :> [v |-> a, n |-> 1]) @@ (a :> [v |-> b, n |-> 2])\nVARIABLES",
        );
    let cfg = SENTINEL_CFG.replace("{a,b}", "{FIRST,a,b}\nFirst = a\nM <- MCM");
    for (pred, expected) in [("M[First].n = 1", Holds(1, 2)), ("M[First].n = 2", InitialViolation)]
    {
        assert_one_and_two_sentinels(&model.replace("PRED", pred), &cfg, expected);
    }
}

#[test]
fn sentinel_binding_reserves_bare_values_before_renaming() {
    let model = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, Other")
        .replace("y = NoValue", "y = Other")
        .replace("{None, NoValue}", "{None, NoValue, Other}");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{a,None}\nOther = none_atom");
    for (pred, expected) in [
        ("x = y", InitialViolation),
        (r"y \in Vals", InitialViolation),
        (r"Cardinality(Vals \cup {None, NoValue, Other}) = 3", InitialViolation),
        (r"Cardinality(Vals \cup {None, NoValue, Other}) = 4", Holds(1, 2)),
    ] {
        assert_case(&model.replace("PRED", pred), &cfg, expected);
    }
}

#[test]
fn sentinel_binding_escaped_keyword_is_distinct_from_its_neighbor() {
    let cfg = SENTINEL_CFG.replace("{a,b}", "{any,any_v}");
    for (size, expected) in [(1, InitialViolation), (2, Holds(1, 2))] {
        let pred = format!("Cardinality(Vals) = {size}");
        assert_one_and_two_sentinels(&SENTINELS.replace("PRED", &pred), &cfg, expected);
    }
}

#[test]
fn sentinel_binding_preserves_one_value_across_merged_domains() {
    let model = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, Nodes")
        .replace("PRED", r"x \in Vals /\ x \in Nodes");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{a,None}\nNodes = {None,c}");
    assert_case(&model, &cfg, Holds(1, 2));
}

#[test]
fn sentinel_binding_refuses_conflicting_assignments() {
    let cfg = SENTINEL_CFG.replace("None = None", "None = None\nNone = NoValue");
    assert_case(&SENTINELS.replace("PRED", "x = y"), &cfg, Refused("ambiguous model value for"));
}

#[test]
fn sentinel_binding_nested_sets_use_the_same_atom_names() {
    let model = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, Leader, Q")
        .replace("PRED", r"Vals \in Q /\ Leader \in Vals /\ Cardinality(Vals) = 2");
    for (leader, other) in [("P1", "p1_atom"), ("any", "any_v")] {
        let values = format!("{{{leader},{other}}}");
        let cfg = SENTINEL_CFG
            .replace("{a,b}", &format!("{values}\nLeader = {leader}\nQ = {{{values}}}"));
        assert_one_and_two_sentinels(&model, &cfg, Holds(1, 2));
    }
}

#[test]
fn sentinel_alias_keeps_a_constant_named_like_the_sentinel() {
    let model = r"---- MODULE SentinelAlias ----
EXTENDS FiniteSets
CONSTANTS Vals, none, Alias, NONE
MCAlias == none
VARIABLE x
Init == x = NONE
Next == UNCHANGED x
TypeOK == x \in Vals \cup {NONE}
Inv == Alias = none
====";
    let cfg = format!(
        "CONSTANTS Vals = {{a,b}}\nnone = a\nAlias <- MCAlias\nNONE = NONE\n{CFG}CHECK_DEADLOCK FALSE\n"
    );
    assert_case(model, &cfg, Holds(1, 2));
}

#[test]
fn sentinel_alias_keeps_a_constant_named_like_an_unused_model_value() {
    let model = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, Foo, Alias, Unused")
        .replace("VARIABLES", "MCAlias == Foo\nVARIABLES")
        .replace("PRED", "Alias = Foo");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{a,b}\nFoo = a\nAlias <- MCAlias\nUnused = FOO");
    assert_one_and_two_sentinels(&model, &cfg, Holds(1, 2));
}

#[test]
fn an_unused_declaration_does_not_prevent_a_single_absence() {
    let tla = SENTINELS
        .replace("x = None", r"x \in Vals \cup {NoValue}")
        .replace("{None, NoValue}", "{NoValue}")
        .replace("PRED", r"x # y \/ x = NoValue");
    assert_case(&tla, SENTINEL_CFG, Holds(3, 6));
}

const LIVE_CFG: &str = "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
const CYCLE: &str = r"y' = (y + 1) % 3 /\ UNCHANGED x";
const STUTTER: &str = r"A \/ UNCHANGED vars";

fn property(a: &str, next: &str, live: &str, expected: Expected) {
    let tla = format!(
        r"---- MODULE T ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
A == {a}
T == x' = 1 - x /\ UNCHANGED y
B(i) == y < i /\ y' = i /\ UNCHANGED x
Next == {next}
Abs == [][Next]_vars /\ WF_x(A)
Spec == Init /\ [][Next]_vars
Live == {live}
===="
    );
    assert_case(&tla, LIVE_CFG, expected);
}

#[test]
fn property_fairness_requires_a_change_to_the_subscript() {
    // A never changes x. Stuttering forever at (0, 0) satisfies WF_x(A)
    // and violates the eventuality. The two bare fairness checks should hold.
    let violation = Stutters { distinct: 3, ys: &[0] };
    property(CYCLE, STUTTER, "WF_x(A) => <>(y = 1)", violation);
    property(CYCLE, "A", "WF_x(Next) => <>(y = 1)", violation);
    property(CYCLE, STUTTER, "WF_x(A)", Holds(3, 7));
    property(CYCLE, r"A \/ T", "Abs", Holds(6, 13));
}

#[test]
fn fairness_over_the_changing_pair_requires_progress() {
    property(CYCLE, STUTTER, "WF_vars(A) => <>(y = 1)", Holds(3, 7));
}

#[test]
fn property_fairness_checks_disabled_and_bound_actions() {
    // Each implication has a counterexample. In the first two, A can be
    // disabled. In the last, B(i) never changes the fairness subscript x.
    property(
        r"y' = y + 1 /\ y' < 3 /\ UNCHANGED x",
        r"A \/ T",
        "SF_vars(A) => []<>(y = 1)",
        Stutters { distinct: 6, ys: &[0, 1, 2] },
    );
    property(
        r"y' \in {w \in {0, 1, 2} : w > y} /\ x' = x",
        r"A \/ T",
        "WF_vars(A) => <>(y = 1)",
        Stutters { distinct: 6, ys: &[0, 2] },
    );
    property(
        CYCLE,
        r"A \/ T \/ B(1)",
        r"\A i \in {1, 2} : (WF_x(B(i)) => <>(y = i))",
        Stutters { distinct: 6, ys: &[0] },
    );
}

#[test]
fn quantified_fairness_requires_progress_but_can_skip_one() {
    let next = r"T \/ B(1) \/ B(2)";
    property(CYCLE, next, r"(\A i \in {1, 2} : SF_vars(B(i))) => <>(y > 0)", Holds(6, 13));
    property(
        CYCLE,
        next,
        r"(\A i \in {1, 2} : SF_vars(B(i))) => <>(y = 1)",
        Stutters { distinct: 6, ys: &[0, 2] },
    );
}

#[test]
fn partial_property_fairness_is_refused() {
    property(
        "x' = 1 - x",
        r"(A /\ y' = y) \/ (A /\ y' = 1 - y)",
        "WF_(x + y)(A) => <>(x = 1)",
        Refused("property fairness with a partial action"),
    );
}

const RECORD: &str = r#"
---- MODULE T ----
EXTENDS Integers
Workers == {"w1", "w2"}
Mk(w) == [type |-> "a", o |-> w]
Locks == [type : {"a"}, o : Workers]
Msg == Locks \cup [type : {"b"}, n : {0, 1}]
VARIABLE owner
Init == owner = {init}
Next == owner' = owner
Inv == {inv}
====
"#;

fn record(init: &str, inv: &str, expected: Expected) {
    let tla = RECORD.replace("{init}", init).replace("{inv}", inv);
    assert_case(&tla, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n", expected);
}

const VALID: &str = r#""w1""#;
const INVALID: &str = r#""none""#;
const INLINE_MSG: &str = r#"[type |-> "a", o |-> owner] \in Msg"#;

#[test]
fn configured_string_domains_check_each_record_field() {
    let cfg = format!("CONSTANT Workers = {{\"w1\", \"w2\"}}\n{CFG}");
    let model = RECORD.replace(r#"Workers == {"w1", "w2"}"#, "CONSTANT Workers");
    for inv in [INLINE_MSG, r"Mk(owner) \in Msg", r"[held |-> {owner}] \in [held : SUBSET Workers]"]
    {
        let tla = model.replace("{inv}", inv);
        assert_case(&tla.replace("{init}", VALID), &cfg, Holds(1, 2));
        assert_case(&tla.replace("{init}", INVALID), &cfg, InitialViolation);
    }
    let empty = model
        .replace("{inv}", r"[held |-> {}] \in [held : SUBSET Workers]")
        .replace("{init}", INVALID);
    assert_case(&empty, &cfg, Holds(1, 2));
    let step = model
        .replace("{inv}", INLINE_MSG)
        .replace("{init}", VALID)
        .replace("owner' = owner", r#"owner' = "none""#);
    assert_case(&step, &cfg, Expected::RecordViolation);
}

#[test]
fn configured_string_values_replace_the_declared_record_domain() {
    let tla = RECORD.replace("{inv}", INLINE_MSG).replace("{init}", r#""w2""#);
    assert_case(&tla, &format!("CONSTANT Workers = {{\"w1\"}}\n{CFG}"), InitialViolation);
    let singleton = tla.replace(r#"Workers == {"w1", "w2"}"#, "CONSTANT W1\nWorkers == {W1}");
    let cfg = format!("CONSTANT W1 = \"w1\"\n{CFG}");
    assert_case(&singleton, &cfg, InitialViolation);
    assert_case(&singleton.replace(r#""w2""#, VALID), &cfg, Holds(1, 2));
}

const POOL_MODEL: &str = r#"---- MODULE BoundDomain ----
EXTENDS Integers
CONSTANT Pool
VARIABLE owner
Init == owner = "w1"
Next == owner' = "none"
{property}
===="#;

const POOL_CFG: &str = r#"CONSTANT Pool = {"w1", "w2"}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
"#;

#[test]
fn declared_string_domains_survive_record_field_bindings() {
    // The enum must be able to store "none" without adding it to Pool.
    let member = r#"[type |-> "a", o |-> owner] \in ([type : {"a"}, o : W] \cup [type : {"b"}, n : {0, 1}])"#;
    let local = POOL_MODEL.replace("{property}", &format!("Inv == LET W == Pool IN {member}"));
    let declared = local.replace("CONSTANT Pool", r#"Pool == {"w1", "w2"}"#);
    let parameter =
        POOL_MODEL.replace("{property}", &format!("Check(W) == {member}\nInv == Check(Pool)"));
    let stored = POOL_MODEL
        .replace("{property}", &format!("Inv == {member}"))
        .replace("o : W", "o : allowed")
        .replace("VARIABLE owner", "VARIABLES owner, allowed")
        .replace(r#"owner = "w1""#, r#"owner = "w1" /\ allowed = Pool"#)
        .replace(r#"owner' = "none""#, r#"owner' = "none" /\ allowed' = allowed"#);
    let quantified =
        POOL_MODEL.replace("{property}", &format!(r"Inv == \E W \in {{Pool}} : {member}"));
    for (tla, cfg) in [
        (declared, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
        (local, POOL_CFG),
        (parameter, POOL_CFG),
        (stored, POOL_CFG),
        (quantified, POOL_CFG),
    ] {
        assert_case(&tla, cfg, Expected::RecordViolation);
        assert_case(&tla.replace(r#""none""#, r#""w2""#), cfg, Holds(2, 3));
    }
}

const MESSAGES: &str = r#"Msg == [type : {"a"}, o : Pool] \cup [type : {"b"}, n : {0, 1}]"#;

#[test]
fn record_sets_as_values_keep_declared_field_domains() {
    for property in [
        r#"Inv == LET M == Msg IN [type |-> "a", o |-> owner] \in M"#,
        r#"Check(M) == [type |-> "a", o |-> owner] \in M
Inv == Check(Msg)"#,
        r#"Inv == [type |-> "a", o |-> owner] \in (IF TRUE THEN Msg ELSE {})"#,
        r#"Rec == [o : Pool]
Inv == LET R == Rec IN [o |-> owner] \in R"#,
        r#"Inner == [o : Pool]
Outer == [x : Inner]
Inv == LET R == Outer IN [x |-> [o |-> owner]] \in R"#,
        r#"Workers == Pool
Inner == [o : Workers]
Outer == [type : {"wrap"}, x : Inner] \cup [type : {"empty"}]
Inv == LET R == Outer IN [type |-> "wrap", x |-> [o |-> owner]] \in R"#,
    ] {
        let tla = POOL_MODEL.replace("{property}", &format!("{MESSAGES}\n{property}"));
        assert_case(&tla, POOL_CFG, Expected::RecordViolation);
        assert_case(&tla.replace(INVALID, r#""w2""#), POOL_CFG, Holds(2, 3));
    }
}

#[test]
fn initial_record_choices_keep_declared_field_domains() {
    // Each legal initial record also occurs with the successor owner.
    for (domain, var, set, expected) in [
        (MESSAGES, "msg", "Msg", Holds(8, 12)),
        ("Rec == [o : Pool]", "r", "Rec", Holds(4, 6)),
        ("Inner == [o : Pool]\nOuter == [x : Inner]", "r", "Outer", Holds(4, 6)),
    ] {
        let tla = format!(
            r#"---- MODULE InitialRecords ----
EXTENDS Integers
CONSTANT Pool
{domain}
VARIABLES owner, {var}
Init == owner = "w1" /\ {var} \in {set}
Next == owner' = "none" /\ UNCHANGED {var}
Inv == {var} \in {set}
===="#
        );
        assert_case(&tla, POOL_CFG, expected);
        assert_case(&tla.replace(INVALID, r#""w2""#), POOL_CFG, expected);
    }
}

#[test]
fn record_domains_check_inline_and_overlapping_string_sets() {
    let inline = MESSAGES.replace("o : Pool", r#"o : {"w1", "w2"}"#);
    let tagged = r#"Inv == LET M == Msg IN [type |-> "a", o |-> owner] \in M"#;
    let plain = r"Inv == LET R == Rec IN [o |-> owner] \in R";
    let overlap = r#"All == {"w1", "w2", "none"}
Pool == {"w1", "w2"}"#;
    let configured = POOL_MODEL
        .replace("CONSTANT Pool", &format!("CONSTANT Pool\n{inline}"))
        .replace(r#"owner = "w1""#, r"owner \in Pool")
        .replace("{property}", tagged);
    assert_case(&configured, POOL_CFG, Expected::RecordChoiceViolation);
    assert_case(&configured.replace(INVALID, r#""w2""#), POOL_CFG, Holds(2, 4));

    for (domain, inv) in [
        (inline, tagged),
        (r#"Rec == [o : {"w1", "w2"}]"#.to_owned(), plain),
        (format!("{overlap}\n{MESSAGES}"), tagged),
    ] {
        let tla = POOL_MODEL.replace("CONSTANT Pool", &domain).replace("{property}", inv);
        assert_case(&tla, CFG, Expected::RecordViolation);
        assert_case(&tla.replace(r#"owner' = "none""#, r#"owner' = "w2""#), CFG, Holds(2, 3));
    }
}

#[test]
fn record_domains_exclude_storage_only_initial_values() {
    let tla = r#"---- MODULE InitialInline ----
EXTENDS Integers
Rec == [o : {"w1", "w2"}]
VARIABLES owner, r
Init == owner = "w1" /\ r \in Rec
Next == owner' = "none" /\ UNCHANGED r
Inv == r \in Rec /\ r.o # "none"
===="#;
    assert_case(tla, CFG, Holds(4, 6));
    // Even the comparison in Inv can widen the field's storage.
    let legal = tla.replace(r#"owner' = "none""#, r#"owner' = "w2""#);
    assert_case(&legal, CFG, Holds(4, 6));
    assert_case(&legal.replace(r#" /\ r.o # "none""#, ""), CFG, Holds(4, 6));
}

#[test]
fn record_domains_keep_merged_sets_separate() {
    let tla = r#"---- MODULE Merged ----
EXTENDS Integers
CONSTANTS Pool, Other
All == Pool \cup Other
Rec == [o : Pool]
VARIABLE owner
Init == owner = "w1"
Next == owner' = "o1"
Inv == LET R == Rec IN [o |-> owner] \in R
===="#;
    let strings = format!("CONSTANT Other = {{\"o1\", \"o2\"}}\n{POOL_CFG}");
    assert_case(tla, &strings, Expected::RecordViolation);
    assert_case(&tla.replace(r#""o1""#, r#""w2""#), &strings, Holds(2, 3));

    let atoms = format!("CONSTANT Pool = {{p1, p2}}\nCONSTANT Other = {{o1, o2}}\n{CFG}");
    let choices = tla.replace(r#"= "w1""#, r"\in Pool").replace(r#"= "o1""#, r"\in Other");
    assert_case(&choices, &atoms, Expected::RecordChoiceViolation);
    assert_case(&choices.replace(r"\in Other", r"\in Pool"), &atoms, Holds(2, 6));
}

#[test]
fn record_domains_keep_singleton_fields_narrow() {
    let tla = POOL_MODEL
        .replace("CONSTANT Pool", "CONSTANT Pool\nOnlyW1 == [o : {\"w1\"}]")
        .replace(INVALID, r#""w2""#)
        .replace(
            "{property}",
            r"Inv == owner \in Pool /\ (LET R == OnlyW1 IN [o |-> owner] \in R)",
        );
    assert_case(&tla, POOL_CFG, Expected::RecordViolation);
    assert_case(&tla.replace(r#""w2""#, VALID), POOL_CFG, Holds(1, 2));
}

#[test]
fn record_domains_preserve_nested_collection_domains() {
    for (domain, value) in [
        ("SUBSET Pool", "{owner}"),
        ("[{0} -> Pool]", r"[i \in {0} |-> owner]"),
        (r"Pool \X {0}", "<<owner, 0>>"),
    ] {
        let property = format!(
            r"Rec == [x : {domain}]
Inv == LET R == Rec IN [x |-> {value}] \in R"
        );
        let tla = POOL_MODEL.replace("{property}", &property);
        assert_case(&tla, POOL_CFG, Expected::RecordViolation);
        assert_case(&tla.replace(INVALID, r#""w2""#), POOL_CFG, Holds(2, 3));
    }
}

#[test]
fn record_domains_keep_multi_tag_arms_with_exact_nested_fields() {
    let tla = POOL_MODEL.replace(INVALID, r#""w2""#).replace(
        "{property}",
        r#"Inner == [o : Pool]
AliasInner == Inner
Arm == [type : {"a", "c"}, x : AliasInner]
Msg == Arm \cup [type : {"b"}, n : {0, 1}]
Inv == LET M == Msg IN [type |-> "c", x |-> [o |-> owner]] \in M"#,
    );
    assert_case(&tla, POOL_CFG, Holds(2, 3));
}

#[test]
fn record_domains_restrict_each_tag_in_a_multi_tag_arm() {
    let multi = MESSAGES.replace(r#"{"a"}"#, r#"{"a", "c"}"#);
    for tag in ["a", "c"] {
        let check = format!(r#"LET M == Msg IN [type |-> "{tag}", o |-> owner] \in M"#);
        let tla = POOL_MODEL.replace("{property}", &format!("{multi}\nInv == {check}"));
        assert_case(&tla, POOL_CFG, Expected::RecordViolation);
        let good = tla.replace("Inv == LET", r#"Inv == owner = "none" \/ LET"#);
        assert_case(&good, POOL_CFG, Holds(2, 3));
    }
}

#[test]
fn declared_string_domains_bound_choices_and_quantifiers() {
    let model = POOL_MODEL.replace(r#"owner = "w1""#, r"owner \in Pool");
    let singleton = format!("CONSTANT Pool = {{\"w1\"}}\n{CFG}CHECK_DEADLOCK FALSE\n");
    assert_case(
        &model.replace("{property}", r"Inv == owner \in Pool"),
        &singleton,
        Expected::RecordViolation,
    );
    // Only w1 and w2 are initial. Both reach "none", which is outside Pool.
    assert_case(
        &model.replace("{property}", r#"Inv == \A w \in Pool : w # "none""#),
        POOL_CFG,
        Holds(3, 5),
    );
}

#[test]
fn configured_string_domains_cannot_widen_inside_a_computed_set() {
    // Inference adds "none" to Pool's representation to store the successor.
    // Reading that enum in Workers would admit "none" even in the initial state.
    let tla = RECORD
        .replace(
            r#"Workers == {"w1", "w2"}"#,
            "CONSTANT Pool\nWorkers == IF TRUE THEN Pool ELSE {}",
        )
        .replace("{inv}", INLINE_MSG)
        .replace("owner = {init}", r"owner \in Pool")
        .replace("owner' = owner", r#"owner' = "none""#);
    assert_case(&tla, &format!("CONSTANT Pool = {{\"w1\"}}\n{CFG}"), Expected::RecordViolation);
}

#[test]
fn record_domain_stays_exact_when_the_owner_can_change() {
    let tla = RECORD
        .replace("{init}", VALID)
        .replace("owner' = owner", r#"owner' = "none""#)
        .replace("{inv}", INLINE_MSG);
    assert_case(&tla, CFG, Expected::RecordViolation);
}

#[test]
fn record_membership_uses_the_configured_domain_and_avoids_capture() {
    let cfg = format!("CONSTANT Locks <- Actual\n{CFG}CHECK_DEADLOCK FALSE\n");
    let tla = RECORD
        .replace("VARIABLE owner", "Actual == [type : {\"a\"}, o : {\"none\"}]\nVARIABLE owner")
        .replace("{inv}", INLINE_MSG);
    assert_case(&tla.replace("{init}", VALID), &cfg, InitialViolation);
    assert_case(&tla.replace("{init}", INVALID), &cfg, Holds(1, 2));

    // The inner M ranges over records. The outer m supplies the field.
    record(
        INVALID,
        r#"\A m \in {owner} : [o |-> m] \in {M \in [o : {"none", "w1"}] : M.o \in Workers}"#,
        InitialViolation,
    );
}

const RECORD_SETS: [&str; 3] = ["Msg", "Locks", r#"UNION {Locks, [type : {"b"}, n : {0, 1}]}"#];

#[test]
fn constructed_records_check_each_field() {
    for value in [
        r#"[type |-> "a", o |-> owner]"#,
        r#"[[type |-> "a", o |-> "w1"] EXCEPT !.o = owner]"#,
        "Mk(owner)",
        r#"(IF owner = "zz" THEN [type |-> "b", n |-> 0] ELSE [type |-> "a", o |-> owner])"#,
        r#"(CASE owner = "zz" -> [type |-> "b", n |-> 0] [] OTHER -> Mk(owner))"#,
        "(LET m == Mk(owner) IN m)",
        "(LET a == owner b == Mk(a) IN b)",
    ] {
        for set in RECORD_SETS {
            for (op, valid, invalid) in [
                (r"\in", Holds(1, 2), InitialViolation),
                (r"\notin", InitialViolation, Holds(1, 2)),
            ] {
                let inv = format!("{value} {op} {set}");
                record(VALID, &inv, valid);
                record(INVALID, &inv, invalid);
            }
        }
    }
}

#[test]
fn wrong_record_shape_and_nested_bad_fields_violate_membership() {
    record(INVALID, r"[o |-> owner, n |-> 0] \in Locks", InitialViolation);
    for inv in [
        r"[held |-> {owner}] \in [held : SUBSET Workers]",
        r"[by |-> [o |-> owner]] \in [by : [o : Workers]]",
        r#"[o |-> owner] \in {m \in [o : {"none", "w1"}] : m.o \in Workers}"#,
    ] {
        record(INVALID, inv, InitialViolation);
    }
}

#[test]
fn unchanged_views_constrain_aliases_and_refuse_expressions() {
    for (view, expected) in [
        ("<<vars, z>>", Expected::InitialDeadlock),
        (r"v /\ UNCHANGED <<y, z>>", Expected::InitialDeadlock),
        (r"all_v /\ UNCHANGED z", Expected::InitialDeadlock),
        (r"(x + 0) /\ UNCHANGED <<y, z>>", Refused("unsupported UNCHANGED operand")),
        ("<<x + 0, y, z>>", Refused("unsupported UNCHANGED operand")),
    ] {
        let tla = format!(
            r"---- MODULE Fixed ----
EXTENDS Integers
VARIABLES x, y, z
vars == <<x, y>>
v == x
all_v == vars
Init == x = 0 /\ y = 1 /\ z = 2
Next == x' = 1 /\ UNCHANGED {view}
===="
        );
        assert_case(&tla, "INIT Init\nNEXT Next\n", expected);
    }
}

#[test]
fn property_fairness_expands_nested_views() {
    let tla = r"---- MODULE Nested ----
EXTENDS Integers
VARIABLES x, y, z
vars == <<x, y>>
Init == x = 0 /\ y = 0 /\ z = 0
A == y' = (y + 1) % 3 /\ UNCHANGED <<x, z>>
Next == A \/ UNCHANGED <<vars, z>>
Spec == Init /\ [][Next]_<<x, y, z>>
Live == WF_<<vars, z>>(A) => <>(y = 1)
====";
    assert_case(tla, LIVE_CFG, Holds(3, 7));
}

#[test]
fn simultaneous_unchanged_restricts_a_write_or_choice() {
    // UNCHANGED requires x' = 0. Disjoint updates should deadlock, and
    // intersecting choices should keep only 0, as the compatible write does.
    for (update, expected) in [
        ("x' = 1", Expected::InitialDeadlock),
        ("x' = 0", Holds(1, 2)),
        (r"x' \in {1, 2}", Expected::InitialDeadlock),
        (r"x' \in {0, 1}", Holds(1, 2)),
    ] {
        let tla = format!(
            r"---- MODULE Fixed ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 1
Next == {update} /\ UNCHANGED <<x, y>>
===="
        );
        let named = tla
            .replace("Init ==", "vars == <<x, y>>\nInit ==")
            .replace("UNCHANGED <<x, y>>", "UNCHANGED vars");
        assert_case(&named, "INIT Init\nNEXT Next\n", expected);
        assert_case(&tla, "INIT Init\nNEXT Next\n", expected);
    }
}

// Check the winning binding and the rest of the domain. A dropped operand can
// give the right answer at the overlapping key alone.
#[test]
fn func_override_preserves_left_priority_and_union_domain() {
    let cfg = format!(
        "CONSTANTS Vals = {{a,b}}\na = a\nb = b\nFirst = a\nM <- MCM\nR <- MCR\n{CFG}CHECK_DEADLOCK FALSE\n"
    );
    for (expr, holds, violates) in [
        ("(a :> 1) @@ <<>>", r"DOMAIN R = {a} /\ R[a] = 1", "R[a] = 2"),
        ("<<>> @@ (a :> 1)", r"DOMAIN R = {a} /\ R[a] = 1", "R[a] = 2"),
        ("(a :> 1) @@ (a :> 2)", "R[a] = 1", "R[a] = 2"),
        ("(a :> 1) @@ (b :> 2) @@ (a :> 9)", r"R[a] = 1 /\ R[b] = 2", "R[a] = 9"),
        ("(a :> 1) @@ ((b :> 2) @@ (a :> 3))", r"R[a] = 1 /\ R[b] = 2", "R[a] = 3"),
        ("(First :> 1) @@ (a :> 2) @@ (b :> 3)", r"R[a] = 1 /\ R[b] = 3", "R[a] = 2"),
        ("(b :> 9) @@ M", r"R[b] = 9 /\ R[a] = 1", "R[b] = 2"),
        ("M @@ (b :> 9)", r"R[b] = 2 /\ R[a] = 1", "R[b] = 9"),
        ("(b :> 9) @@ M", "DOMAIN R = Vals", "DOMAIN R = {b}"),
        (
            "(First :> [v |-> a, n |-> 1]) @@ (a :> [v |-> b, n |-> 2])",
            r"R[a].n = 1 /\ R[a].v = a",
            "R[a].n = 2",
        ),
        ("(a :> 1) @@ (b :> 2)", r"DOMAIN R = Vals /\ R[a] = 1 /\ R[b] = 2", "R[b] = 1"),
    ] {
        for (predicate, expected) in [(holds, Holds(1, 2)), (violates, InitialViolation)] {
            let tla = format!(
                r"---- MODULE Override ----
EXTENDS Naturals, TLC
CONSTANTS Vals, a, b, First, M, R
MCM == (a :> 1) @@ (b :> 2)
MCR == {expr}
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ First = a /\ b \in Vals /\ ({predicate})
===="
            );
            assert_case(&tla, &cfg, expected);
        }
    }
}

#[test]
fn func_override_evaluates_both_map_expressions() {
    let cfg = format!("{CFG}CHECK_DEADLOCK FALSE\n");
    for (expr, holds, violates) in [
        ("(x :> 1) @@ <<>>", "F[0] = 1", "F[0] = 2"),
        ("<<>> @@ (x :> 1)", "F[0] = 1", "F[0] = 2"),
        ("(x :> 1) @@ (0 :> 2)", "F[0] = 1", "F[0] = 2"),
        (
            r"[i \in {0,1} |-> i + 1] @@ [i \in {0,2} |-> i + 9]",
            r"F[0] = 1 /\ F[1] = 2 /\ F[2] = 11",
            "F[0] = 9",
        ),
        (r"[i \in 1..0 |-> i] @@ (x :> 3)", "F[0] = 3", "F[0] = 1"),
        (r"(x :> 3) @@ [i \in 1..0 |-> i]", "F[0] = 3", "F[0] = 1"),
    ] {
        for (predicate, expected) in [(holds, Holds(1, 2)), (violates, InitialViolation)] {
            let tla = format!(
                r"---- MODULE Override ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
F == {expr}
Inv == x = 0 /\ ({predicate})
===="
            );
            assert_case(&tla, &cfg, expected);
        }
    }
}

#[test]
fn func_override_retains_alias_used_only_in_configured_map() {
    let cfg = format!(
        "CONSTANTS Vals = {{a,b}}\na = a\nb = b\nFirst = a\nM <- MCM\n{CFG}CHECK_DEADLOCK FALSE\n"
    );
    for (expr, holds, violates) in [
        ("(First :> 1) @@ (a :> 2) @@ (b :> 3)", r"M[a] = 1 /\ M[b] = 3", "M[a] = 2"),
        ("a :> ((First :> 1) @@ (a :> 2))", "M[a][a] = 1", "M[a][a] = 2"),
    ] {
        for (predicate, expected) in [(holds, Holds(1, 2)), (violates, InitialViolation)] {
            let tla = format!(
                r"---- MODULE Override ----
EXTENDS Naturals, TLC
CONSTANTS Vals, a, b, First, M
MCM == {expr}
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ ({predicate})
===="
            );
            assert_case(&tla, &cfg, expected);
        }
    }
}

#[test]
fn func_override_refuses_sequence_operands() {
    // TLA+ sequences start at 1. A zero-based sequence update would make
    // these false invariants hold, including the one after a transition.
    let cfg = format!("{CFG}CHECK_DEADLOCK FALSE\n");
    let refused = Refused("`Seq<Int>` has no method keys");
    for expr in ["(1 :> 99) @@ s", "s @@ (1 :> 99)"] {
        let tla = format!(
            r"---- MODULE SeqOv ----
EXTENDS Naturals, Sequences, TLC
VARIABLE s
Init == s = Append(<<10>>, 20)
Next == UNCHANGED s
F == {expr}
Inv == Len(s) = 2 /\ F[1] = 10 /\ F[2] = 99
===="
        );
        assert_case(&tla, &cfg, refused);
    }
    let action = r"---- MODULE SeqAct ----
EXTENDS Naturals, Sequences, TLC
VARIABLES step, s
Init == step = 0 /\ s = Append(<<10>>, 20)
Next == step = 0 /\ step' = 1 /\ s' = (1 :> 99) @@ s
Inv == Len(s) = 2 /\ (step = 1 => s[1] = 10 /\ s[2] = 99)
====";
    assert_case(action, &cfg, refused);

    let literal = r"---- MODULE SeqOv ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
F == (0 :> 99) @@ <<10>>
Inv == x = 0 /\ F[1] = 99
====";
    assert_case(literal, &cfg, refused);
}
