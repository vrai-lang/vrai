//! End-to-end soundness regression tests for `spock_migrate` (GitHub issues #87, #88, #89).

use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn check_migrated(name: &str, code: &str) -> spock_engine::Report {
    let program = spock_types::load(name, code, None).unwrap_or_else(|err| {
        panic!("spock_types::load failed for {name}:\n{code}\nerror: {err:?}")
    });
    check(&program, &Options::exact())
}

#[test]
fn issue_87_range_cup_singleton_does_not_drop_extra_value() {
    // Reproducer #87 (Fork.tla): `Seats == 0..(Count - 1)`, `owner \in Seats \cup {Count}`,
    // `Init == owner = Count`. Typing `owner: Seats` drops `{Count}` and triggers a spurious
    // `State.owner` range violation in the initial state.
    let tla = r#"
---- MODULE Fork ----
EXTENDS Integers
CONSTANT Count
VARIABLE owner

Seats == 0..(Count - 1)
TypeOK == owner \in Seats \cup {Count}
Init == owner = Count
Next == \E s \in Seats : owner' = s
Spec == Init /\ [][Next]_owner
====
"#;
    let cfg = r#"
CONSTANT Count = 3
SPECIFICATION Spec
INVARIANT TypeOK
"#;

    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
        let res = migrate_str(tla, Some(cfg), &opts).expect("Fork.tla must migrate");
        assert!(
            res.typecheck_errors.is_empty(),
            "optimize={optimize}: typecheck errors: {:?}\n{}",
            res.typecheck_errors,
            res.code
        );
        assert!(
            !res.code.contains("owner: Seats"),
            "optimize={optimize}: `owner` must not be narrowed to `Seats`:\n{}",
            res.code
        );
        let report = check_migrated("fork.spock", &res.code);
        assert_eq!(
            report.outcome,
            Outcome::Ok,
            "optimize={optimize}: expected Outcome::Ok, got {:?}\n{}",
            report.outcome,
            res.code
        );
        assert_eq!(report.distinct, 4, "optimize={optimize}: expected 4 distinct states (0..=3)");
    }

    // Non-contiguous singleton extension (`Seats \cup {Count + 10}`) cannot form a single range
    // and must widen to `Int` while keeping `TypeOK` intact.
    let gapped_tla = tla
        .replace("Seats \\cup {Count}", "Seats \\cup {Count + 10}")
        .replace("Init == owner = Count", "Init == owner = Count + 10");
    let res = migrate_str(&gapped_tla, Some(cfg), &MigrateOptions::default())
        .expect("gapped Fork.tla must migrate");
    assert!(
        res.typecheck_errors.is_empty(),
        "gapped typecheck errors: {:?}\n{}",
        res.typecheck_errors,
        res.code
    );
    assert!(
        !res.code.contains("owner: Seats"),
        "gapped `owner` must not be narrowed to `Seats`:\n{}",
        res.code
    );
    let report = check_migrated("fork_gapped.spock", &res.code);
    assert_eq!(
        report.outcome,
        Outcome::Ok,
        "gapped expected Outcome::Ok, got {:?}\n{}",
        report.outcome,
        res.code
    );
    assert_eq!(report.distinct, 4, "gapped expected 4 distinct states (0, 1, 2, 13)");
}

#[test]
fn issue_88_init_also_listed_as_invariant_is_checked() {
    // Reproducer #88 (Inductive.tla): `ISpec == Inv /\ [][Next]_x` with `INVARIANT Inv`
    // and `Next == x' = x + 1` must emit `Inv` in `invariants = [...]` and fail with
    // `Outcome::InvariantViolated` on `Inv`.
    let tla = r#"
---- MODULE Inductive ----
EXTENDS Integers
VARIABLE x

Inv == x \in 0..2 /\ x <= 1
Next == x' = x + 1
ISpec == Inv /\ [][Next]_x
====
"#;
    let cfg = r#"
SPECIFICATION ISpec
INVARIANT Inv
"#;

    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
        let res = migrate_str(tla, Some(cfg), &opts).expect("Inductive.tla must migrate");
        assert!(
            res.typecheck_errors.is_empty(),
            "optimize={optimize}: typecheck errors: {:?}\n{}",
            res.typecheck_errors,
            res.code
        );
        assert!(
            res.code.contains("invariants = [State::inv]"),
            "optimize={optimize}: `Inv` must be emitted in `invariants = [...]`:\n{}",
            res.code
        );
        let report = check_migrated("inductive.spock", &res.code);
        match &report.outcome {
            Outcome::InvariantViolated { name, .. } => {
                assert_eq!(
                    name, "State::inv",
                    "optimize={optimize}: expected violation of State::inv, got {name}\n{}",
                    res.code
                );
            }
            other => panic!(
                "optimize={optimize}: expected InvariantViolated on State::inv, got {other:?}\n{}",
                res.code
            ),
        }
    }

    // Even when `Inv` is a pure range membership (`Inv == x \in 0..2`) and also `Init`
    // (`ISpec == Inv /\ [][Next]_x`, `INVARIANT Inv`), `Inv` must still be emitted in
    // `invariants = [...]` and fail with `Outcome::InvariantViolated`.
    let pure_range_tla = r#"
---- MODULE InductiveRange ----
EXTENDS Integers
VARIABLE x

Inv == x \in 0..2
Next == x' = x + 1
ISpec == Inv /\ [][Next]_x
====
"#;
    let res = migrate_str(pure_range_tla, Some(cfg), &MigrateOptions::default())
        .expect("InductiveRange.tla must migrate");
    assert!(
        res.typecheck_errors.is_empty(),
        "InductiveRange typecheck errors: {:?}\n{}",
        res.typecheck_errors,
        res.code
    );
    assert!(
        res.code.contains("invariants = [State::inv]"),
        "InductiveRange: `Inv` must still be emitted in `invariants = [...]`:\n{}",
        res.code
    );
    let report = check_migrated("inductive_range.spock", &res.code);
    assert!(
        matches!(report.outcome, Outcome::InvariantViolated { .. }),
        "InductiveRange: expected InvariantViolated, got {:?}\n{}",
        report.outcome,
        res.code
    );
}

#[test]
fn issue_89_typeok_kept_when_state_types_are_wider() {
    // Reproducer #89 (Gap.tla): `CONSTANT Ballot = {0, 1}`, `TypeOK == bal \in Ballot \cup {-1}`,
    // `Init == bal = -5`. Because `bal` is typed as `Int` (strictly wider than `Ballot \cup {-1}`),
    // `TypeOK` must NOT be dropped and must catch `bal = -5` in the initial state.
    let tla = r#"
---- MODULE Gap ----
EXTENDS Integers
CONSTANT Ballot
VARIABLE bal

TypeOK == bal \in Ballot \cup {-1}
Init == bal = -5
Next == bal' = bal
Spec == Init /\ [][Next]_bal
====
"#;
    let cfg = r#"
CONSTANT Ballot = {0, 1}
SPECIFICATION Spec
INVARIANT TypeOK
"#;

    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
        let res = migrate_str(tla, Some(cfg), &opts).expect("Gap.tla must migrate");
        assert!(
            res.typecheck_errors.is_empty(),
            "optimize={optimize}: typecheck errors: {:?}\n{}",
            res.typecheck_errors,
            res.code
        );
        assert!(
            res.code.contains("invariants = [State::type_ok]"),
            "optimize={optimize}: `TypeOK` must be kept in `invariants` when State types are wider:\n{}",
            res.code
        );
        let report = check_migrated("gap.spock", &res.code);
        match &report.outcome {
            Outcome::InvariantViolated { name, trace } => {
                assert_eq!(
                    name, "State::type_ok",
                    "optimize={optimize}: expected violation of State::type_ok, got {name}\n{}",
                    res.code
                );
                assert_eq!(
                    trace.len(),
                    1,
                    "optimize={optimize}: expected violation in initial state (trace len 1), got {}\n{}",
                    trace.len(),
                    res.code
                );
            }
            other => panic!(
                "optimize={optimize}: expected InvariantViolated in initial state, got {other:?}\n{}",
                res.code
            ),
        }
    }
}

#[test]
fn typeok_still_elided_when_state_types_strictly_enforce_every_conjunct() {
    // When `State`'s declared field types strictly enforce every conjunct of `TypeOK`
    // (e.g. `x \in 0..2` typed as `x: 0..=2`), `TypeOK` is still cleanly elided.
    let tla = r#"
---- MODULE ExactTypeOK ----
EXTENDS Integers
VARIABLE x

TypeOK == x \in 0..2
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
====
"#;
    let cfg = r#"
SPECIFICATION Spec
INVARIANT TypeOK
"#;
    let res = migrate_str(tla, Some(cfg), &MigrateOptions::default())
        .expect("ExactTypeOK.tla must migrate");
    assert!(
        res.typecheck_errors.is_empty(),
        "ExactTypeOK typecheck errors: {:?}\n{}",
        res.typecheck_errors,
        res.code
    );
    assert!(res.code.contains("x: 0..=2"), "expected `x: 0..=2`:\n{}", res.code);
    assert!(
        !res.code.contains("State::type_ok"),
        "TypeOK should be elided when strictly covered by State types:\n{}",
        res.code
    );
    let report = check_migrated("exact_typeok.spock", &res.code);
    assert_eq!(report.outcome, Outcome::Ok, "unexpected outcome: {:?}", report.outcome);
    assert_eq!(report.distinct, 3);
}

#[test]
fn membership_guard_does_not_narrow_a_value_it_reaches_indirectly() {
    // The same test reached through a helper's parameter, a `LET` name or a quantified element
    // types the value being tested too, and from there the state field.
    for (case, next, init) in [
        (
            "parameter",
            "Guard(o) == o \\in Seats\nNext == \\/ Guard(x) /\\ x' = x\n        \\/ x = 3 /\\ x' = 0",
            "x = 3",
        ),
        (
            "LET",
            "Next == LET y == x IN \\/ y \\in Seats /\\ x' = x\n                      \\/ y = 3 /\\ x' = 0",
            "x = 3",
        ),
        (
            "quantified element",
            "Next == \\/ \\E m \\in x : m \\in Seats /\\ x' = x\n        \\/ x' = {3}",
            "x = {3}",
        ),
    ] {
        let tla = format!(
            "---- MODULE Indirect ----\nEXTENDS Integers\nVARIABLE x\n\nSeats == 0..2\n{next}\n\
             Init == {init}\nSpec == Init /\\ [][Next]_x\n====\n"
        );
        for optimize in [true, false] {
            let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
            let res = migrate_str(&tla, Some("SPECIFICATION Spec\n"), &opts)
                .expect("Indirect.tla must migrate");
            assert!(
                res.typecheck_errors.is_empty(),
                "{case} optimize={optimize}: {:?}\n{}",
                res.typecheck_errors,
                res.code
            );
            let outcome = check_migrated("indirect.spock", &res.code).outcome;
            assert!(
                matches!(outcome, Outcome::Ok),
                "{case} optimize={optimize}: {outcome:.120?}\n{}",
                res.code
            );
        }
    }
}

#[test]
fn membership_guard_does_not_narrow_a_state_field() {
    // #87's narrowing reached through a guard instead of `TypeOK`: `owner \in Seats` in `Next`
    // says nothing about the other values `owner` takes, so the field must not become `Seats`,
    // `Nat` or a literal range, any of which rejects the initial state. Operators are inferred in
    // declaration order, so the guard must also be harmless when it is read before `Init`.
    for (guard_set, outside) in [("Seats", "Count"), ("Nat", "-1"), ("0..2", "5")] {
        for negated in [false, true] {
            let next = if negated {
                format!(
                    "Next == \\/ owner \\notin {guard_set} /\\ owner' = 0\n        \\/ owner = 0 /\\ owner' = {outside}"
                )
            } else {
                format!(
                    "Next == \\/ owner \\in {guard_set} /\\ owner' = {outside}\n        \\/ owner = {outside} /\\ owner' = 0"
                )
            };
            let init = format!("Init == owner = {outside}");
            let helper = if negated {
                format!("Guard == owner \\notin {guard_set}")
            } else {
                format!("Guard == owner \\in {guard_set}")
            };
            let helper_next = next.replacen(
                &format!("owner {} {guard_set}", if negated { "\\notin" } else { "\\in" }),
                "Guard",
                1,
            );
            for (order, defs) in [
                ("Init first", format!("{init}\n{next}")),
                ("Next first", format!("{next}\n{init}")),
                ("helper first", format!("{helper}\n{helper_next}\n{init}")),
            ] {
                let tla = format!(
                    "---- MODULE Guard ----\nEXTENDS Integers\nCONSTANT Count\nVARIABLE owner\n\n\
                     Seats == 0..(Count - 1)\n{defs}\nSpec == Init /\\ [][Next]_owner\n====\n"
                );
                let cfg = "CONSTANT Count = 3\nSPECIFICATION Spec\n";
                for optimize in [true, false] {
                    let case = format!("{guard_set} negated={negated} {order} optimize={optimize}");
                    let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
                    let res = migrate_str(&tla, Some(cfg), &opts).expect("Guard.tla must migrate");
                    assert!(
                        res.typecheck_errors.is_empty(),
                        "{case}: typecheck errors: {:?}\n{}",
                        res.typecheck_errors,
                        res.code
                    );
                    let report = check_migrated("guard.spock", &res.code);
                    assert_eq!(report.outcome, Outcome::Ok, "{case}\n{}", res.code);
                    assert_eq!(report.distinct, 2, "{case}\n{}", res.code);
                }
            }
        }
    }
}

/// A model whose one variable never changes, so that only its initial value decides `TypeOK`.
fn frozen(defs: &str, type_ok: &str, init: &str) -> String {
    format!(
        "---- MODULE Frozen ----\nEXTENDS Integers, Sequences\nVARIABLE x\n\n{defs}\n\
         TypeOK == {type_ok}\nInit == x = {init}\nNext == x' = x\n\
         Spec == Init /\\ [][Next]_x\n====\n"
    )
}

/// Every case must report an invariant violation in the initial state for `bad` and none for
/// `good`. Returns the failures, so that one run shows all of them.
fn frozen_failures(cfg: &str, cases: &[(&str, &str, &str, &str, &str)]) -> Vec<String> {
    let mut failures = Vec::new();
    for (case, defs, type_ok, good, bad) in cases {
        for (init, violates) in [(good, false), (bad, true)] {
            for optimize in [true, false] {
                let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
                let res = migrate_str(&frozen(defs, type_ok, init), Some(cfg), &opts)
                    .expect("Frozen.tla must migrate");
                let found = if !res.typecheck_errors.is_empty() {
                    format!("typecheck errors {:?}", res.typecheck_errors)
                } else {
                    match check_migrated("frozen.spock", &res.code).outcome {
                        Outcome::Ok if !violates => continue,
                        Outcome::InvariantViolated { trace, .. }
                            if violates && trace.len() == 1 =>
                        {
                            continue;
                        }
                        other => format!("{other:.120?}"),
                    }
                };
                failures.push(format!("{case}: x = {init}, optimize={optimize}: {found}"));
            }
        }
    }
    failures
}

#[test]
fn typeok_is_checked_against_a_cfg_override_not_the_operator_it_replaces() {
    // `S <- SmallS`: TLC reads `SmallS` wherever the module says `S`.
    let cfg = "CONSTANT S <- SmallS\nSPECIFICATION Spec\nINVARIANT TypeOK\n";
    let range = "S == 0..3\nSmallS == {0, 2}";
    let failures = frozen_failures(
        cfg,
        &[
            ("member", range, "x \\in S", "2", "1"),
            ("range override", "S == 0..3\nSmallS == 0..1", "x \\in S", "1", "2"),
            ("range extended", range, "x \\in S \\cup {4}", "4", "1"),
            ("bound", "S == 3\nSmallS == 1", "x \\in 0..S", "1", "2"),
            ("subset", range, "x \\subseteq S", "{2}", "{1}"),
            ("powerset", range, "x \\in SUBSET S", "{2}", "{1}"),
            (
                "function",
                range,
                "x \\in [{1, 2} -> S]",
                "[k \\in {1, 2} |-> 2]",
                "[k \\in {1, 2} |-> 1]",
            ),
            ("record", range, "x \\in [a: S]", "[a |-> 2]", "[a |-> 1]"),
            ("sequence", range, "x \\in Seq(S)", "<<2>>", "<<1>>"),
            ("named alias", "S == 0..3\nSmallS == {0, 2}\nT == S", "x \\in T", "2", "1"),
            // A range override can leave the field types to enforce `TypeOK` on their own.
            (
                "set of records",
                "S == 0..3\nSmallS == 0..1",
                "x \\subseteq [a: S]",
                "{[a |-> 1]}",
                "{[a |-> 2]}",
            ),
            (
                "set of pairs",
                "S == 0..3\nSmallS == 0..1",
                "x \\subseteq S \\X S",
                "{<<1, 1>>}",
                "{<<1, 2>>}",
            ),
            (
                "function of sets",
                "S == 0..3\nSmallS == 0..1",
                "x \\in [{1, 2} -> SUBSET S]",
                "[k \\in {1, 2} |-> {1}]",
                "[k \\in {1, 2} |-> {2}]",
            ),
        ],
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn kept_typeok_checks_a_record_field_set_and_a_sequence_domain() {
    let cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\n";
    let failures = frozen_failures(
        cfg,
        &[
            // A record set holds exactly the records with its fields, no more and no fewer.
            (
                "extra field",
                "R == [a: {0, 1}, b: {0, 1}]",
                "x \\in R \\/ x \\in [a: {0, 1}]",
                "[a |-> 0, b |-> 0]",
                "[a |-> 0, b |-> 2]",
            ),
            // Each level of a nested function set binds its own key.
            (
                "nested function set",
                "",
                "x \\in [{1, 2} -> [{1, 2} -> {0, 2}]]",
                "[i \\in {1, 2} |-> [k \\in {1, 2} |-> IF i = k THEN 0 ELSE 2]]",
                "[i \\in {1, 2} |-> [k \\in {1, 2} |-> IF i = k THEN 0 ELSE 1]]",
            ),
            (
                "sequence domain in a record",
                "",
                "x \\in [a: [{2, 3} -> {0, 1}]] \\/ x \\in [a: Seq({0, 1})]",
                "[a |-> [k \\in {2, 3} |-> 0]]",
                "[a |-> [k \\in {3, 4} |-> 0]]",
            ),
            // A sequence's domain is `1..Len`.
        ],
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn a_cfg_override_replaces_the_operator_everywhere() {
    // `S <- SmallS` outside `TypeOK`: an invariant, a quantifier, an initial domain, a next
    // domain and a guard must all read `SmallS`, which is `{0, 2}`.
    // `S = {0, 2}` gives the same set as a value.
    let replaced = "CONSTANT S <- SmallS\nSPECIFICATION Spec\nINVARIANT Inv\n";
    let valued = "CONSTANT S = {0, 2}\nSPECIFICATION Spec\nINVARIANT Inv\n";
    for (cfg, (case, inv, init, next, expected)) in [replaced, valued].into_iter().flat_map(|cfg| {
        [
            ("invariant", "x \\in S", "x = 1", "x' = x", "violated"),
            ("quantifier", "\\A s \\in S : x # s + 1", "x = 2", "x' = x", "ok"),
            ("initial domain", "x # 1", "x \\in S", "x' = x", "ok"),
            ("next domain", "x # 1", "x = 0", "x' \\in S", "ok"),
            // `1` is not in `SmallS`, so the guard never holds.
            ("guard", "x # 9", "x = 1", "x \\in S /\\ x' = 9", "deadlock"),
        ]
        .map(|row| (cfg, row))
    }) {
        let tla = format!(
            "---- MODULE Override ----\nEXTENDS Integers\nVARIABLE x\n\nS == 0..3\n\
             SmallS == {{0, 2}}\nInv == {inv}\nInit == {init}\nNext == {next}\n\
             Spec == Init /\\ [][Next]_x\n====\n"
        );
        for optimize in [true, false] {
            let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
            let res = migrate_str(&tla, Some(cfg), &opts).expect("Override.tla must migrate");
            assert!(
                res.typecheck_errors.is_empty(),
                "{case} optimize={optimize}: {:?}\n{}",
                res.typecheck_errors,
                res.code
            );
            let outcome = check_migrated("override.spock", &res.code).outcome;
            let got = match outcome {
                Outcome::Ok => "ok",
                Outcome::InvariantViolated { .. } => "violated",
                Outcome::Deadlock { .. } => "deadlock",
                _ => "other",
            };
            assert_eq!(got, expected, "{case} optimize={optimize}\n{}", res.code);
        }
    }
}

#[test]
fn a_cfg_override_replaces_an_action_and_still_bounds_the_states_it_reaches() {
    // TLC runs the replacement, so each of these reaches a state the check rejects.
    for (case, defs, cfg_override) in [
        (
            "next relation",
            "Next == x' = x\nMCNext == x' = 1 /\\ x = 0\nInv == x = 0",
            "Next <- MCNext",
        ),
        (
            "action",
            "Step == x' = x\nMCStep == x' = 1 /\\ x = 0\nNext == Step\nInv == x = 0",
            "Step <- MCStep",
        ),
        (
            "set bounding a later state",
            "S == 0..3\nSmallS == 0..1\nNext == x' = x + 1 /\\ x < 3\nInv == x \\in S",
            "S <- SmallS",
        ),
    ] {
        let tla = format!(
            "---- MODULE Replaced ----\nEXTENDS Integers\nVARIABLE x\n\nInit == x = 0\n{defs}\n\
             Spec == Init /\\ [][Next]_x\n====\n"
        );
        let cfg = format!("CONSTANT {cfg_override}\nSPECIFICATION Spec\nINVARIANT Inv\n");
        for optimize in [true, false] {
            let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
            let res = migrate_str(&tla, Some(&cfg), &opts).expect("Replaced.tla must migrate");
            assert!(
                res.typecheck_errors.is_empty(),
                "{case} optimize={optimize}: {:?}\n{}",
                res.typecheck_errors,
                res.code
            );
            let outcome = check_migrated("replaced.spock", &res.code).outcome;
            assert!(
                matches!(outcome, Outcome::InvariantViolated { .. }),
                "{case} optimize={optimize}: {outcome:.120?}\n{}",
                res.code
            );
        }
    }
}

#[test]
fn typeok_is_checked_against_a_cfg_value_not_the_operator_it_replaces() {
    // `S = {0, 2}`: TLC reads that value wherever the module says `S`.
    let cfg = "CONSTANT S = {0, 2}\nSPECIFICATION Spec\nINVARIANT TypeOK\n";
    let s = "S == 0..3";
    let mut failures = frozen_failures(
        cfg,
        &[
            ("member", s, "x \\in S", "2", "1"),
            ("range extended", s, "x \\in S \\cup {4}", "4", "1"),
            ("subset", s, "x \\subseteq S", "{2}", "{1}"),
            ("powerset", s, "x \\in SUBSET S", "{2}", "{1}"),
            (
                "function",
                s,
                "x \\in [{1, 2} -> S]",
                "[k \\in {1, 2} |-> 2]",
                "[k \\in {1, 2} |-> 1]",
            ),
            ("record", s, "x \\in [a: S]", "[a |-> 2]", "[a |-> 1]"),
            ("sequence", s, "x \\in Seq(S)", "<<2>>", "<<1>>"),
            ("named alias", "S == 0..3\nT == S", "x \\in T", "2", "1"),
            ("negated", s, "x \\notin S", "1", "2"),
        ],
    );
    failures.extend(frozen_failures(
        "CONSTANT S = 1\nSPECIFICATION Spec\nINVARIANT TypeOK\n",
        &[("bound", "S == 3", "x \\in 0..S", "1", "2")],
    ));
    // A model value given to a `CHOOSE` outside a set stays the value outside that set.
    failures.extend(frozen_failures(
        "CONSTANT None = None\nSPECIFICATION Spec\nINVARIANT TypeOK\n",
        &[(
            "sentinel",
            "V == {0, 1}\nNone == CHOOSE v : v \\notin V",
            "x \\in V \\cup {None}",
            "None",
            "2",
        )],
    ));
    // `S <- C`, where `C` is a constant the `.cfg` gives a value.
    failures.extend(frozen_failures(
        "CONSTANT C = {0, 2}\nCONSTANT S <- C\nSPECIFICATION Spec\nINVARIANT TypeOK\n",
        &[
            ("constant override", "CONSTANT C\nS == 0..3", "x \\in S", "2", "1"),
            (
                "constant override, record",
                "CONSTANT C\nS == 0..3",
                "x \\in [a: S]",
                "[a |-> 2]",
                "[a |-> 1]",
            ),
        ],
    ));
    // An operator with parameters is replaced as a whole too.
    failures.extend(frozen_failures(
        "CONSTANT S <- SmallS\nSPECIFICATION Spec\nINVARIANT TypeOK\n",
        &[("parameterized", "S(n) == 0..n\nSmallS(n) == {0, 2}", "x \\in S(3)", "2", "1")],
    ));
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn an_override_written_in_terms_of_what_it_replaces_is_refused() {
    // TLC would not finish evaluating it, and keeping the old definition would check the model
    // against a set the `.cfg` replaced.
    for helpers in ["T == S \\ {1}", "T == Helper\nHelper == S \\ {1}"] {
        let tla = format!(
            "---- MODULE Loop ----\nEXTENDS Integers\nVARIABLE x\n\nS == 0..3\n{helpers}\n\
             TypeOK == x \\in S\nInit == x = 2\nNext == x' = x\nSpec == Init /\\ [][Next]_x\n====\n"
        );
        let cfg = "CONSTANT S <- T\nSPECIFICATION Spec\nINVARIANT TypeOK\n";
        let refused = migrate_str(&tla, Some(cfg), &MigrateOptions::default());
        assert!(
            refused.is_err_and(|err| err.contains("written in terms of `S`")),
            "{helpers} must be refused"
        );
    }
    // Nor can a replacement that takes other arguments stand in for an operator.
    let tla = "---- MODULE Arity ----\nEXTENDS Integers\nVARIABLE x\n\nS(n) == 0..n\nT == {0}\n\
               TypeOK == x \\in S(3)\nInit == x = 2\nNext == x' = x\nSpec == Init /\\ [][Next]_x\n====\n";
    let cfg = "CONSTANT S <- T\nSPECIFICATION Spec\nINVARIANT TypeOK\n";
    let refused = migrate_str(tla, Some(cfg), &MigrateOptions::default());
    assert!(refused.is_err_and(|err| err.contains("not an operator of 1 arguments")));
}

#[test]
fn membership_guard_does_not_narrow_through_a_set_defined_later() {
    // The guard is read before the set it names, so the set's elements have no type yet.
    let sets = [
        "{s \\in Seats : s > 0}",
        "Seats \\ {0}",
        "Seats \\ {0} \\cup {1}",
        "UNION {Seats \\ {0}}",
        "IF TRUE THEN Seats \\ {0} ELSE {}",
        "Above(0)",
    ];
    let mut failures = Vec::new();
    for set in sets {
        for negated in [false, true] {
            let op = if negated { "\\notin" } else { "\\in" };
            let next = |test: &str| {
                if negated {
                    format!(
                        "Next == \\/ {test} /\\ owner' = 0\n        \\/ owner = 0 /\\ owner' = 5"
                    )
                } else {
                    format!(
                        "Next == \\/ {test} /\\ owner' = 5\n        \\/ owner = 5 /\\ owner' = 1"
                    )
                }
            };
            let active = format!("Above(n) == {{s \\in Seats : s > n}}\nActiveSeats == {set}");
            let init = "Init == owner = 5";
            for (order, defs) in [
                (
                    "Next first",
                    format!("{}\n{active}\n{init}", next(&format!("owner {op} ActiveSeats"))),
                ),
                (
                    "helper first",
                    format!("Guard == owner {op} ActiveSeats\n{active}\n{init}\n{}", next("Guard")),
                ),
                (
                    "parameter",
                    format!(
                        "Free(who) == who {op} ActiveSeats\n{active}\n{init}\n{}",
                        next("Free(owner)")
                    ),
                ),
                (
                    "set first",
                    format!("{active}\n{init}\n{}", next(&format!("owner {op} ActiveSeats"))),
                ),
            ] {
                let tla = format!(
                    "---- MODULE Later ----\nEXTENDS Integers\nVARIABLE owner\n\n\
                     Seats == 0..2\n{defs}\nSpec == Init /\\ [][Next]_owner\n====\n"
                );
                for optimize in [true, false] {
                    let case = format!("{set} negated={negated} {order} optimize={optimize}");
                    let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
                    let res = migrate_str(&tla, Some("SPECIFICATION Spec\n"), &opts)
                        .expect("Later.tla must migrate");
                    if !res.typecheck_errors.is_empty() {
                        failures.push(format!("{case}: {:?}", res.typecheck_errors));
                        continue;
                    }
                    let report = check_migrated("later.spock", &res.code);
                    if report.outcome != Outcome::Ok || report.distinct != 2 {
                        failures.push(format!("{case}: {:.100?}", report.outcome));
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn membership_guard_does_not_narrow_through_a_compound_set() {
    // The set's integer bounds sit inside another type, whether or not it has a name.
    let mut failures = Vec::new();
    for (case, init, guard, other) in [
        ("subset", "{5}", "owner \\in SUBSET Seats", "{1}"),
        ("sentinel union", "5", "owner \\in Seats \\cup {NoSeat}", "1"),
        ("named sentinel union", "5", "owner \\in ActiveSeats \\cup {NoSeat}", "1"),
        (
            "function set",
            "[i \\in {1, 2} |-> 5]",
            "owner \\in [{1, 2} -> Seats]",
            "[i \\in {1, 2} |-> 1]",
        ),
        ("sequence set", "<<5>>", "owner \\in Seq(Seats)", "<<1>>"),
        (
            "function domain",
            "[i \\in {5} |-> 1]",
            "owner \\in [Seats -> {1}]",
            "[i \\in 0..2 |-> 1]",
        ),
        ("tuple", "5", "<<owner, 0>> \\in Seats \\X Seats", "1"),
        ("record", "5", "[s |-> owner] \\in [s : Seats]", "1"),
        (
            "function value",
            "[i \\in {1, 2} |-> 5]",
            "owner[1] \\in ActiveSeats",
            "[i \\in {1, 2} |-> 1]",
        ),
        ("quantified element", "{5}", "\\E o \\in owner : o \\in ActiveSeats", "{1}"),
    ] {
        let tla = format!(
            "---- MODULE Compound ----\nEXTENDS Integers, Sequences\nVARIABLE owner\n\n\
             Seats == 0..2\nNoSeat == CHOOSE v : v \\notin Seats\nActiveSeats == Seats \\ {{0}}\n\
             Init == owner = {init}\nNext == \\/ {guard} /\\ owner' = {init}\n        \
             \\/ owner = {init} /\\ owner' = {other}\nSpec == Init /\\ [][Next]_owner\n====\n"
        );
        for optimize in [true, false] {
            let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
            let res = migrate_str(&tla, Some("SPECIFICATION Spec\n"), &opts)
                .expect("Compound.tla must migrate");
            if !res.typecheck_errors.is_empty() {
                failures.push(format!("{case} optimize={optimize}: {:?}", res.typecheck_errors));
                continue;
            }
            let report = check_migrated("compound.spock", &res.code);
            if report.outcome != Outcome::Ok || report.distinct != 2 {
                failures.push(format!("{case} optimize={optimize}: {:.100?}", report.outcome));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[derive(Debug, PartialEq)]
enum Verdict {
    Holds,
    Violated,
    /// The importer emitted a test that does not type-check, so nothing is reported.
    Refused,
    /// The check stops with an evaluation error, so it neither passes nor finds a violation.
    Stopped,
}

struct Membership {
    name: &'static str,
    module: &'static str,
    cfg: &'static str,
    /// TLC's verdict; `Refused` or `Stopped` where the test cannot be written in Spock.
    tlc: Verdict,
}

const MEMBERSHIPS: &[Membership] = &[
    Membership {
        name: "Rep1Quantified",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x \in A
Next == UNCHANGED x
Inv == \A a \in A : a \notin B
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "Rep1",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x \in A
Next == UNCHANGED x
Inv == x \notin B
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "MixedState",
        module: r#"
CONSTANTS A, B
VARIABLE x
TypeOK == x \in A
Init == x \in A
Next == \E b \in B : x' = b
Inv == x \notin B
"#,
        cfg: r#"
CONSTANTS
 A = {a1}
 B = {b1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "ShadowQuantified",
        module: r#"
CONSTANTS Users
VARIABLE deleted, opt
Nil == CHOOSE v : v \notin Users
Init == deleted = Users /\ opt \in Users
Next == UNCHANGED <<deleted, opt>>
Inv == \A Nil \in Users : Nil \notin deleted
"#,
        cfg: r#"
CONSTANTS
 Users = {u1, u2}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "ShadowLetState",
        module: r#"
CONSTANTS Users
VARIABLE deleted, opt
Nil == CHOOSE v : v \notin Users
Init == deleted = Users /\ opt \in Users
Next == UNCHANGED <<deleted, opt>>
Inv == LET Nil == opt IN Nil \notin deleted
"#,
        cfg: r#"
CONSTANTS
 Users = {u1, u2}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "AtomEqC",
        module: r#"
CONSTANTS A, B, p, q
VARIABLE x
Init == x = p
Next == UNCHANGED x
Inv == p # q
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
 p = m1
 q = m1
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "CapAtom",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == A \cap B = {}
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "ModelConstantInSet",
        module: r#"
CONSTANTS NODE, Other, NoNode
ASSUME Other \notin NODE /\ Other # NoNode
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == Other \notin NODE /\ Other # NoNode
"#,
        cfg: r#"
CONSTANTS
 NODE = {n1, n2}
 Other = Other
 NoNode = NoNode
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "OkAssume",
        module: r#"
CONSTANTS NIL, Vals, Ops, MISSING
ASSUME NIL \notin Vals \cup Ops \cup {MISSING}
ASSUME Vals \cap Ops = {}
ASSUME NIL # MISSING /\ NIL \notin Nat /\ NIL \notin STRING
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == NIL \notin Vals
"#,
        cfg: r#"
CONSTANTS
 NIL = NIL
 Vals = {v1, v2}
 Ops = {o1}
 MISSING = MISSING
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "OkSentinel",
        module: r#"
CONSTANTS Users
VARIABLE opt
Nil == CHOOSE v : v \notin Users
ASSUME Nil \notin Users
Init == opt = Nil
Next == \E u \in Users : opt' = u
Inv == opt \in Users \cup {Nil} /\ Nil \notin Users
"#,
        cfg: r#"
CONSTANTS
 Users = {u1, u2}
 Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "AtomEqQ",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x \in A
Next == UNCHANGED x
Inv == \A b \in B : x # b
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "AtomEqV",
        module: r#"
CONSTANTS A, B
VARIABLE x, y
Init == x \in A /\ y \in B
Next == UNCHANGED <<x, y>>
Inv == x # y
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "CapAtomV",
        module: r#"
CONSTANTS A, B
VARIABLE x, y
Init == x = A /\ y = B
Next == UNCHANGED <<x, y>>
Inv == x \cap y = {}
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "BadTuple",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x \in A \X {0}
Next == UNCHANGED x
Inv == x \notin B \X {0}
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "BadFun",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x \in [{1} -> A]
Next == UNCHANGED x
Inv == x \notin [{1} -> B]
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "BadSum",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x \in A
Next == x' = [f |-> 1]
Inv == x \notin B \cup [f : {1}]
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "BadSum2",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x \in A \cup [f : {1}]
Next == UNCHANGED x
Inv == x \notin B \cup [f : {2}]
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "BadSubsetEq",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x = A
Next == UNCHANGED x
Inv == ~(x \subseteq B)
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "MixedSet",
        module: r#"
CONSTANTS A, B, b0
VARIABLE x
Init == x \in A
Next == UNCHANGED x
Inv == x \notin {b0, "z"}
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
 b0 = m1
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "SentinelWithoutValue",
        module: r#"
CONSTANTS Users
VARIABLE x
Nil == CHOOSE v : v \notin Users
Init == x = 0
Next == UNCHANGED x
Inv == Nil \notin Users
"#,
        cfg: r#"
CONSTANTS
 Users = {u1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "ShadowEq",
        module: r#"
CONSTANTS Users, Other
VARIABLE x
Init == x = Users
Next == UNCHANGED x
Inv == \A Other \in Users : Other \notin x
"#,
        cfg: r#"
CONSTANTS
 Users = {u1}
 Other = o1
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "ShadowLet",
        module: r#"
CONSTANTS Users
VARIABLE deleted
Nil == CHOOSE v : v \notin Users
Init == deleted = Users
Next == UNCHANGED deleted
Inv == \A u \in Users : LET Nil == u IN Nil \notin deleted
"#,
        cfg: r#"
CONSTANTS
 Users = {u1, u2}
 Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "BadShadowSet",
        module: r#"
CONSTANTS Users
VARIABLE opt
Nil == CHOOSE v : v \notin Users
Init == opt \in Users \cup {Nil}
Next == UNCHANGED opt
Inv == \A Nil \in Users : opt \in {Nil}
"#,
        cfg: r#"
CONSTANTS
 Users = {u1, u2}
 Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "IntOpt",
        module: r#"
CONSTANT Nil
VARIABLE x
Init == x = Nil
Next == x' = 1
Inv == x \in Int
"#,
        cfg: r#"
CONSTANT Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "IntOptQ",
        module: r#"
CONSTANT Nil
VARIABLE x
Init == x = 1
Next == x' = Nil
Inv == \A y \in {x} : y \in Int
"#,
        cfg: r#"
CONSTANT Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "NatOpt",
        module: r#"
CONSTANT Nil
VARIABLE x
Init == x = Nil
Next == x' = 1
Inv == x \in Nat
"#,
        cfg: r#"
CONSTANT Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "BoolOpt",
        module: r#"
CONSTANT Nil
VARIABLE x
Init == x = Nil
Next == x' = TRUE
Inv == x \in BOOLEAN
"#,
        cfg: r#"
CONSTANT Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "StrOpt",
        module: r#"
CONSTANT Nil
VARIABLE x
Init == x = Nil
Next == x' = "a"
Inv == x \in STRING
"#,
        cfg: r#"
CONSTANT Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "SubInt",
        module: r#"
CONSTANT Nil
VARIABLE x
Init == x = {Nil, 1}
Next == UNCHANGED x
Inv == x \subseteq Int
"#,
        cfg: r#"
CONSTANT Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "SubsetInt",
        module: r#"
CONSTANT Nil
VARIABLE x
Init == x = {Nil, 1}
Next == UNCHANGED x
Inv == x \in SUBSET Int
"#,
        cfg: r#"
CONSTANT Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "FunInt",
        module: r#"
CONSTANT Nil
VARIABLE x
Init == x = [k \in {1,2} |-> Nil]
Next == UNCHANGED x
Inv == x \in [{1,2} -> Int]
"#,
        cfg: r#"
CONSTANT Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "RecInt",
        module: r#"
CONSTANT Nil
VARIABLE x
Init == x = [f |-> Nil]
Next == x' = [f |-> 1]
Inv == x \in [f : Int]
"#,
        cfg: r#"
CONSTANT Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "IntLit",
        module: r#"
VARIABLE x
Init == x = {"a"}
Next == UNCHANGED x
Inv == \A s \in x : s \in Int
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "UntypedInt",
        module: r#"
VARIABLE x
Init == x = <<0, "a">>
Next == UNCHANGED x
Inv == x[2] \in Int
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "OkInt",
        module: r#"
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x \in Int /\ x \in Nat /\ ~(x \notin Int)
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "OkStr",
        module: r#"
VARIABLE x, y
Init == x = "a" /\ y = "zz"
Next == x' = "b" /\ UNCHANGED y
TypeOK == x \in {"a","b"}
Inv == x \in STRING /\ y \in STRING
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "OkBool",
        module: r#"
VARIABLE x
Init == x = TRUE
Next == x' = ~x
Inv == x \in BOOLEAN
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "OkFun",
        module: r#"
VARIABLE f
Init == f = [k \in {1,2} |-> 0]
Next == UNCHANGED f
Inv == f \in [{1,2} -> Nat] /\ f \in [{1,2} -> Int]
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "OkRec",
        module: r#"
VARIABLE r
Init == r = [a |-> 0, b |-> "s", c |-> TRUE]
Next == UNCHANGED r
Inv == r \in [a : Nat, b : STRING, c : BOOLEAN]
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "OkNatMinus",
        module: r#"
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Inv == x \in Nat \ {0}
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "BadRecInt",
        module: r#"
VARIABLE r
Init == r = [a |-> 0 - 1]
Next == UNCHANGED r
Inv == r \in [a : Nat]
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "OkStatic",
        module: r#"
VARIABLE m
Msgs == [type : {"a"}, v : 0..1] \cup [type : {"b"}]
Init == m = [type |-> "a", v |-> 0]
Next == m' = [type |-> "b"]
Inv == m \in Msgs
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "OkEnumStatic",
        module: r#"
VARIABLE c
Colors == {"r", "g"}
Init == c = "r"
Next == c' = "g"
Inv == c \in Colors
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "BadTypeRef",
        module: r#"
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x < 5 /\ x' = x + 1
Inv == TypeOK
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "NatMinusSentinel",
        module: r#"
CONSTANT Nil
VARIABLE x
Init == x = Nil
Next == x' = 1
Inv == x \in Nat \ {0}
"#,
        cfg: r#"
CONSTANT Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "NatMinusOverridden",
        module: r#"
VARIABLE x
Small == 0..3
Init == x = 5
Next == UNCHANGED x
Inv == x \in Nat \ {0}
"#,
        cfg: r#"
CONSTANT Nat <- Small
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "ShadowExists",
        module: r#"
CONSTANTS Users
VARIABLE deleted
Nil == CHOOSE v : v \notin Users
Init == deleted = Users
Next == UNCHANGED deleted
Inv == \E Nil \in Users : Nil \notin deleted
"#,
        cfg: r#"
CONSTANTS
 Users = {u1, u2}
 Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "ShadowSetFilter",
        module: r#"
CONSTANTS Users
VARIABLE deleted
Nil == CHOOSE v : v \notin Users
Init == deleted = Users
Next == UNCHANGED deleted
Inv == {Nil \in Users : Nil \notin deleted} = Users
"#,
        cfg: r#"
CONSTANTS
 Users = {u1, u2}
 Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "ShadowFunction",
        module: r#"
CONSTANTS Users
VARIABLE deleted
Nil == CHOOSE v : v \notin Users
Init == deleted = Users
Next == UNCHANGED deleted
Inv == \A u \in Users : [Nil \in Users |-> Nil \notin deleted][u]
"#,
        cfg: r#"
CONSTANTS
 Users = {u1, u2}
 Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "SumOverlapAtom",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x \in A \cup {0}
Next == UNCHANGED x
Inv == x \notin B
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "SumOverlapUnion",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x \in A \cup {0}
Next == UNCHANGED x
Inv == x \notin B \cup {1}
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "SumOverlapLiteral",
        module: r#"
CONSTANTS A, B, b0
VARIABLE x
Init == x \in A \cup {0}
Next == UNCHANGED x
Inv == x \notin {b0}
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m1}
 b0 = m1
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "ShadowUnion",
        module: r#"
CONSTANTS Users
VARIABLE deleted, opt
Nil == CHOOSE v : v \notin Users
TypeOK == deleted \subseteq Users /\ opt \in Users \cup {Nil}
Init == deleted = {} /\ opt = Nil
Next == \E u \in Users : opt' = u /\ UNCHANGED deleted
Inv == \A Nil \in Users : (deleted \cup {Nil}) = {opt}
"#,
        cfg: r#"
CONSTANTS
 Users = {u1, u2}
 Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Stopped,
    },
    Membership {
        name: "ShadowUnionStuttering",
        module: r#"
CONSTANTS Users
VARIABLE deleted, opt
Nil == CHOOSE v : v \notin Users
TypeOK == deleted \subseteq Users /\ opt \in Users \cup {Nil}
Init == deleted = {} /\ opt = Nil
Next == UNCHANGED <<deleted, opt>>
Inv == \A Nil \in Users : (deleted \cup {Nil}) = {opt}
"#,
        cfg: r#"
CONSTANTS
 Users = {u1, u2}
 Nil = Nil
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Stopped,
    },
    Membership {
        name: "ModuleScopedCfg",
        module: r#"
CONSTANTS A, B, p
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == p \notin A
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m2}
 A <-[ModuleScopedCfg] B
 p = m2
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "RecordArmsWithOneTag",
        module: r#"
VARIABLE msg
Msg == [type: {"a"}, v: {1, 2}] \cup [type: {"b"}, w: {1}]
Init == msg = [type |-> "a", v |-> 2]
Next == msg' = [type |-> "b", w |-> 1]
Inv == msg \notin [type: {"a"}, v: {1}] \cup [type: {"a"}, v: {2}]
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "SentRecordArmsWithOneTag",
        module: r#"
VARIABLE msgs
Msg == [type: {"a"}, v: {1}] \cup [type: {"a"}, v: {2}] \cup [type: {"b"}, w: {1}]
Init == msgs = {}
Next == \/ msgs' = msgs \cup {[type |-> "a", v |-> 2]}
        \/ msgs' = msgs \cup {[type |-> "b", w |-> 1]}
Inv == msgs \subseteq Msg
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "RecordTagFromConstant",
        module: r#"
CONSTANT Kinds
VARIABLE msg
Msg == [type: {"a"}, v: {1, 2}] \cup [type: {"b"}, w: {1}]
Init == msg = [type |-> "a", v |-> 2]
Next == msg' = [type |-> "b", w |-> 1]
Inv == msg \notin [type: Kinds, v: {2}] \cup [type: {"b"}, w: {5}]
"#,
        cfg: r#"
CONSTANTS
 Kinds = {"a"}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Refused,
    },
    Membership {
        name: "TagSplitInitKeepsARecord",
        module: r#"
VARIABLE msgs
Msg == [type: {"a"}, v: {1, 2}] \cup [type: {"b"}, w: {1}]
Init == msgs = {[type |-> "a", v |-> 1]}
Next == UNCHANGED msgs
Inv == msgs \subseteq [type: {"a"}, v: {2}] \cup [type: {"b"}, w: {1}]
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "TagSplitInitRecordInTheSet",
        module: r#"
VARIABLE msgs
Msg == [type: {"a"}, v: {1, 2}] \cup [type: {"b"}, w: {1}]
Init == msgs = {[type |-> "a", v |-> 2]}
Next == UNCHANGED msgs
Inv == msgs \subseteq [type: {"a"}, v: {2}] \cup [type: {"b"}, w: {1}]
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "RecordSetWithNoTag",
        module: r#"
VARIABLE msg
Msg == [type: {"a"}, v: {1, 2}] \cup [type: {"b"}, w: {1}]
Init == msg = [type |-> "a", v |-> 2]
Next == UNCHANGED msg
Inv == msg \notin [type: {}, v: {2}] \cup [type: {"a"}, v: {2}]
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
    Membership {
        name: "RecordSetWithNoTagMissed",
        module: r#"
VARIABLE msg
Msg == [type: {"a"}, v: {1, 2}] \cup [type: {"b"}, w: {1}]
Init == msg = [type |-> "a", v |-> 1]
Next == UNCHANGED msg
Inv == msg \notin [type: {}, v: {2}] \cup [type: {"a"}, v: {2}]
"#,
        cfg: r#"
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "SumDisjointAtoms",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x \in A \cup {0}
Next == UNCHANGED x
Inv == x \notin B \cup {1}
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m2}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Holds,
    },
    Membership {
        name: "SumDisjointAtomsSharedInt",
        module: r#"
CONSTANTS A, B
VARIABLE x
Init == x \in A \cup {0}
Next == UNCHANGED x
Inv == x \notin B \cup {0}
"#,
        cfg: r#"
CONSTANTS
 A = {m1}
 B = {m2}
INIT Init
NEXT Next
INVARIANT Inv
"#,
        tlc: Verdict::Violated,
    },
];

fn verdict(case: &Membership, optimize: bool) -> (Verdict, String) {
    let name = case.name;
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\n{}\n====\n",
        case.module
    );
    let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
    let res = match migrate_str(&tla, Some(case.cfg), &opts) {
        Ok(res) => res,
        Err(refused) if refused.contains("does not apply") => return (Verdict::Refused, refused),
        Err(err) => panic!("{name} must migrate: {err}"),
    };
    if !res.typecheck_errors.is_empty() {
        return (Verdict::Refused, res.code);
    }
    let verdict = match check_migrated("membership.spock", &res.code).outcome {
        Outcome::Ok => Verdict::Holds,
        Outcome::InvariantViolated { .. } => Verdict::Violated,
        Outcome::Error { ref message, .. } if message.contains("choose found no element") => {
            Verdict::Stopped
        }
        other => panic!("{name}: unexpected outcome {other:?}\n{}", res.code),
    };
    (verdict, res.code)
}

#[test]
fn a_membership_test_is_decided_at_import_only_from_known_values() {
    let mut failures = Vec::new();
    for case in MEMBERSHIPS {
        let (found, code) = verdict(case, true);
        if found != case.tlc {
            failures.push(format!("{}: expected {:?}, got {found:?}\n{code}", case.name, case.tlc));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn membership_tests_get_the_same_verdict_with_and_without_optimization() {
    for case in MEMBERSHIPS {
        let (optimized, code) = verdict(case, true);
        let (plain, plain_code) = verdict(case, false);
        assert_eq!(optimized, plain, "{}:\n{code}\n--- optimize off\n{plain_code}", case.name);
    }
}

#[test]
fn a_nat_invariant_and_a_range_invariant_widen_to_nat_in_either_order() {
    let (nat, range) = ("x \\in Nat", "x \\in 0..3");
    for (first, second) in [(nat, range), (range, nat)] {
        let tla = format!(
            "---- MODULE Widen ----\nEXTENDS Naturals\nVARIABLE x\nTypeInv1 == {first}\nTypeInv2 == {second}\nInit == x = 0\nNext == x' = 5\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeInv1\n";
        let res = migrate_str(&tla, Some(cfg), &MigrateOptions::default()).expect("must migrate");
        assert!(res.typecheck_errors.is_empty(), "{:?}\n{}", res.typecheck_errors, res.code);
        assert!(!res.code.contains("x: 0..=3"), "{first} first:\n{}", res.code);
    }
}

#[test]
fn what_cannot_be_translated_does_not_answer_a_check() {
    // `V!Below` is an operator of an instance the importer cannot resolve. Written as `false`, its
    // negation passed.
    let tla = r#"
---- MODULE Untranslated ----
EXTENDS Naturals
VARIABLE x
V == INSTANCE Missing
Init == x = 0
Next == UNCHANGED x
Inv == ~V!Below(x)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let res = migrate_str(tla, Some(cfg), &MigrateOptions::default()).expect("must migrate");
    assert!(
        !res.typecheck_errors.is_empty(),
        "an untranslated operator must not load:\n{}",
        res.code
    );
}

#[path = "migrate_soundness/cut16.rs"]
mod cut16;
