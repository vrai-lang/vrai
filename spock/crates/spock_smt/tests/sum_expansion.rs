//! SMT expansion of finite type and bounded set sums (F0012, F0017).

use spock_smt::{ProveOptions, ProveOutcome, prove};

fn outcome(src: &str) -> ProveOutcome {
    let p = spock_types::load("sum.spock", src, None).unwrap();
    prove(&p, &ProveOptions::default()).outcome
}

fn spec(sum_body: &str, inv: &str) -> String {
    format!(
        r#"
        type Node = 0..3;
        struct State {{ c: Map<Node, Int>, total: Int }}
        impl State {{
            action init() -> State {{
                State {{ c: {{ n -> 0 for n: Node }}, total: 0 }}
            }}
            action next(self) -> State {{
                any n: Node {{
                    State {{ c: self.c.update(n, self.c[n] + 1), total: self.total + 1 }}
                }}
            }}
            fn s(self) -> Int {{ {sum_body} }}
            fn inv(self) -> Bool {{ {inv} }}
            // Bounds the counts, and so each partial sum: integers are checked 64-bit.
            fn small(self) -> Bool {{ all n: Node {{ 0 <= self.c[n] && self.c[n] <= 100 }} }}
        }}
        model m {{
            init = State::init;
            next = State::next;
            deadlock = false;
            inductive = [State::inv];
            constraints = [State::small];
        }}
        "#
    )
}

#[test]
fn a_sum_over_a_range_proves_an_inductive_invariant() {
    let src = spec(
        "sum n: Node { self.c[n] }",
        "self.c.keys() == { n for n: Node } && self.s() == self.total",
    );
    assert!(matches!(outcome(&src), ProveOutcome::Proved), "{:?}", outcome(&src));
}

#[test]
fn two_binders_expand_to_every_pair() {
    // Each count appears once per value of `m`: three times, since `0..3` is 0, 1 and 2.
    let src = spec(
        "sum n: Node, m: Node { self.c[n] }",
        "self.c.keys() == { n for n: Node } && self.s() == 3 * self.total",
    );
    assert!(matches!(outcome(&src), ProveOutcome::Proved), "{:?}", outcome(&src));
}

#[test]
fn an_unbounded_sum_owes_a_bounds_vc_per_partial_sum() {
    let src = spec(
        "sum n: Node { self.c[n] }",
        "self.c.keys() == { n for n: Node } && self.s() == self.total",
    )
    .replace("constraints = [State::small];", "");
    let ProveOutcome::Failed { failures } = outcome(&src) else { panic!("{:?}", outcome(&src)) };
    assert!(
        failures
            .iter()
            .any(|f| f.label.ends_with("State::inv#2 evaluation well-defined: integer overflow")),
        "{failures:?}"
    );
}

#[test]
fn a_wrong_invariant_over_a_sum_is_not_proved() {
    let src = spec(
        "sum n: Node { self.c[n] }",
        "self.c.keys() == { n for n: Node } && self.s() == 2 * self.total",
    );
    assert!(!matches!(outcome(&src), ProveOutcome::Proved));
}

#[test]
fn a_sum_over_bounded_map_keys_proves_the_total() {
    let src = spec(
        "sum n in self.c.keys() { self.c[n] }",
        "self.c.keys() == { n for n: Node } && self.s() == self.total",
    );
    let result = outcome(&src);
    assert!(matches!(result, ProveOutcome::Proved), "{result:?}");
}

#[test]
fn unbounded_map_keys_are_still_declined() {
    let src = spec("sum n in self.c.keys() { self.c[n] }", "self.s() == self.total")
        .replace("Map<Node, Int>", "Map<Int, Int>");
    let result = outcome(&src);
    assert!(
        matches!(&result, ProveOutcome::Error { message, .. } if message.contains("sum")),
        "{result:?}"
    );
}

fn checksum(predicate: &str) -> ProveOutcome {
    outcome(&format!(
        r#"
        struct State {{ flags: Set<Bool> }}
        impl State {{
            action init() -> State {{ State {{ flags: {{}} }} }}
            action next(self) -> State {{ State {{ flags: {{true}} }} }}
            fn valid(self) -> Bool {{ {predicate} }}
        }}
        model m {{
            init = State::init;
            next = State::next;
            invariants = [State::valid];
        }}
        "#
    ))
}

#[test]
fn a_set_sum_skips_absent_members_and_checks_present_ones() {
    let result =
        checksum("(sum b in self.flags { if b { 7 } else { 1 / 0 } }) == 7 * self.flags.len()");
    assert!(matches!(result, ProveOutcome::Proved), "{result:?}");
    let wrong = checksum("(sum b in self.flags { if b { 7 } else { 1 } }) == 0");
    assert!(matches!(wrong, ProveOutcome::Failed { .. }), "{wrong:?}");
}

#[test]
fn integer_set_sums_respect_endpoints_and_gaps() {
    let result = checksum("(sum i in (1..5) - {2} { i * i }) == 26 && (sum j in 2..=4 { j }) == 9");
    assert!(matches!(result, ProveOutcome::Proved), "{result:?}");
}

#[test]
fn cancellation_does_not_hide_partial_overflow() {
    let result = checksum(
        "(sum i in 1..=3 { if i == 1 { 9223372036854775807 } else if i == 2 { 1 } else { -1 } }) == 9223372036854775807",
    );
    let ProveOutcome::Failed { failures } = result else { panic!("{result:?}") };
    assert!(failures.iter().any(|f| f.label.contains("integer overflow")), "{failures:?}");
}

#[test]
fn sequences_and_sets_past_the_expansion_budget_are_declined() {
    for predicate in ["(sum i in [1,1] { i }) == 2", "(sum i in 0..=4096 { i }) >= 0"] {
        let result = checksum(predicate);
        assert!(
            matches!(&result, ProveOutcome::Error { message, .. } if message.contains("sum")),
            "{result:?}"
        );
    }
}
