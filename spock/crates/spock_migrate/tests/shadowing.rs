//! A name bound in one module can be a definition in another. The importer reads both as one, and
//! must still tell them apart. TLC accepts every spec here; a single module binding a name it
//! defines is not TLA+.

use std::path::PathBuf;

use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, MigrateResult, migrate_file, migrate_str};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

const MSG: &str = r#"Msg == [type: {"a"}, v: {1, 2}] \cup [type: {"b"}, w: {1}]"#;

const MACHINE: &str = r#"VARIABLE msg
Init == msg = [type |-> "a", v |-> 2]
Next == msg' = [type |-> "b", w |-> 1]"#;

/// Migrates the module `name`, whose file is among `modules`, with and without optimization.
fn migrated_modules(name: &str, modules: &[(&str, String)]) -> [MigrateResult; 2] {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("shadowing_{name}"));
    std::fs::create_dir_all(&dir).expect("a directory for the spec");
    let write = |file: &str, text: &str| std::fs::write(dir.join(file), text).expect("the spec");
    for (module, body) in modules {
        write(&format!("{module}.tla"), &format!("---- MODULE {module} ----\n{body}\n====\n"));
    }
    write(&format!("{name}.cfg"), CFG);
    [true, false].map(|optimize| {
        let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
        migrate_file(&dir.join(format!("{name}.tla")), None, &opts)
            .unwrap_or_else(|err| panic!("{name} must migrate: {err}"))
    })
}

/// Migrates a module that stands alone, given what follows its header.
fn single(body: &str) -> [MigrateResult; 2] {
    let spec = format!("---- MODULE Single ----\n{body}\n====\n");
    [true, false].map(|optimize| {
        let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
        migrate_str(&spec, Some(CFG), &opts).unwrap_or_else(|err| panic!("must migrate: {err}"))
    })
}

/// Migrates the module that `EXTENDS` `base`.
fn migrated(name: &str, base: &str, top: &str) -> [MigrateResult; 2] {
    let base = format!("EXTENDS Naturals\n{base}");
    migrated_modules(name, &[("Base", base), (name, format!("EXTENDS Base\n{top}"))])
}

/// What a check of the migrated code says, or `None` if the import is refused because it does not
/// type check.
fn outcome(res: &MigrateResult) -> Option<Outcome> {
    if !res.typecheck_errors.is_empty() {
        return None;
    }
    let program = spock_types::load("shadowing.spock", &res.code, None)
        .unwrap_or_else(|err| panic!("{err:?}\n{}", res.code));
    Some(check(&program, &Options::exact()).outcome)
}

#[track_caller]
fn assert_violated(results: [MigrateResult; 2]) {
    for res in results {
        let found = outcome(&res);
        assert!(
            matches!(found, Some(Outcome::InvariantViolated { .. })),
            "{found:?} {:?}\n{}",
            res.typecheck_errors,
            res.code
        );
    }
}

/// For a set the importer cannot read, such as one of bound tags: refusing is as good as failing.
#[track_caller]
fn assert_not_passed(results: [MigrateResult; 2]) {
    for res in results {
        let found = outcome(&res);
        assert!(
            matches!(found, None | Some(Outcome::InvariantViolated { .. })),
            "{found:?}\n{}",
            res.code
        );
    }
}

#[test]
fn a_bound_name_is_not_the_tag_set_another_module_defines() {
    let inv = r#"Inv == \A Kinds \in {{"a"}} : msg \notin [type: Kinds, v: {2}] \cup [type: {"b"}, w: {5}]"#;
    let top = format!("Kinds == {{\"b\"}}\n{MSG}");
    assert_not_passed(migrated("TagSet", &format!("{MACHINE}\n{inv}"), &top));
}

#[test]
fn a_bound_name_is_not_the_tag_another_module_defines() {
    let inv = r#"Inv == \A TagA \in {"a"} : msg \notin [type: {TagA}, v: {2}] \cup [type: {"b"}, w: {5}]"#;
    let top = format!("TagA == \"b\"\n{MSG}");
    assert_not_passed(migrated("TagItem", &format!("{MACHINE}\n{inv}"), &top));
}

#[test]
fn a_bound_name_is_not_the_record_set_another_module_defines() {
    let inv = r#"Inv == \A S \in { {[type |-> "a", v |-> 2]} } : msg \notin S"#;
    let top = format!("S == [type: {{\"b\"}}, w: {{5}}]\n{MSG}");
    assert_violated(migrated("RecordSet", &format!("{MACHINE}\n{inv}"), &top));
}

#[test]
fn an_unfolded_definition_is_not_captured_by_a_bound_name() {
    let base = format!(
        "{MACHINE}\n{}\n{}",
        r#"LOCAL K == {"a"}"#, r#"S == [type: K, v: {2}] \cup [type: {"b"}, w: {5}]"#
    );
    let top = format!("{MSG}\n{}", r#"Inv == \A K \in {{"b"}} : msg \notin S"#);
    assert_violated(migrated("Capture", &base, &top));
}

#[test]
fn every_binder_may_reuse_a_name_from_another_module() {
    let base = r#"VARIABLE n
Quant == \A K \in {1, 2} : \E <<L, M>> \in {<<K, K>>} : L = M
Filter == {K \in {1, 2, 3} : K > 1}
Map == {K + 1 : K \in {1, 2}}
Func == [K \in {1, 2} |-> K * 2]
Pick == CHOOSE K \in {1, 2} : K > 1
Param(K, L) == K + L
Local == LET K == 2 M(L) == L + K IN M(K)
Range(n_) == {n_[K] : K \in DOMAIN n_}
Init == n = 0
Next == UNCHANGED n"#;
    let top = r#"K == 10
L == 20
M == 30
Inv == /\ Quant
       /\ Filter = {2, 3}
       /\ Map = {2, 3}
       /\ Func[2] = 4
       /\ Pick = 2
       /\ Param(1, 2) = 3
       /\ Local = 4
       /\ Range(Func) = {2, 4}
       /\ n < K"#;
    for res in migrated("Binders", base, top) {
        assert_eq!(outcome(&res), Some(Outcome::Ok), "{}", res.code);
    }
}

/// Migrates a module that instances `sub` with its constant `X` given the variable `y`, which is 1.
fn instanced(name: &str, sub: &str, instance: &str, inv: &str) -> [MigrateResult; 2] {
    let sub_name = format!("{name}Sub");
    let sub = format!("EXTENDS Naturals, Sequences\nCONSTANT X\n{sub}");
    let top = format!(
        "EXTENDS Naturals, Sequences\nVARIABLE y\n{instance} {sub_name} WITH X <- y\n\
         Init == y = 1\nNext == UNCHANGED y\nInv == {inv}"
    );
    migrated_modules(name, &[(&sub_name, sub), (name, top)])
}

#[test]
fn a_with_expression_is_not_captured_by_an_operator_parameter() {
    let op = "Op(y) == X = y";
    assert_violated(instanced("Aliased", op, "Inst == INSTANCE", "Inst!Op(2)"));
    assert_violated(instanced("Unaliased", op, "INSTANCE", "Op(2)"));
}

#[test]
fn a_with_expression_is_not_captured_by_a_lambda_parameter() {
    // `X = 1` is there because a variable named only inside a `LAMBDA` is not yet translated.
    let op = "Op == X = 1 /\\ SelectSeq(<<2>>, LAMBDA y : X = y) # <<>>";
    assert_violated(instanced("Lambda", op, "Inst == INSTANCE", "Inst!Op"));
}

#[test]
fn unfolding_an_action_captures_no_argument() {
    // `Keep` assigns only part of the state, so it is inlined where `Next` calls it, and its
    // `LAMBDA` parameter would then capture the argument. TLC accepts the spec and violates `Inv`.
    let base = r#"EXTENDS Naturals, Sequences
VARIABLES x, z
Keep(v) == x' = SelectSeq(Append(Append(x, 1), 2), LAMBDA y : y = v)"#;
    let top = r#"EXTENDS Base
Init == x = <<>> /\ z = 0
Next == (\E y \in {1} : z = 0 /\ Keep(y) /\ z' = y) \/ UNCHANGED <<x, z>>
Inv == Len(x) # 1"#;
    let modules = [("Base", base.to_string()), ("Argument", top.to_string())];
    assert_violated(migrated_modules("Argument", &modules));
}

#[test]
fn unfolding_an_action_captures_no_variable() {
    let base = r#"EXTENDS Naturals, Sequences
VARIABLES x, y_a, z
Keep(v) == x' = IF v = 1 THEN SelectSeq(Append(Append(x, 1), 2), LAMBDA y : y = y_a) ELSE <<>>"#;
    let top = r#"EXTENDS Base
Init == x = <<>> /\ y_a = 2 /\ z = 0
Next == (\E y \in {1} : z = 0 /\ Keep(y) /\ z' = y /\ UNCHANGED y_a) \/ UNCHANGED <<x, y_a, z>>
Inv == Len(x) # 1"#;
    let modules = [("Base", base.to_string()), ("LambdaYa", top.to_string())];
    assert_violated(migrated_modules("LambdaYa", &modules));
}

#[test]
fn unfolding_an_action_captures_no_other_binder() {
    let base = r#"EXTENDS Naturals
VARIABLES x, z
Keep(v) == x' = IF \E y, y_a \in {v, 2} : y < y_a THEN 1 ELSE 0"#;
    let top = r#"EXTENDS Base
Init == x = 0 /\ z = 0
Next == (\E y \in {1} : z = 0 /\ Keep(y) /\ z' = y) \/ UNCHANGED <<x, z>>
Inv == x # 1"#;
    let modules = [("Base", base.to_string()), ("Siblings", top.to_string())];
    assert_violated(migrated_modules("Siblings", &modules));
}

#[test]
fn unfolding_an_action_makes_no_name_that_a_definition_has() {
    // `Keep` never mentions `y_a`, a record set that another module could define.
    let base = r#"EXTENDS Naturals
VARIABLES x, z, msg
y_a == [type : {"b"}, w : {5}]
Keep(v) == x' = IF \A y \in {{[type |-> "a", w |-> v]}} : msg \notin y THEN 1 ELSE 0"#;
    let top = r#"EXTENDS Base
Init == x = 0 /\ z = 0 /\ msg = [type |-> "a", w |-> 1]
Next == (\E y \in {1} : z = 0 /\ Keep(y) /\ z' = y /\ UNCHANGED msg) \/ UNCHANGED <<x, z, msg>>
Inv == z = 0 \/ x # 0"#;
    let modules = [("Base", base.to_string()), ("Unmentioned", top.to_string())];
    assert_violated(migrated_modules("Unmentioned", &modules));
}

#[test]
fn a_name_with_a_double_underscore_is_accepted() {
    // `foo_!sub` is read as `foo__sub`.
    let sub = "sub == 1".to_string();
    let top = "EXTENDS Naturals\nVARIABLE x\nfoo_ == INSTANCE SubMod\nfoo__submit == 1\n\
               Init == x = foo_!sub\nNext == UNCHANGED x\nInv == x = foo__submit"
        .to_string();
    for res in migrated_modules("AliasSub", &[("SubMod", sub), ("AliasSub", top)]) {
        assert_eq!(outcome(&res), Some(Outcome::Ok), "{:?}\n{}", res.typecheck_errors, res.code);
    }
}

#[test]
fn unfolding_an_action_captures_no_outer_binder() {
    let spec = r#"EXTENDS Naturals
VARIABLES x, z
Keep(v) == \E y \in {v} : x' = y
Init == x = 0 /\ z = 0
Next == \/ \E y \in {1} : \E y__sub \in {2} : z = 0 /\ Keep(y) /\ z' = y__sub
        \/ UNCHANGED <<x, z>>
Inv == z # 2"#;
    assert_violated(single(spec));
}

// The emitted code puts some conjuncts inside a binder that stands beside them in TLA+: an `\E` or a
// `LET` over the other conjuncts of an action, and an `\E` over the rest of `Init`. Where such a
// conjunct uses the same name for something else, the binder gets a new one.

#[test]
fn an_exists_widened_over_another_keeps_both_apart() {
    let spec = r#"EXTENDS Naturals
VARIABLES x, z
Init == x = 0 /\ z = 0
Next == \/ x = 0 /\ (\E w \in {1} : x' = w) /\ (\E w \in {2} : z' = w)
        \/ UNCHANGED <<x, z>>
Inv == x = 0 \/ x = z"#;
    assert_violated(single(spec));
}

#[test]
fn an_exists_widened_over_init_keeps_both_apart() {
    let spec = r#"EXTENDS Naturals
VARIABLES x, z
Init == (\E w \in {1} : x = w) /\ (\E w \in {2} : z = w)
Next == UNCHANGED <<x, z>>
Inv == x = z"#;
    assert_violated(single(spec));
}

#[test]
fn a_let_widened_over_another_keeps_both_apart() {
    let spec = r#"EXTENDS Naturals
VARIABLES x, z
Init == x = 0 /\ z = 0
Next == \/ x = 0 /\ (LET w == 1 IN x' = w) /\ (LET w == 2 IN z' = w)
        \/ UNCHANGED <<x, z>>
Inv == x = 0 \/ x = z"#;
    assert_violated(single(spec));
}

#[test]
fn a_let_moved_ahead_of_an_if_keeps_both_apart() {
    let spec = r#"EXTENDS Naturals
VARIABLES x, z, u
Init == x = 0 /\ z = 0 /\ u = 0
Next == \/ /\ x = 0
           /\ LET w == 1 IN z' = w
           /\ LET w == 2 IN u' = w
           /\ IF z' = u' THEN x' = 1 ELSE x' = 2
        \/ UNCHANGED <<x, z, u>>
Inv == z # 1"#;
    assert_violated(single(spec));
}

#[test]
fn two_actions_that_bind_one_name_keep_it_apart() {
    let spec = |inv: &str| {
        format!(
            r#"EXTENDS Naturals
VARIABLES x, z
Act1(v) == \E y \in {{v}} : x' = y
Act2(v) == \E y \in {{v + 1}} : z' = y
Init == x = 0 /\ z = 0
Next == (\E y \in {{1}} : x = 0 /\ Act1(y) /\ Act2(y)) \/ UNCHANGED <<x, z>>
Inv == {inv}"#
        )
    };
    assert_violated(single(&spec("x = 0 \\/ x = z")));
    for res in single(&spec("x = 0 \\/ x # z")) {
        assert_eq!(outcome(&res), Some(Outcome::Ok), "{}", res.code);
    }
}

#[test]
fn a_let_beside_one_that_is_moved_keeps_its_binder() {
    // The second `LET` reads the `w` of `\E` in a definition, and the `LET` of `Op1` moves ahead of it.
    assert_violated(single(
        r#"EXTENDS Naturals
VARIABLES x, z, u
Op1 == LET w == 1 IN z' = w
Init == x = 0 /\ z = 0 /\ u = 0
Next == \/ \E w \in {10} : /\ x = 0
                         /\ Op1
                         /\ (LET a == w + 1 IN u' = a)
                         /\ IF z' = u' THEN x' = 1 ELSE x' = 2
        \/ UNCHANGED <<x, z, u>>
Inv == u # 11"#,
    ));
}

#[test]
fn binders_that_differ_only_in_case_are_two_over_a_tagged_set() {
    // `m` and `M` are one Spock name.
    assert_violated(single(
        r#"EXTENDS Naturals
VARIABLES msgs, x, z
Init == msgs = {[type |-> "1a", v |-> 1], [type |-> "1a", v |-> 2], [type |-> "1b", w |-> 0]}
        /\ x = 0 /\ z = 0
Next == \/ /\ x = 0
           /\ (\E m \in msgs : m.type = "1a" /\ x' = m.v)
           /\ (\E M \in msgs : M.type = "1a" /\ z' = M.v)
           /\ UNCHANGED msgs
        \/ UNCHANGED <<msgs, x, z>>
Inv == x = 0 \/ x = z"#,
    ));
}

#[test]
fn binders_that_differ_only_in_case_are_two_over_a_split_set() {
    // `msgs` starts empty, so optimization splits it by tag.
    assert_violated(single(
        r#"EXTENDS Naturals
VARIABLES msgs, x, z
Init == msgs = {} /\ x = 0 /\ z = 0
Send1a(v) == msgs' = msgs \cup {[type |-> "1a", v |-> v]} /\ UNCHANGED <<x, z>>
Send1b(w) == msgs' = msgs \cup {[type |-> "1b", w |-> w]} /\ UNCHANGED <<x, z>>
Pick == /\ x = 0
        /\ (\E m \in msgs : m.type = "1a" /\ x' = m.v)
        /\ (\E M \in msgs : M.type = "1a" /\ z' = M.v)
        /\ UNCHANGED msgs
Next == Send1a(1) \/ Send1a(2) \/ Send1b(0) \/ Pick \/ UNCHANGED <<msgs, x, z>>
Inv == x = 0 \/ x = z"#,
    ));
}

#[test]
fn binders_that_differ_only_in_case_are_two_over_two_tags() {
    // Without the case collision, `main` refused this one by accident.
    assert_violated(single(
        r#"EXTENDS Naturals
VARIABLES msgs, x, z
Init == msgs = {[type |-> "1a", v |-> 1], [type |-> "1b", w |-> 2]} /\ x = 0 /\ z = 0
Next == \/ /\ x = 0
           /\ (\E m \in msgs : m.type = "1a" /\ x' = m.v)
           /\ (\E M \in msgs : M.type = "1b" /\ z' = M.w)
           /\ UNCHANGED msgs
        \/ UNCHANGED <<msgs, x, z>>
Inv == x = 0"#,
    ));
}

#[test]
fn a_binder_is_not_the_name_made_for_a_record_field() {
    // Matching `m` against its variant names the field `v` `m_v`.
    assert_violated(single(
        r#"EXTENDS Naturals
VARIABLES msgs, x
Init == msgs = {[type |-> "1a", v |-> 1], [type |-> "1b", w |-> 0]} /\ x = 0
Next == \/ \E m_v \in {5} : \E m \in msgs :
              m.type = "1a" /\ x = 0 /\ x' = m.v + m_v /\ UNCHANGED msgs
        \/ UNCHANGED <<msgs, x>>
Inv == x # 6"#,
    ));
}

// File migration inlines higher-order and parameterized LET operators before emission.
fn inlined(name: &str, inv: &str) -> [MigrateResult; 2] {
    let spec = format!(
        r#"EXTENDS Naturals
VARIABLE x
Apply(F(_), S) == \A a \in S : F(a)
Init == x = 1
Next == UNCHANGED x
Inv == {inv}"#
    );
    migrated_modules(name, &[(name, spec)])
}

#[test]
fn inlining_keeps_the_callers_bound_name() {
    let inv = r"\E a \in {1} : Apply(LAMBDA b : a = b, {2})";
    assert_violated(inlined("CaptureLambda", inv));
    for res in inlined("Negated", &format!("~({inv})")) {
        assert_eq!(outcome(&res), Some(Outcome::Ok), "{}", res.code);
    }
    assert_violated(inlined("CaptureLet", r"\E a \in {1} : LET Eq(b) == a = b IN Apply(Eq, {2})"));
}

#[test]
fn inlining_nested_calls_keeps_each_operators_binder() {
    assert_violated(inlined("Nested", r"Apply(LAMBDA b : Apply(LAMBDA c : b = c, {2}), {1})"));
}

#[test]
fn inlining_a_local_operator_keeps_the_arguments_bound_name() {
    assert_violated(inlined(
        "LocalCall",
        r"LET Eq(b) == \A a \in {2} : a = b IN \E a \in {1} : Eq(a)",
    ));
}
