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
fn an_argument_is_not_captured_by_a_lambda_parameter_of_the_action_it_goes_into() {
    // `Keep` assigns only part of the state, so it is inlined where `Next` calls it.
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
fn a_binder_renamed_while_unfolding_an_action_captures_no_variable() {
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
fn a_binder_renamed_while_unfolding_an_action_captures_no_other_binder() {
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
fn a_binder_renamed_while_unfolding_an_action_is_not_read_as_a_definition() {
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
fn a_definition_may_not_have_a_name_that_unfolding_makes_up() {
    let spec = "---- MODULE Reserved ----\nVARIABLE x\ny__sub == 1\nInit == x = y__sub\n\
                Next == UNCHANGED x\n====\n";
    let refused = migrate_str(spec, None, &MigrateOptions::default()).map(|res| res.code);
    let why = refused.expect_err("the name is reserved");
    assert!(why.contains("`y__sub`"), "{why}");
}
