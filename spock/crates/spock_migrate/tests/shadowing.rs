//! A name bound in one module can be a definition in another. The importer reads both as one, and
//! must still tell them apart. TLC accepts every spec here; a single module binding a name it
//! defines is not TLA+.

use std::path::PathBuf;

use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, MigrateResult, migrate_file};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

const MSG: &str = r#"Msg == [type: {"a"}, v: {1, 2}] \cup [type: {"b"}, w: {1}]"#;

const MACHINE: &str = r#"VARIABLE msg
Init == msg = [type |-> "a", v |-> 2]
Next == msg' = [type |-> "b", w |-> 1]"#;

/// Migrates the module that `EXTENDS` `base`, with and without optimization.
fn migrated(name: &str, base: &str, top: &str) -> [MigrateResult; 2] {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("shadowing_{name}"));
    std::fs::create_dir_all(&dir).expect("a directory for the spec");
    let module = |m: &str, body: &str| format!("---- MODULE {m} ----\n{body}\n====\n");
    let write = |file: &str, text: &str| std::fs::write(dir.join(file), text).expect("the spec");
    write("Base.tla", &module("Base", &format!("EXTENDS Naturals\n{base}")));
    write(&format!("{name}.tla"), &module(name, &format!("EXTENDS Base\n{top}")));
    write(&format!("{name}.cfg"), CFG);
    [true, false].map(|optimize| {
        let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
        migrate_file(&dir.join(format!("{name}.tla")), None, &opts)
            .unwrap_or_else(|err| panic!("{name} must migrate: {err}"))
    })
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
            "{found:?}\n{}",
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
