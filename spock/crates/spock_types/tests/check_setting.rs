use spock_types::{
    Constants, Disk, Entry, Expect, SourceRoot, load_entry, load_entry_with_check_setting,
    load_parsed, load_parsed_with_check_setting,
};

fn entry<'a>(source: &'a str, root: &'a SourceRoot) -> Entry<'a> {
    Entry { path: "check.spock", source, root, files: &Disk }
}

const MODELS: &str = "
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: self.n + 1 } }
    fn small(self) -> Bool { self.n < 2 }
}
model base {
    init = State::init;
    next = State::next;
    invariants = [State::small];
    expect = invariant(State::small);
}
model disabled { ..base; check = false; }
model inherited { ..disabled; }
model enabled { ..inherited; check = true; }
model child { ..enabled; }
model broken { ..disabled; invariants = [State::missing]; }
model bad_expect { ..disabled; invariants = []; }
";

#[test]
fn ordinary_loaders_still_reject_both_values_and_their_descendants() {
    let root = SourceRoot::infer("check.spock");
    let entry = entry(MODELS, &root);
    let file = spock_syntax::parse(MODELS).unwrap();
    let covers = if cfg!(feature = "experimental-ghost-carriers") { "covers, " } else { "" };
    let message = format!(
        "a model has no setting check; it has init, next, assumptions, {covers}invariants, inductive, step_properties, constraints, step_constraints, properties, fairness, rankings, symmetry, view, deadlock, terminal, hidden, inputs, environment, log, expect, spec and refines"
    );
    for mode in [Constants::Bound, Constants::Abstract] {
        assert!(load_entry(entry, Some("base"), mode).unwrap().check);
        for name in ["disabled", "inherited", "enabled", "child"] {
            let errors = load_entry(entry, Some(name), mode).unwrap_err();
            assert_eq!(errors, load_parsed(&file, entry, Some(name), mode).unwrap_err());
            assert_eq!(errors.len(), 1);
            assert_eq!(errors[0].message, message);
        }
    }
}

#[test]
fn check_follows_the_selected_model_in_both_loaders() {
    let root = SourceRoot::infer("check.spock");
    let entry = entry(MODELS, &root);
    let file = spock_syntax::parse(MODELS).unwrap();
    for mode in [Constants::Bound, Constants::Abstract] {
        for (name, check) in [
            ("base", true),
            ("disabled", false),
            ("inherited", false),
            ("enabled", true),
            ("child", true),
        ] {
            let direct = load_entry_with_check_setting(entry, Some(name), mode).unwrap();
            let parsed = load_parsed_with_check_setting(&file, entry, Some(name), mode).unwrap();
            assert_eq!(direct.program, parsed.program);
            for loaded in [direct, parsed] {
                assert_eq!(loaded.check, check, "{name}");
                assert_eq!(loaded.expect, Expect::Invariant(Some("State::small".into())));
                assert_eq!(loaded.program.model.invariants.len(), 1);
                loaded.program.validate().unwrap();
            }
        }
    }
}

#[test]
fn disabled_siblings_still_validate_predicates_and_expectations() {
    let root = SourceRoot::infer("check.spock");
    let entry = entry(MODELS, &root);
    for (name, message) in [
        ("broken", "there's no function State::missing"),
        ("bad_expect", "State::small isn't one of the model's invariants"),
    ] {
        let errors =
            load_entry_with_check_setting(entry, Some(name), Constants::Bound).unwrap_err();
        assert_eq!(errors[0].message, message);
    }
    assert!(
        !load_entry_with_check_setting(entry, Some("disabled"), Constants::Bound).unwrap().check
    );
}

#[test]
fn check_preserves_constant_binding_and_assumptions_only_models() {
    let source = "const N: Int;
        fn valid() -> Bool { N > 0 }
        model m { assumptions = [valid]; check = false; }
        model concrete { ..m; const N = 1; }";
    let root = SourceRoot::infer("check.spock");
    let entry = entry(source, &root);
    let file = spock_syntax::parse(source).unwrap();
    let errors = load_entry_with_check_setting(entry, Some("m"), Constants::Bound).unwrap_err();
    assert_eq!(errors[0].message, "model m needs a value for N: `const N = ..;`");
    for (name, mode) in [("m", Constants::Abstract), ("concrete", Constants::Bound)] {
        let loaded = load_parsed_with_check_setting(&file, entry, Some(name), mode).unwrap();
        assert!(!loaded.check);
        assert!(loaded.program.model.assumptions_only);
        assert_eq!(loaded.program.model.assumptions.len(), 1);
        assert_eq!(loaded.program.consts[0].value.is_some(), mode == Constants::Bound);
        loaded.program.validate().unwrap();
    }
}

#[test]
fn check_does_not_supply_behavior_or_allow_state_settings_without_states() {
    let root = SourceRoot::infer("check.spock");
    for (settings, message) in [
        ("assumptions = [];", "model m needs `init = State::init;`"),
        (
            "assumptions = [valid]; deadlock = false;",
            "model m has no states without init and next, so its deadlock would check nothing",
        ),
        ("assumptions = [valid]; check = true;", "check is set twice"),
    ] {
        let source =
            format!("fn valid() -> Bool {{ true }} model m {{ check = false; {settings} }}");
        let errors = load_entry_with_check_setting(entry(&source, &root), None, Constants::Bound)
            .unwrap_err();
        assert_eq!(errors[0].message, message);
    }
}

#[test]
fn invalid_check_points_to_the_value() {
    for value in ["1", "\"false\"", "FLAG"] {
        let source = format!(
            "const FLAG: Bool = false;
             fn valid() -> Bool {{ true }}
             model m {{ assumptions = [valid]; check = {value}; }}"
        );
        let root = SourceRoot::infer("check.spock");
        let entry = entry(&source, &root);
        let errors = load_entry_with_check_setting(entry, None, Constants::Bound).unwrap_err();
        assert_eq!(errors.len(), 1);
        let error = &errors[0];
        assert_eq!(error.message, "check is `true` or `false`");
        assert_eq!(&source[error.span.lo as usize..error.span.hi as usize], value);
        assert_eq!(error.file, None);
    }
}

#[test]
fn disabling_keeps_the_program_and_symmetry_warning() {
    let source = "type P;
        struct State { p: P }
        impl State {
            action init() -> State { State { p: choose p: P { true } } }
            action next(self) -> State { self }
        }
        model m {
            type P = {a, b};
            init = State::init;
            next = State::next;
            symmetry = [P];
            check = false;
        }";
    // Keep every span identical, including the enclosing model's.
    let setting = "check = false;";
    let ordinary = source.replace(setting, &" ".repeat(setting.len()));
    let root = SourceRoot::infer("check.spock");
    let base = load_entry(entry(&ordinary, &root), None, Constants::Bound).unwrap();
    let loaded =
        load_entry_with_check_setting(entry(source, &root), None, Constants::Bound).unwrap();
    assert!(!loaded.check);
    assert_eq!(loaded.program, base.program);
    assert_eq!(loaded.warnings.len(), 1);
    assert_eq!(loaded.warnings[0].code, "symmetry-choose");
    assert_eq!(loaded.warnings[0].diagnostic, base.warnings[0].diagnostic);
}
