use std::fs;
use std::path::Path;
use std::process::Command;

use vrai_audit::records::{
    Binder, Component, DeclarationRow, Level, ModuleRow, Name, Node, Payload, Records, Safety, Term,
};
use vrai_audit::{Change, Comparison, Difference, Inventory, Root, compare};

fn name(s: &str) -> Name {
    vec![Component::Text(s.into())]
}

fn constant(s: &str) -> Node {
    Node::Const(name(s), vec![])
}

fn sort() -> Term {
    vec![Node::Sort(Level::Zero)]
}

fn declaration(n: &str, ty: Term, body: Payload) -> DeclarationRow {
    (name("Cert"), name(n), vec![], false, ty, body)
}

fn definition(n: &str, body: Term) -> DeclarationRow {
    declaration(n, sort(), Payload::Definition(Safety::Safe, body))
}

fn inventory() -> Inventory {
    Inventory { version: 1, roots: vec![Root { module: name("Cert"), theorem: name("sound") }] }
}

struct Fixture {
    modules: Vec<ModuleRow>,
    declarations: Vec<DeclarationRow>,
}

fn fixture() -> Fixture {
    Fixture {
        modules: vec![
            (name("Core"), false, vec![], vec![]),
            (name("Cert"), true, vec![(name("Core"), false, true, false)], vec![]),
        ],
        declarations: vec![
            declaration("sound", vec![constant("Claim")], Payload::Theorem),
            definition("Claim", vec![constant("Fair")]),
            definition("Fair", sort()),
        ],
    }
}

impl Fixture {
    fn wire(&self) -> String {
        let mut wire = String::from("4.37.0\n");
        for module in &self.modules {
            wire.push_str(&serde_json::to_string(module).unwrap());
            wire.push('\n');
        }
        for decl in &self.declarations {
            wire.push_str(&serde_json::to_string(decl).unwrap());
            wire.push('\n');
        }
        wire
    }

    fn parse(&self) -> Records {
        Records::parse(&self.wire()).unwrap()
    }

    fn compare(&self, candidate: &Self) -> Comparison {
        compare(&self.parse(), &inventory(), &candidate.parse()).unwrap()
    }
}

fn changed(path: &[&str], change: Change) -> Option<Difference> {
    Some(Difference::Declaration { path: path.iter().map(|s| name(s)).collect(), change })
}

#[test]
fn statement_identity_omits_proofs_but_includes_reachable_definitions() {
    let base = fixture();
    let mut candidate = fixture();
    let wire = base.wire();
    // Positional wire forms from SpecFreeze. A proof edit has no slot here.
    assert!(wire.contains(r#"[["Cert"],["sound"],[],false,[["const",["Claim"],[]]],"theorem"]"#));
    assert!(wire.contains(r#"["definition","Lean.DefinitionSafety.safe",[["sort","zero"]]]"#));
    assert_eq!(base.compare(&candidate), Comparison { first: None, unreachable_changes: vec![] });

    let altered = vec![Node::Sort(Level::Succ(Box::new(Level::Zero)))];
    candidate.declarations[2] = definition("Fair", altered);
    assert_eq!(base.declarations[0], candidate.declarations[0]);
    assert_eq!(
        base.compare(&candidate).first,
        changed(&["sound", "Claim", "Fair"], Change::Definition)
    );
}

#[test]
fn shared_helper_uses_the_shortest_path_across_roots() {
    let mut selection = inventory();
    selection.roots.push(Root { module: name("Cert"), theorem: name("direct") });
    let mut base = fixture();
    let mut candidate = fixture();
    for input in [&mut base, &mut candidate] {
        input.declarations.push(declaration("direct", vec![constant("Fair")], Payload::Theorem));
    }
    candidate.declarations[2] = definition("Fair", vec![constant("other")]);
    candidate.declarations.push(definition("other", sort()));
    let result = compare(&base.parse(), &selection, &candidate.parse()).unwrap();
    assert_eq!(result.first, changed(&["direct", "Fair"], Change::Definition));
    assert!(result.unreachable_changes.is_empty());
}

#[test]
fn missing_roots_and_whole_line_truncation_have_paths() {
    let base = fixture();
    let mut candidate = fixture();
    candidate.declarations.remove(0);
    assert_eq!(base.compare(&candidate).first, changed(&["sound"], Change::Missing));
    let mut truncated = fixture();
    truncated.declarations.pop();
    assert_eq!(
        base.compare(&truncated).first,
        changed(&["sound", "Claim", "Fair"], Change::Missing)
    );
}

#[test]
fn selection_requires_unique_existing_baseline_theorems_in_the_named_module() {
    let base = fixture().parse();
    let mut selection = inventory();
    selection.roots.push(inventory().roots.remove(0));
    assert!(compare(&base, &selection, &base).unwrap_err().contains("duplicate"));
    selection.roots.pop();
    selection.roots[0].module = name("Core");
    assert!(compare(&base, &selection, &base).unwrap_err().contains("expected baseline theorem"));
    selection.roots[0].module = name("Cert");
    selection.roots[0].theorem = name("Claim");
    assert!(compare(&base, &selection, &base).unwrap_err().contains("expected baseline theorem"));
    selection.roots.clear();
    assert!(compare(&base, &selection, &base).is_err());
}

#[test]
fn unrelated_changes_are_separate_even_when_added_or_removed() {
    let mut base = fixture();
    let mut candidate = fixture();
    base.declarations.push(definition("other", sort()));
    assert_eq!(base.compare(&candidate).unreachable_changes, vec![name("other")]);
    assert_eq!(candidate.compare(&base).unreachable_changes, vec![name("other")]);
    candidate.declarations.push(definition("other", vec![constant("Claim")]));
    assert_eq!(
        base.compare(&candidate),
        Comparison { first: None, unreachable_changes: vec![name("other")] }
    );
}

#[test]
fn module_edge_flags_and_unused_axioms_are_pinned() {
    let base = fixture();
    let mut candidate = fixture();
    candidate.modules[1].2[0].3 = true;
    assert_eq!(base.compare(&candidate).first, Some(Difference::Module { name: name("Cert") }));
    let mut candidate = fixture();
    candidate.modules[0].3.push(name("newAxiom"));
    assert_eq!(base.compare(&candidate).first, Some(Difference::Module { name: name("Core") }));
    let mut duplicate = fixture();
    duplicate.modules.push(duplicate.modules[0].clone());
    assert!(Records::parse(&duplicate.wire()).unwrap_err().contains("duplicate module"));
}

fn recursor() -> Fixture {
    let mut input = fixture();
    input.declarations[1] = declaration(
        "Claim",
        sort(),
        Payload::Recursor(
            vec![name("T")],
            0,
            0,
            1,
            1,
            false,
            vec![(name("mk"), 0, vec![constant("Fair")])],
        ),
    );
    input.declarations.push(declaration(
        "T",
        sort(),
        Payload::Inductive(vec![name("T")], vec![name("mk")], 0, 0, 0, false, false),
    ));
    let ctor = Payload::Constructor(name("T"), 0, 0, 0);
    input.declarations.push(declaration("mk", vec![constant("T")], ctor));
    input
}

#[test]
fn follows_recursor_rules_and_mutual_cycles() {
    let base = recursor();
    let mut candidate = recursor();
    assert_eq!(base.compare(&candidate).first, None);
    candidate.declarations[2] = definition("Fair", vec![constant("T")]);
    assert_eq!(
        base.compare(&candidate).first,
        changed(&["sound", "Claim", "Fair"], Change::Definition)
    );
    if let Payload::Recursor(_, _, _, _, _, _, rules) = &mut candidate.declarations[1].5 {
        rules[0].2 = sort();
    }
    assert_eq!(base.compare(&candidate).first, changed(&["sound", "Claim"], Change::Recursor));
    let mut no_ctor = recursor();
    no_ctor.declarations.pop();
    assert_eq!(base.compare(&no_ctor).first, changed(&["sound", "Claim", "mk"], Change::Missing));
}

#[test]
fn names_keep_numbers_text_and_quoted_dots_distinct() {
    let mut base = fixture();
    let mut qualified = name("a.b");
    qualified.push(Component::Number(7));
    base.declarations[1] = definition("Claim", vec![Node::Const(qualified.clone(), vec![])]);
    base.declarations[2].1 = qualified;
    assert_eq!(base.compare(&base).first, None);
    for replacement in [
        vec![Component::Text("a.b".into()), Component::Text("7".into())],
        vec![Component::Text("a".into()), Component::Text("b".into()), Component::Number(7)],
    ] {
        let mut candidate = fixture();
        let reference = Node::Const(replacement.clone(), vec![]);
        candidate.declarations[1] = definition("Claim", vec![reference]);
        candidate.declarations[2].1 = replacement;
        assert_eq!(
            base.compare(&candidate).first,
            changed(&["sound", "Claim"], Change::Definition)
        );
    }
}

#[test]
fn projections_under_binders_and_opaque_bodies_reach_helpers() {
    let opaque = || {
        let mut input = fixture();
        input.declarations[1].5 = Payload::Opaque(vec![
            Node::Sort(Level::Param(name("u"))),
            Node::Bound(0),
            Node::Proj(name("Fair"), 0, 1),
            Node::Lam(vec![], Binder::Implicit, 0, 2),
        ]);
        input
    };
    let mut candidate = opaque();
    candidate.declarations.pop();
    assert_eq!(
        opaque().compare(&candidate).first,
        changed(&["sound", "Claim", "Fair"], Change::Missing)
    );
}

#[test]
fn no_rounding_of_large_natural_literals() {
    let value = "1234567890123456789012345678901234567890";
    let literal = Node::Nat(serde_json::from_str(value).unwrap());
    let mut base = fixture();
    base.declarations[2] = definition("Fair", vec![literal]);
    let wire = base.wire().replace(value, &format!("{value}1"));
    let result = compare(&base.parse(), &inventory(), &Records::parse(&wire).unwrap()).unwrap();
    assert_eq!(result.first, changed(&["sound", "Claim", "Fair"], Change::Definition));
}

#[test]
fn rejects_bad_tags_arities_child_indices_duplicates_and_truncation() {
    let wire = fixture().wire();
    let mut duplicate = fixture();
    duplicate.declarations.push(definition("Claim", sort()));
    assert!(Records::parse(&duplicate.wire()).unwrap_err().contains("duplicate declaration"));
    for bad in [
        wire.replace("4.37.0", "version"),
        wire.replace('\n', "\r\n"),
        wire.replacen("]\n", "]\r\n", 1),
        wire.replace("theorem", "proof"),
        wire.replace(r#""Lean.DefinitionSafety.safe""#, r#"{"Lean.DefinitionSafety.safe":null}"#),
        wire.replace(r#""theorem""#, r#"["theorem",false]"#),
        wire.replace(r#"["sort","zero"]"#, r#"["sort","zero",0]"#),
        wire.replace(r#"["sort","zero"]"#, r#"["app",0,1]"#),
        wire.replace(r#"["sort","zero"]"#, r#"["nat",1.1]"#),
        wire.replace(r#"["sort","zero"]"#, r#"["sort","zero"],["sort","zero"]"#),
        wire.trim_end().to_owned(),
        format!("{}\n", &wire[..wire.len() - 4]),
    ] {
        assert!(Records::parse(&bad).is_err(), "accepted {bad}");
    }
}

#[test]
fn a_different_lean_release_is_a_difference() {
    let candidate = Records::parse(&fixture().wire().replace("4.37.0", "4.37.1")).unwrap();
    let result = compare(&fixture().parse(), &inventory(), &candidate).unwrap();
    assert_eq!(
        result.first,
        Some(Difference::Version { expected: [4, 37, 0], actual: [4, 37, 1] })
    );
}

#[test]
fn cli_never_promotes_a_record_match_or_uses_candidate_side_inputs() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let candidate = root.join("candidate");
    fs::create_dir(&candidate).unwrap();
    fs::write(root.join("baseline"), fixture().wire()).unwrap();
    fs::write(root.join("inventory"), serde_json::to_vec(&inventory()).unwrap()).unwrap();
    fs::write(candidate.join("records"), fixture().wire()).unwrap();
    fs::write(candidate.join("audit"), "sorryAx").unwrap();
    let run = |args: &[&str], code| {
        let out = Command::new(env!("CARGO_BIN_EXE_vrai"))
            .current_dir(&candidate)
            .args(["audit", "--baseline", "../baseline", "--inventory", "../inventory"])
            .args(["--records", "records"])
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        String::from_utf8(out.stdout).unwrap()
    };
    let text = run(&[], 2);
    assert!(text.contains("Incomplete") && text.contains("replay") && text.contains("axiom check"));
    let mut changed = fixture();
    changed.declarations[2] = definition("Fair", vec![constant("Claim")]);
    fs::write(candidate.join("records"), changed.wire()).unwrap();
    fs::write(candidate.join("baseline"), changed.wire()).unwrap();
    fs::write(candidate.join("inventory"), b"{}").unwrap();
    let json: serde_json::Value = serde_json::from_str(&run(&["--json"], 1)).unwrap();
    assert_eq!(json["status"], "rejected");
    assert_eq!(json["comparison"]["first"]["path"][2][0], "Fair");
    assert_ne!(json["baseline_sha256"], json["records_sha256"]);
    fs::write(candidate.join("records"), b"4.37.0").unwrap();
    assert!(run(&[], 1).contains("truncated"));
    fs::remove_file(root.join("inventory")).unwrap();
    assert!(run(&[], 2).contains("inventory"));
}

#[test]
fn review_reachable_missing_name() {
    let mut base = fixture();
    base.declarations.push(definition("Unused", sort()));
    let mut candidate = fixture();
    candidate.declarations[1] = definition("Claim", vec![constant("Unused")]);
    let result = base.compare(&candidate);
    assert_eq!(result.first, changed(&["sound", "Claim"], Change::Definition));
    assert_eq!(result.unreachable_changes, Vec::<Name>::new());
}

fn audit(dir: &Path, base: &Fixture, roots: &Inventory, records: &str) -> Command {
    fs::write(dir.join("baseline"), base.wire()).unwrap();
    fs::write(dir.join("inventory"), serde_json::to_vec(roots).unwrap()).unwrap();
    fs::write(dir.join("records"), records).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_vrai"));
    cmd.current_dir(dir)
        .args(["audit", "--baseline", "baseline", "--inventory", "inventory"])
        .args(["--records", "records"]);
    cmd
}

#[test]
fn review_trusted_setup_first() {
    let dir = tempfile::tempdir().unwrap();
    let mut incomplete = fixture();
    incomplete.declarations.pop();
    let empty = Inventory { version: 1, roots: vec![] };
    for (base, roots) in [(fixture(), empty), (incomplete, inventory())] {
        let mut cmd = audit(dir.path(), &base, &roots, "truncated");
        let out = cmd.arg("--json").output().unwrap();
        let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(2), "{report}");
        assert_eq!(report["stage"], "inventory");
        assert!(report["records_sha256"].is_null());
    }
}

#[test]
fn review_explicit_omissions() {
    let dir = tempfile::tempdir().unwrap();
    let mut cmd = audit(dir.path(), &fixture(), &inventory(), &fixture().wire());
    let text = cmd.output().unwrap();
    let json = cmd.arg("--json").output().unwrap();
    assert_eq!(text.status.code(), Some(2));
    assert_eq!(json.status.code(), Some(2));
    let report: serde_json::Value = serde_json::from_slice(&json.stdout).unwrap();
    let omissions = report["omissions"].as_array().unwrap();
    let output = String::from_utf8(text.stdout).unwrap();
    for item in ["theorem proof bodies absent from records", "P1 source drift check"] {
        assert!(omissions.iter().any(|v| v == item), "missing {item} in {omissions:?}");
        assert!(output.contains(item), "{output}");
    }
}

#[test]
fn review_write_failure_is_incomplete() {
    let dir = tempfile::tempdir().unwrap();
    for json in [false, true] {
        let mut cmd = audit(dir.path(), &fixture(), &inventory(), "truncated");
        if json {
            cmd.arg("--json");
        }
        assert_eq!(cmd.output().unwrap().status.code(), Some(1));
        // Use a read-only descriptor so the write fails without a pipe signal.
        let sink = fs::File::open(dir.path().join("records")).unwrap();
        let status = cmd.stdout(sink).status().unwrap();
        assert_eq!(status.code(), Some(2), "write failed with json={json}");
    }
}

#[test]
fn parse_disposable_records() {
    let path = std::env::var_os("VRAI_SPEC_FREEZE_SAMPLE");
    let sample = match &path {
        Some(path) => fs::read_to_string(path).unwrap(),
        None => fixture().wire(),
    };
    let parsed = Records::parse(&sample).unwrap();
    let modules = parsed.module_count();
    let declarations = parsed.declaration_count();
    assert_eq!(sample.lines().count(), 1 + modules + declarations);
    if path.is_none() {
        assert_eq!((modules, declarations), (2, 3));
        println!("fixture wire {}", serde_json::to_string(&sample).unwrap());
    }
    println!("parsed {modules} modules and {declarations} declarations");
}
