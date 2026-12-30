use crate::source_certificate::grade::tests::*;

fn models() -> String {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../formal/experimental/f0/frontend/v11/controls/empty_init/cases.spock"
    );
    std::fs::read_to_string(path).expect("read empty_init cases.spock")
}

fn audit(name: &str, position: usize) -> Initializer {
    let empty = || Target { kind: Kind::EmptyInit, name: None };
    Initializer {
        model: name.into(),
        statement: "EmptyInitStatementV11.Claim".into(),
        scope: scope(position),
        proof: Proof {
            statement: "GradeStatementV11.Claim".into(),
            request: "sent".into(),
            slot: None,
            grade: Grade {
                position,
                expected: empty(),
                actual: empty(),
                matched: true,
                setting: None,
                occurrence: None,
            },
        },
    }
}

#[test]
fn a_typed_ordinary_match_is_not_enough() {
    let models = models();
    let report =
        |name: &str| ordinary(&loaded(&models, name).model, FiniteBudget::new(LIMIT, u64::MAX));
    for name in ["empty", "assumed", "filtered_zero", "constraint_empty", "excluded"] {
        let found = report(name);
        assert!(matches!(checked_verdict(&Expect::EmptyInit, &found), Verdict::Matched));
        assert_eq!(zero_candidates(&found), name != "excluded", "{name}");
    }
    for name in [
        "admitted",
        "fault",
        "disabled_then_fault",
        "late_fault",
        "earlier_violation",
        "contradicted",
        "masked_fault",
        "assumption_fault",
        "constraint_fault",
        "with_property",
    ] {
        assert!(!zero_candidates(&report(name)), "{name}");
    }
    for alter in [
        (|r: &mut Report| r.generated = 1) as fn(&mut Report),
        |r| r.distinct = 1,
        |r| r.depth = 1,
        |r| r.distinct_by_depth.push(0),
        |r| r.unchecked.push("duty".into()),
    ] {
        let mut found = report("empty");
        alter(&mut found);
        assert!(!zero_candidates(&found));
    }
    for other in [ErrorKind::Undefined, ErrorKind::Internal, ErrorKind::Budget, ErrorKind::Limit] {
        let mut found = report("empty");
        let Outcome::Error { kind, .. } = &mut found.outcome else { panic!("expected error") };
        *kind = other; // Keep the very same diagnostic.
        assert!(!zero_candidates(&found));
    }
}

#[test]
fn only_the_original_request_model_and_complete_inherited_scope_bind() {
    let models = models();
    let case = loaded(&models, "empty");
    let binds = |job: &Initializer| job.binds(&case.model, &case.graph, "sent");
    let original = audit("empty", 2);
    assert!(binds(&original));
    assert!(!original.binds(&case.model, &case.graph, "stale"));
    assert!(!binds(&audit("shifted", 3)));
    assert!(!binds(&audit("empty", 3)));
    for alter in [
        (|a: &mut Initializer| a.statement = "SourceStatementV11.Claim".into())
            as fn(&mut Initializer),
        |a| a.proof.statement = a.statement.clone(),
        |a| a.proof.slot = Some(0),
        |a| a.proof.grade.actual.kind = Kind::Ok,
        |a| a.proof.grade.matched = false,
        |a| a.proof.grade.expected.name = Some("empty_init".into()),
        |a| a.proof.grade.setting = Some("expect".into()),
        |a| a.proof.grade.occurrence = Some(Place { position: 2, index: 0 }),
        |a| a.scope.omitted.push(("properties".into(), 3)),
        |a| a.scope.pending.push((0, vec![], vec![])),
    ] {
        let mut changed = audit("empty", 2);
        alter(&mut changed);
        assert!(!binds(&changed));
    }
    for name in ["with_fairness", "with_property", "want_ok", "want_invariant"] {
        let other = loaded(&models, name);
        assert!(!audit(name, 2).binds(&other.model, &other.graph, "sent"), "{name}");
    }
    let filtered = loaded(&models, "filtered_zero");
    let mut job = audit("filtered_zero", 2);
    assert!(!job.binds(&filtered.model, &filtered.graph, "sent"));
    job.scope.constraints.push(("constraints".into(), 3));
    assert!(job.binds(&filtered.model, &filtered.graph, "sent"));
    job.scope.constraints[0].1 = 2;
    assert!(!job.binds(&filtered.model, &filtered.graph, "sent"));
}

#[test]
fn the_private_audit_and_exact_wire_shape_are_both_required() {
    let wire = serde_json::to_vec(&audit("empty", 2)).unwrap();
    let swapped = serde_json::to_vec(&audit("shifted", 3)).unwrap();
    assert!(Initializer::read(&wire, &wire).is_some());
    assert!(Initializer::read(&wire, &swapped).is_none());
    let mut malformed: serde_json::Value = serde_json::from_slice(&wire).unwrap();
    malformed["proof"].as_object_mut().unwrap().remove("slot");
    let missing = serde_json::to_vec(&malformed).unwrap();
    assert!(Initializer::read(&missing, &missing).is_none());
    malformed["proof"]["slot"] = json!(null);
    malformed["receipt"] = json!({});
    let extra = serde_json::to_vec(&malformed).unwrap();
    assert!(Initializer::read(&extra, &extra).is_none());
}

#[test]
fn an_empty_expectation_mismatch_requires_an_independent_projected_success() {
    let models = models();
    let case = loaded(&models, "admitted");
    let mismatch = || {
        let mut r = success();
        let g = &mut r.grade.as_mut().unwrap().grade;
        g.expected.kind = Kind::EmptyInit;
        g.matched = false;
        r
    };
    assert!(credited(mismatch(), &case));
    assert!(!credited(mismatch(), &loaded(&models, "empty")));
    assert!(!credited(mismatch(), &loaded(&models, "shifted_admitted")));
    let mut no_proof = mismatch();
    no_proof.attested.receipt = None;
    assert!(!credited(no_proof, &case));
    let mut stale = mismatch();
    stale.attested.receipt.as_mut().unwrap().request = "stale".into();
    assert!(!credited(stale, &case));
    let mut wrong = mismatch();
    wrong.grade.as_mut().unwrap().grade.actual.kind = Kind::EmptyInit;
    assert!(!credited(wrong, &case));
}

#[test]
fn a_second_read_cannot_swap_an_import_or_a_missing_module() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("import.spock");
    let name = path.to_str().unwrap();
    let prior = Imports::default();
    assert!(prior.identity(name).is_err());
    std::fs::write(&path, "first").unwrap();
    assert!(prior.identity(name).is_err());
    let current = Imports::default();
    assert_eq!(current.identity(name).unwrap(), Disk.identity(name).unwrap());
    assert_eq!(current.read(name).unwrap(), "first");
    std::fs::write(&path, "second").unwrap();
    assert_eq!(current.read(name).unwrap(), "first");
    assert_eq!(Disk.read(name).unwrap(), "second");
}
