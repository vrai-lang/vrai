use std::process::Command;

#[test]
fn experimental_scope_requires_explicit_certificate_mode() {
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .args(["check", "--experimental-allow-projection"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
}

#[cfg(not(feature = "experimental-source-certificate"))]
#[test]
fn certificate_flag_is_absent_from_default_builds() {
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .args(["check", "--experimental-source-certificate"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("unexpected argument"));
}

#[cfg(feature = "experimental-source-certificate")]
#[test]
fn explicit_options_never_fall_back_to_suite_grading() {
    for (extra, reason) in [
        (vec!["--symbolic"], "incompatible option symbolic"),
        (vec!["--model", "mc"], "one source file required"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_spock"))
            .args(["check", "--experimental-source-certificate"])
            .args(extra)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(15));
        let record: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(record["result"]["status"], "unverified");
        assert_eq!(record["result"]["reason"], reason);
        let profile = record["profile"].as_array().unwrap();
        assert!(profile.iter().any(|feature| feature == "experimental-ghost-carriers"));
    }
}

/// These stop before Lean starts, so they need no toolchain.
#[cfg(feature = "experimental-source-certificate")]
fn unverified(source: &str, model: &str, extra: &[&str]) -> String {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../..");
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(root)
        .args(["check", source, "--model", model, "--experimental-source-certificate"])
        .args(["--experimental-allow-projection"])
        .args(extra)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(15));
    let record: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(record["result"]["status"], "unverified");
    assert!(record["result"]["scope"].is_null());
    record["result"]["reason"].as_str().unwrap().to_owned()
}

#[cfg(all(feature = "experimental-source-certificate", not(feature = "experimental-struct-lets")))]
#[test]
fn a_model_the_ordinary_check_rejects_gets_no_verdict() {
    for (source, model, why) in [
        ("spock/examples/order_pipeline.spock", "validated_orders", "struct patterns"),
        ("spock/examples/order_pipeline.spock", "unchecked_discount", "struct patterns"),
        ("spock/examples/escrow_ghost.spock", "conserved_escrow", "struct patterns"),
        ("spock/examples/escrow_ghost.spock", "leaked_fee", "struct patterns"),
    ] {
        let reason = unverified(source, model, &[]);
        assert!(reason.starts_with("engine refused: ") && reason.contains(why), "{reason}");
    }
}

#[cfg(feature = "experimental-source-certificate")]
#[test]
fn a_malformed_hint_is_not_replaced_by_a_search() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("hint.json");
    for text in ["{", "null", "[]"] {
        std::fs::write(&file, text).unwrap();
        let hint = ["--experimental-source-hint", file.to_str().unwrap()];
        let reason = unverified("spock/specs/lost_update.spock", "one_proc", &hint);
        assert!(reason.starts_with("hint rejected: "), "{reason}");
    }
}
