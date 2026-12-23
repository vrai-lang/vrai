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
    }
}
