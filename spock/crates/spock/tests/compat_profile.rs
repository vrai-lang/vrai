//! The upstream-compatible profile marks every command that loads a model as unverified.
#![cfg(feature = "experimental-compat-profile")]

use std::{
    path::Path,
    process::{Command, Output},
};

const WARNING: &str = "experimental upstream-compatible profile";

fn run(args: &[&str]) -> Output {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let cache = tempfile::tempdir().expect("a temporary directory");
    Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(root)
        .env("SPOCK_CACHE_DIR", cache.path())
        .args(args)
        .output()
        .expect("spock runs")
}

fn stderr_of(args: &[&str]) -> String {
    let output = run(args);
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn check_warns_that_execution_is_unverified() {
    let stderr = stderr_of(&[
        "check",
        "--no-cache",
        "--ignore-expect",
        "--json",
        "--model",
        "unchecked_discount",
        "examples/order_pipeline.spock",
    ]);
    assert!(stderr.contains(WARNING) && stderr.contains("unverified"), "{stderr}");
}

#[test]
fn walk_warns_that_execution_is_unverified() {
    let stderr = stderr_of(&[
        "walk",
        "examples/order_pipeline.spock",
        "--model",
        "unchecked_discount",
        "--seed",
        "1",
        "--steps",
        "1",
        "--uniform",
        "--json",
    ]);
    assert!(stderr.contains(WARNING) && stderr.contains("unverified"), "{stderr}");
}

#[test]
fn the_warning_prints_once() {
    let stderr = stderr_of(&[
        "check",
        "--no-cache",
        "--ignore-expect",
        "--model",
        "validated_orders",
        "examples/order_pipeline.spock",
    ]);
    assert_eq!(stderr.matches(WARNING).count(), 1, "{stderr}");
}

fn check(file: &str, model: &str, code: i32) -> serde_json::Value {
    let output = run(&[
        "check",
        "--no-cache",
        "--ignore-expect",
        "--workers",
        "1",
        "--json",
        "--model",
        model,
        file,
    ]);
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert_eq!(
        output.status.code(),
        Some(code),
        "{model}: {stdout} {}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_str::<serde_json::Value>(&stdout).unwrap()["outcome"].take()
}

#[test]
fn compatible_examples_reach_search_and_report_real_violations() {
    for (file, safe, buggy, invariant) in [
        (
            "examples/generic_pipeline.spock",
            "calibrated_batch",
            "unclipped_gain",
            "State::within_limits",
        ),
        ("examples/escrow_ghost.spock", "conserved_escrow", "leaked_fee", "State::conserved"),
        (
            "examples/order_pipeline.spock",
            "validated_orders",
            "unchecked_discount",
            "State::non_negative_charge",
        ),
    ] {
        assert_eq!(check(file, safe, 0)["kind"], "ok", "{safe}");
        let outcome = check(file, buggy, 12);
        assert_eq!(outcome["kind"], "invariant", "{buggy}");
        assert_eq!(outcome["name"], invariant, "{buggy}");
    }
}

#[cfg(not(feature = "experimental-history-goals"))]
#[test]
fn ghost_support_does_not_silently_skip_cover_goals() {
    let outcome = check("crates/spock_engine/tests/fixtures/history_fork.spock", "m", 150);
    assert_eq!(outcome["kind"], "error");
    assert_eq!(outcome["message"], "spock check doesn't check covers goals in this build");
}
