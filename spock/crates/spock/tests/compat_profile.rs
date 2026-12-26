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

fn assert_covers_refused(args: &[&str], abstract_model: bool) {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("goals.spock");
    let fork = include_str!("../../spock_engine/tests/fixtures/history_fork.spock");
    let source = fork
        .replace("action next(self)", "fn valid(self) -> Bool { self.n >= 0 } action next(self)")
        .replace("deadlock = false;", "deadlock = false; invariants = [State::valid];");
    let parameter = if abstract_model { "const BOUND: Int;" } else { "" };
    std::fs::write(&spec, format!("{parameter}\n{source}")).unwrap();
    let mut command = args.to_vec();
    command.extend(["--json", "--model", "m", spec.to_str().unwrap()]);
    let output = run(&command);
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    let report: serde_json::Value =
        serde_json::from_str(&stdout).unwrap_or_else(|_| panic!("{command:?}: {stdout} {stderr}"));
    assert_eq!(report["outcome"]["kind"], "error", "{command:?}: {report}");
    assert!(report["outcome"]["message"].as_str().unwrap().contains("covers goals"), "{report}");
    assert_eq!(output.status.code(), Some(150), "{command:?}: {stdout} {stderr}");
}

#[test]
fn explicit_check_refuses_unsearched_covers() {
    assert_covers_refused(&["check"], false);
}

#[test]
fn symbolic_check_refuses_covers_before_invoking_a_solver() {
    assert_covers_refused(&["check", "--symbolic"], false);
}

#[test]
fn prove_refuses_covers_before_invoking_a_solver() {
    assert_covers_refused(&["prove"], false);
}

#[test]
fn abstract_check_refuses_covers_before_automatic_proof() {
    assert_covers_refused(&["check"], true);
}

#[test]
fn single_model_checks_refuse_unsearched_covers() {
    assert_covers_refused(&["check", "--arms"], false);
    assert_covers_refused(&["check", "--cover", "guards"], false);
    assert_covers_refused(&["check", "--cover", "guards", "--walk-seed", "1"], false);
}

#[test]
fn contract_feasibility_refuses_unsearched_covers() {
    let output = run(&[
        "check",
        "--contract-feasibility",
        "--model",
        "m",
        "crates/spock_engine/tests/fixtures/history_fork.spock",
    ]);
    assert_eq!(output.status.code(), Some(150));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("covers goals"), "{stderr}");
}
