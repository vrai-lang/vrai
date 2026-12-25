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

#[cfg(feature = "experimental-source-certificate")]
#[test]
fn a_model_the_ordinary_check_rejects_gets_no_verdict() {
    for (source, model, why) in [
        #[cfg(not(feature = "experimental-struct-lets"))]
        ("spock/examples/order_pipeline.spock", "validated_orders", "struct patterns"),
        #[cfg(not(feature = "experimental-struct-lets"))]
        ("spock/examples/order_pipeline.spock", "unchecked_discount", "struct patterns"),
        ("spock/examples/escrow_ghost.spock", "conserved_escrow", "ghost fields"),
        ("spock/examples/escrow_ghost.spock", "leaked_fee", "ghost fields"),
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

/// Runs with a checker that is this Python program. It cannot say anything that the binary believes, so what the
/// reasons tell is which of the two ended the run. Gives the output and what the checker left in `dir`.
#[cfg(all(unix, feature = "experimental-source-certificate"))]
fn with_checker(dir: &std::path::Path, program: &str, limits: &[&str]) -> std::process::Child {
    use std::os::unix::fs::PermissionsExt;
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).unwrap();
    std::fs::create_dir_all(dir.join("tmp")).unwrap();
    std::fs::write(dir.join("checker.py"), program).unwrap();
    let path = std::env::var("PATH").unwrap();
    let script =
        format!("#!/bin/sh\nPATH='{path}'\ncd '{0}'\nexec python3 checker.py\n", dir.display());
    std::fs::write(bin.join("python3"), script).unwrap();
    std::fs::set_permissions(bin.join("python3"), std::fs::Permissions::from_mode(0o755)).unwrap();
    Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../.."))
        .args(["check", "spock/specs/lost_update.spock", "--model", "one_proc"])
        .arg("--experimental-source-certificate")
        .args(limits)
        .env("PATH", format!("{}:{path}", bin.display()))
        .env("TMPDIR", dir.join("tmp"))
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap()
}

/// The result, after a look that no process of the checker is left and no temporary file.
#[cfg(all(unix, feature = "experimental-source-certificate"))]
fn ended(dir: &std::path::Path, child: std::process::Child) -> (Option<i32>, Vec<u8>) {
    let output = child.wait_with_output().unwrap();
    let pids = std::fs::read_to_string(dir.join("pids")).unwrap();
    assert!(pids.split_whitespace().count() > 1, "the checker started nothing: {pids}");
    for pid in pids.split_whitespace() {
        let alive = Command::new("ps").args(["-o", "stat=", "-p", pid]).output().unwrap();
        let state = String::from_utf8(alive.stdout).unwrap();
        // One that has ended and waits for init to say so is no process any more.
        assert!(state.trim().is_empty() || state.starts_with('Z'), "{pid} is left: {state}");
    }
    let left: Vec<_> = std::fs::read_dir(dir.join("tmp")).unwrap().collect();
    assert!(left.is_empty(), "{left:?}");
    (output.status.code(), output.stdout)
}

/// It ignores the first signal, starts a process that does so too, and answers late or never.
#[cfg(all(unix, feature = "experimental-source-certificate"))]
const STUBBORN: &str = r#"
import json, os, pathlib, signal, subprocess, sys, tempfile, time
signal.signal(signal.SIGTERM, signal.SIG_IGN)
sys.stdin.buffer.read()
tempfile.mkdtemp()
other = subprocess.Popen([sys.executable, "-c", "HOLD; import time; time.sleep(600)"], stdout=subprocess.DEVNULL)
pathlib.Path("pids").write_text(f"{os.getpid()} {other.pid}")
SETUP
other.kill() if WAIT < 60 else None
print(json.dumps(dict(status="unverified", reason="the checker answered")))
"#;

#[cfg(all(unix, feature = "experimental-source-certificate"))]
fn stubborn(hold: &str, wait: u32, setup: bool) -> String {
    let marker = "marker = pathlib.Path(os.environ['SPOCK_SOURCE_SETUP'])";
    let wait_ = if setup {
        format!("{marker}; marker.touch(); time.sleep({wait}); marker.unlink()")
    } else {
        format!("time.sleep({wait})")
    };
    STUBBORN.replace("HOLD", hold).replace("SETUP", &wait_).replace("WAIT", &wait.to_string())
}

#[cfg(all(unix, feature = "experimental-source-certificate"))]
#[test]
fn a_run_at_a_limit_proves_nothing_and_leaves_no_process() {
    let large = "x = bytearray(b'x' * (400 << 20))";
    let (seconds, memory) = ("--experimental-source-seconds", "--experimental-source-memory");
    for (hold, wait, setup, limits, why) in [
        ("0", 600, false, [seconds, "2"], "not proven: the run reached its limit of 2 seconds"),
        (
            large,
            600,
            false,
            [memory, "300M"],
            "not proven: the run reached its limit of 300 MB of memory",
        ),
        // The same checkers under higher limits, so nothing but the limit ended those.
        ("0", 4, false, [seconds, "60"], "the checker answered"),
        (large, 4, false, [memory, "4G"], "the checker answered"),
        // What a checkout needs once has no limit of time.
        ("0", 4, true, [seconds, "2"], "the checker answered"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let begun = std::time::Instant::now();
        let child = with_checker(dir.path(), &stubborn(hold, wait, setup), &limits);
        let (code, said) = ended(dir.path(), child);
        assert!(begun.elapsed().as_secs() < 60, "{limits:?}");
        let record: serde_json::Value = serde_json::from_slice(&said).unwrap();
        let reason = record["result"]["reason"].as_str().unwrap();
        assert_eq!((code, &record["result"]["status"]), (Some(15), &"unverified".into()));
        assert!(reason.starts_with(why), "{limits:?}: {reason}");
    }
}

#[cfg(all(unix, feature = "experimental-source-certificate"))]
#[test]
fn a_run_that_is_interrupted_leaves_no_process() {
    let dir = tempfile::tempdir().unwrap();
    let child = with_checker(dir.path(), &stubborn("0", 600, false), &[]);
    while !std::fs::read_to_string(dir.path().join("pids")).is_ok_and(|pids| pids.contains(' ')) {
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    Command::new("kill").args(["-INT", &child.id().to_string()]).status().unwrap();
    let (code, said) = ended(dir.path(), child);
    assert_eq!((code, said.is_empty()), (Some(130), true));
}
