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

/// From a single start the frontier doubles until the search runs out
/// of memory. Record any attempt to pass the unfinished search to the source checker.
#[cfg(all(unix, feature = "experimental-source-certificate"))]
fn memory_stop(source_memory: &str, engine_memory: &str, expected_mb: u64) {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    std::fs::write(
        root.join("tree.spock"),
        "struct State { n: Int }
impl State {
    action init() -> State { State { n: 1 } }
    action next(self) -> State { any bit in 0..=1 { State { n: self.n * 2 + bit } } }
}
model tree { init = State::init; next = State::next; }
",
    )
    .unwrap();
    let checker = root.join("python3");
    std::fs::write(&checker, "#!/bin/sh\ncat > request\nexit 1\n").unwrap();
    std::fs::set_permissions(&checker, std::fs::Permissions::from_mode(0o755)).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(root)
        .env("PATH", format!("{}:/bin:/usr/bin", root.display()))
        .env("SPOCK_MAX_MEMORY", engine_memory)
        .args(["check", "tree.spock", "--model", "tree", "--experimental-source-certificate"])
        .args(["--experimental-source-limit", &usize::MAX.to_string()])
        .args(["--experimental-source-memory", source_memory])
        .args(["--experimental-source-seconds", "30"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(15), "{output:?}");
    let record: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let result = &record["result"];
    assert_eq!(result["status"], "unverified", "{result}");
    assert!(result.get("receipt").is_none(), "{result}");
    assert!(!root.join("request").exists(), "checker started after memory stop: {result}");
    let reason = result["reason"].as_str().unwrap();
    assert!(reason.contains(&format!("{expected_mb} MB of memory")), "{reason}");
}

#[cfg(all(unix, feature = "experimental-source-certificate"))]
#[test]
fn finite_memory_stop_at_admission_names_the_limit() {
    // Even the initial state check exceeds this budget.
    memory_stop("64M", "1M", 1);
}

#[cfg(all(unix, feature = "experimental-source-certificate"))]
#[test]
fn finite_memory_stop_respects_the_tighter_engine_limit() {
    memory_stop("256M", "64M", 64);
}

#[cfg(all(unix, feature = "experimental-source-certificate"))]
#[test]
fn finite_memory_stop_respects_the_tighter_source_limit() {
    memory_stop("64M", "256M", 64);
}

/// Runs with a checker that is this Python program. It cannot say anything that the binary believes, so what the
/// reasons tell is which of the two ended the run. Gives the output and what the checker left in `dir`.
#[cfg(all(unix, feature = "experimental-source-certificate"))]
fn with_checker(dir: &std::path::Path, program: &str, limits: &[&str]) -> std::process::Child {
    checker_command(dir, program)
        .args(["check", "spock/specs/lost_update.spock", "--model", "one_proc"])
        .arg("--experimental-source-certificate")
        .args(limits)
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap()
}

#[cfg(all(unix, feature = "experimental-source-certificate"))]
fn checker_command(dir: &std::path::Path, program: &str) -> Command {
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
    let mut command = Command::new(env!("CARGO_BIN_EXE_spock"));
    command
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../.."))
        .env("PATH", format!("{}:{path}", bin.display()))
        .env("TMPDIR", dir.join("tmp"));
    command
}

#[cfg(all(unix, feature = "experimental-source-certificate"))]
mod source_certificate_receipts {
    // Only the external checker is substituted. Bind a fixed claim to the actual request,
    // even when the engine declined to propose it.
    const CHECKER: &str = r#"
import hashlib, json, os, pathlib, sys
data = sys.stdin.buffer.read()
pathlib.Path("request").write_bytes(data)
receipt = dict(request=hashlib.sha256(data).hexdigest())
if os.environ["CLAIM"] == "excluded":
    key = os.environ["FILTER"]
    proof = dict(constraints=[[key, 2]], invariant=0, trace=[dict(n=i) for i in range(3)])
    receipt.update(statement="ExcludedStatementV11.Claim", excluded_successor=proof)
    reply = dict(status="refuted-at-excluded-successor", engine="finite", states=3,
                 scope=dict(omitted=[], pending=[], constraints=proof["constraints"]),
                 failure=dict(excludedInvariant=dict(index=0)), excluded_successor=proof)
else:
    proof = dict(property=dict(position=3, index=0), bound="unbounded", strong=[False],
                 settings=[["fairness", 2], ["properties", 3]], holds=True)
    receipt.update(statement="FairReachStatementV11.Claim", fair_reach=proof)
    reply = dict(status="verified-full", engine="induction", fair_reach=proof)
print(json.dumps(dict(reply, receipt=receipt, semantics="v1.1")))
"#;

    const STATE: &str = "struct State { n: Int }
        impl State {
            action init() -> State { State { n: 0 } }
            action step(self) -> State { if self.n < 2 { State { n: self.n + 1 } } else { self } }
            action next(self) -> State { self.step() }
            action fault(self) -> State {
                if self.n == 0 { self.step() }
                else { any { self.step(), State { n: 1 / (self.n - 1) } } }
            }
            action decode(self, line: Int) -> State { self.step() }
            fn inside(self) -> Bool { self.n <= 1 }
            fn limit(self) -> Bool { self.n < 2 }
            fn allowed(self, next: State) -> Bool { next.n < 2 }
            fn admitted(self) -> Bool { self.n <= 2 }
            fn at1(self) -> Bool { self.n == 1 }
            fn reach() -> Temporal { possibly_fair(State::at1) }
        }";
    const EXCLUDED: &str =
        "next = State::next; constraints = [State::limit]; invariants = [State::inside];";
    const FAIR: &str =
        "next = State::next; fairness = [weakly_fair(State::step)]; properties = [State::reach];";

    fn check(prefix: &str, settings: &str, code: i32, status: &str) -> serde_json::Value {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("receipt.spock");
        let source = format!("{prefix}{STATE} model m {{ init = State::init; {settings} }}");
        std::fs::write(&file, source).unwrap();
        let output = super::checker_command(dir.path(), CHECKER)
            .env("CLAIM", if settings.contains("fairness") { "fair" } else { "excluded" })
            .env(
                "FILTER",
                if settings.contains("step_constraints") {
                    "step_constraints"
                } else {
                    "constraints"
                },
            )
            .arg("check")
            .arg(file)
            .args(["--model", "m", "--experimental-source-certificate"])
            .output()
            .unwrap();
        let record: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        let result = &record["result"];
        assert_eq!(output.status.code(), Some(code), "{settings}: {result}");
        assert_eq!(result["status"], status, "{settings}: {result}");
        if code == 15 {
            assert!(result["reason"].as_str().unwrap().contains("drift"), "{result}");
        }
        serde_json::from_slice(&std::fs::read(dir.path().join("request")).unwrap()).unwrap()
    }

    #[test]
    fn excluded_edges_can_fail_either_kind_of_constraint() {
        let request = check("", EXCLUDED, 1, "refuted-at-excluded-successor");
        assert_eq!(request["engine"]["excluded_invariant"], 0);
        check(
            "",
            &EXCLUDED.replace("constraints = [State::limit]", "step_constraints = State::allowed"),
            1,
            "refuted-at-excluded-successor",
        );
    }

    #[test]
    fn admitted_violation() {
        let request = check("", &EXCLUDED.replace("limit", "admitted"), 15, "unverified");
        assert!(request["engine"].get("excluded_invariant").is_none());
    }

    #[test]
    fn fault_sibling() {
        let request = check("", &EXCLUDED.replace("State::next", "State::fault"), 15, "unverified");
        assert!(request["engine"].get("excluded_invariant").is_none());
    }

    #[test]
    fn excluded_cannot_drop_an_explicit_expectation() {
        for expect in ["ok", "invariant(State::inside)"] {
            check("", &format!("{EXCLUDED} expect = {expect};"), 15, "unverified");
        }
    }

    #[test]
    fn full_claims_cannot_drop_trace_settings() {
        let request = check("", FAIR, 0, "verified-full");
        assert_eq!(request["fair_reach"]["property"]["position"], 3);
        for base in [FAIR, EXCLUDED] {
            for extra in [
                "log = State::decode;",
                "inputs = [State::step];",
                "inputs = [State::step]; environment = [];",
                "hidden = [];",
            ] {
                let request = check("", &format!("{base} {extra}"), 15, "unverified");
                assert!(request.get("fair_reach").is_none(), "{base} {extra}");
            }
        }
    }

    #[test]
    fn single_file_constants_leave_settings_in_place() {
        let prefix = "const LIMIT: Int = 1; ";
        check(prefix, FAIR, 0, "verified-full");
        check(prefix, EXCLUDED, 1, "refuted-at-excluded-successor");
    }

    #[test]
    fn bare_constraint_is_one_occurrence() {
        check(
            "",
            &EXCLUDED.replace("[State::limit]", "State::limit"),
            1,
            "refuted-at-excluded-successor",
        );
    }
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
        assert!(
            state.trim().is_empty() || state.starts_with('Z'),
            "{pid} is left: {state} after {}",
            String::from_utf8_lossy(&output.stdout)
        );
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

/// Whether each of these processes is gone within ten seconds. Those that are not are ended here.
#[cfg(all(unix, feature = "experimental-source-certificate"))]
fn all_gone(pids: &str) -> bool {
    let begun = std::time::Instant::now();
    loop {
        let left: Vec<_> = pids
            .split_whitespace()
            .filter(|pid| {
                let alive = Command::new("ps").args(["-o", "stat=", "-p", pid]).output().unwrap();
                let state = String::from_utf8(alive.stdout).unwrap();
                !state.trim().is_empty() && !state.starts_with('Z')
            })
            .collect();
        if left.is_empty() {
            return true;
        }
        if begun.elapsed().as_secs() >= 10 {
            Command::new("kill").arg("-9").args(&left).status().unwrap();
            return false;
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
}

/// What the file says once it is there. The program writes it in one step.
#[cfg(all(unix, feature = "experimental-source-certificate"))]
fn told(file: &std::path::Path) -> String {
    let begun = std::time::Instant::now();
    loop {
        if let Ok(text) = std::fs::read_to_string(file) {
            return text;
        }
        assert!(begun.elapsed().as_secs() < 60, "{} is not there", file.display());
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
}

/// The real check.py with another `check`. PREPARE comes before its `main`, and WORK is what it does with a request.
#[cfg(all(unix, feature = "experimental-source-certificate"))]
fn real_checker(prepare: &str, work: &str) -> String {
    r#"
import os, pathlib, subprocess, sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, "CLI")
import check
def tell(name, text):
    pathlib.Path(name + ".part").write_text(text)
    os.rename(name + ".part", name)
def alone():
    while os.getppid() == binary:
        time.sleep(0.01)
def stubborn():
    code = "import signal, time; signal.signal(signal.SIGTERM, signal.SIG_IGN); print(flush=True); time.sleep(600)"
    child = subprocess.Popen([sys.executable, "-c", code], stdout=subprocess.PIPE)
    child.stdout.readline()
    tell("pids", f"{os.getpid()} {child.pid}")
def work(*_):
    WORK
    return dict(status="unverified", reason="the checker answered")
binary = os.getppid()
check.check = work
PREPARE
check.main()
"#
    .replace("CLI", concat!(env!("CARGO_MANIFEST_DIR"), "/../../../formal/experimental/f0/frontend/cli"))
    .replace("PREPARE", prepare)
    .replace("WORK", work)
}

#[cfg(all(unix, feature = "experimental-source-certificate"))]
#[test]
fn a_killed_binary_leaves_no_process_that_ignores_the_first_signal() {
    for (what, work) in [
        ("check.py is at work", "stubborn(); time.sleep(600)"),
        ("check.py ends by itself at that moment", "stubborn(); alone()"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let mut child = with_checker(dir.path(), &real_checker("", work), &[]);
        let pids = told(&dir.path().join("pids"));
        child.kill().unwrap();
        child.wait().unwrap();
        assert!(all_gone(&pids), "{what}: a process is left");
    }
}

#[cfg(all(unix, feature = "experimental-source-certificate"))]
#[test]
fn a_binary_killed_while_the_checker_starts_leaves_no_run() {
    let dir = tempfile::tempdir().unwrap();
    let prepare = r#"tell("pids", str(os.getpid())); alone()"#;
    let program = real_checker(prepare, r#"tell("began", ""); time.sleep(600)"#);
    let mut child = with_checker(dir.path(), &program, &[]);
    let pids = told(&dir.path().join("pids"));
    child.kill().unwrap();
    child.wait().unwrap();
    assert!(all_gone(&pids), "check.py goes on without the binary");
    assert!(!dir.path().join("began").exists(), "the check began without the binary");
}
