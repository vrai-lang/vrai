//! End-to-end integration tests for `spockd`, `spock daemon`, `spock trace {check,gen,drive}`,
//! and hardened `spock mcp`.

use std::{
    fs,
    io::{BufRead as _, BufReader, Write as _},
    path::Path,
    process::{Command, Stdio},
};

use serde_json::{Value, json};
use spock_cli::daemon::{
    client::Client,
    protocol::{
        SessionChooseParams, SessionChooseResult, SessionFinishParams, SessionOpenParams,
        SessionOpenResult, SessionPushParams, SessionStepsParams, SessionStepsResult, StatusInfo,
        TraceCheckParams, TraceGenParams, TraceGenResult,
    },
};

const LEDGER_SPEC: &str = r#"
struct State {
    free: Int,
    held: Int,
    #ever_reserved: Bool,
}

impl State {
    action init() -> State {
        State { free: 2, held: 0, #ever_reserved: false }
    }

    action reserve(self) -> State {
        require self.free > 0;
        State {
            free: self.free - 1,
            held: self.held + 1,
            #ever_reserved: true,
        }
    }

    action release(self) -> State {
        require self.held > 0;
        State {
            ..self,
            free: self.free + 1,
            held: self.held - 1,
        }
    }

    action next(self) -> State {
        any {
            self.reserve(),
            self.release(),
        }
    }

    fn conserved(self) -> Bool {
        self.free >= 0
            && self.held >= 0
            && self.free + self.held == 2
            && (self.held > 0 ==> self.#ever_reserved)
    }
}

spec main {
    init = State::init;
    next = State::next;
}

model small {
    spec = main;
    invariants = [State::conserved];
}
"#;

fn spock_bin() -> &'static str {
    env!("CARGO_BIN_EXE_spock")
}

fn write_spec(dir: &Path) -> std::path::PathBuf {
    let p = dir.join("ledger.spock");
    fs::write(&p, LEDGER_SPEC).expect("write spec");
    p
}

#[test]
fn trace_gen_and_check_roundtrip_all_strategies() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let spec = write_transport_spec(tmp.path());
    roundtrip(tmp.path(), &spec);
}

#[test]
fn ghost_traces_follow_the_lowering_profile() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let spec = write_spec(tmp.path());
    match spock_types::load("ledger.spock", LEDGER_SPEC, Some("small")) {
        Ok(program) => {
            assert!(program.state_fields().iter().any(|f| f.name == "#ever_reserved"));
            roundtrip(tmp.path(), &spec);
        }
        Err(d) => {
            assert_eq!(d.message, "unsupported ghost fields");
            for strategy in ["coverage", "random", "bfs"] {
                let out = generate(&spec, strategy);
                assert_eq!(out.status.code(), Some(150));
                assert!(String::from_utf8_lossy(&out.stderr).contains(&d.message));
                assert!(out.stdout.is_empty(), "unexpected trace for {strategy}");
            }
        }
    }
}

fn generate(spec: &Path, strategy: &str) -> std::process::Output {
    Command::new(spock_bin())
        .args(["trace", "gen"])
        .arg(spec)
        .args([
            "--strategy",
            strategy,
            "--count",
            "1",
            "--steps",
            "10",
            "--seed",
            "42",
            "--no-daemon",
        ])
        .output()
        .expect("run spock trace gen")
}

fn roundtrip(dir: &Path, spec: &Path) {
    for strategy in ["coverage", "random", "bfs"] {
        let out = generate(spec, strategy);
        assert!(
            out.status.success(),
            "trace gen ({strategy}) failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let ndjson = String::from_utf8(out.stdout).expect("utf8");
        assert!(ndjson.lines().count() >= 2, "expected >=2 events for {strategy}, got:\n{ndjson}");
        // Ghost `#ever_reserved` must be omitted by default so traces match real implementations.
        assert!(!ndjson.contains("#ever_reserved"), "ghost field leaked into trace:\n{ndjson}");

        // Pipe generated NDJSON into `spock trace check <spec> -` and verify 100% conformance!
        let mut child = Command::new(spock_bin())
            .args(["trace", "check", spec.to_str().unwrap(), "-", "--no-daemon"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn spock trace check");
        child.stdin.as_mut().unwrap().write_all(ndjson.as_bytes()).unwrap();
        let check_out = child.wait_with_output().expect("wait check");
        assert!(
            check_out.status.success(),
            "generated trace ({strategy}) did not conform!\nndjson:\n{ndjson}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&check_out.stdout),
            String::from_utf8_lossy(&check_out.stderr),
        );
    }

    // Legacy `spock trace <spec> <trace>` (without `check` subcommand) must keep working.
    let trace_file = dir.join("legacy.ndjson");
    fs::write(
        &trace_file,
        "{\"action\":\"State::init\",\"state\":{\"free\":2,\"held\":0}}\n\
         {\"action\":\"State::reserve\",\"state\":{\"free\":1,\"held\":1}}\n\
         {\"action\":\"State::release\",\"state\":{\"free\":2,\"held\":0}}\n",
    )
    .unwrap();
    let legacy = Command::new(spock_bin())
        .args([
            "trace",
            spec.to_str().unwrap(),
            trace_file.to_str().unwrap(),
            "--require-all-actions",
            "--no-daemon",
        ])
        .output()
        .expect("legacy spock trace");
    assert!(
        legacy.status.success(),
        "legacy `spock trace` failed: {}",
        String::from_utf8_lossy(&legacy.stderr)
    );
}

// Keep transport checks independent of experimental ghost fields.
fn write_transport_spec(dir: &Path) -> std::path::PathBuf {
    let path = dir.join("ledger.spock");
    fs::write(
        &path,
        r#"
struct State { free: Int, held: Int }
impl State {
    action init() -> State { State { free: 2, held: 0 } }
    action reserve(self) -> State {
        require self.free > 0;
        State { free: self.free - 1, held: self.held + 1 }
    }
    action release(self) -> State {
        require self.held > 0;
        State { free: self.free + 1, held: self.held - 1 }
    }
    action next(self) -> State { any { self.reserve(), self.release() } }
    fn conserved(self) -> Bool { self.free + self.held == 2 }
}
spec main { init = State::init; next = State::next; }
model small { spec = main; invariants = [State::conserved]; }
"#,
    )
    .expect("write transport spec");
    path
}

// TMPDIR can exceed the Unix socket path limit. Only the socket needs a short root.
#[cfg(unix)]
fn daemon_socket() -> (tempfile::TempDir, std::path::PathBuf) {
    use std::os::unix::fs::PermissionsExt as _;

    let dir = tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir_in("/tmp")
        .expect("private socket directory");
    let sock = dir.path().join("spockd.sock");
    (dir, sock)
}

#[cfg(unix)]
fn finish_socket(dir: tempfile::TempDir, sock: &Path) {
    use std::time::{Duration, Instant};

    // The shutdown reply precedes the server unlinking its socket.
    let deadline = Instant::now() + Duration::from_secs(5);
    while sock.try_exists().unwrap() {
        assert!(Instant::now() < deadline, "daemon left socket {}", sock.display());
        std::thread::sleep(Duration::from_millis(10));
    }
    dir.close().expect("remove socket directory and lock");
}

#[cfg(unix)]
#[test]
fn daemon_sockets_are_private_and_independent() {
    use std::os::unix::fs::PermissionsExt as _;

    let (first_dir, first) = daemon_socket();
    let (second_dir, second) = daemon_socket();
    assert_ne!(first, second, "daemon fixtures share a socket");
    for (dir, sock) in [(first_dir, first), (second_dir, second)] {
        assert_eq!(sock.parent(), Some(dir.path()));
        assert_eq!(fs::metadata(dir.path()).unwrap().permissions().mode() & 0o777, 0o700);
    }
}

#[cfg(unix)]
#[test]
fn spockd_warm_cache_exploration_and_local_only_validation() {
    use std::os::unix::fs::PermissionsExt as _;

    let tmp = tempfile::tempdir().expect("tempdir");
    let spec = write_transport_spec(tmp.path());
    let (socket_dir, sock) = daemon_socket();

    // Start daemon via `spock daemon start`.
    let start = Command::new(spock_bin())
        .args(["daemon", "start", "--socket", sock.to_str().unwrap(), "--json"])
        .output()
        .expect("spock daemon start");
    assert!(start.status.success(), "start failed: {}", String::from_utf8_lossy(&start.stderr));

    // Verify hardened 0o600 socket permissions.
    let mode = fs::metadata(&sock).expect("stat socket").permissions().mode() & 0o777;
    assert_eq!(mode, 0o600, "spockd socket must be 0o600, got {:o}", mode);

    let mut client = Client::connect(Some(&sock)).expect("connect spockd");

    // A valid trace must never reach the daemon cache.
    let ndjson = "{\"action\":\"State::init\",\"state\":{\"free\":2,\"held\":0}}\n\
                  {\"action\":\"State::reserve\",\"state\":{\"free\":1,\"held\":1}}\n";
    let params = TraceCheckParams {
        spec: spec.to_str().unwrap().into(),
        model: None,
        root: None,
        trace_path: None,
        ndjson: ndjson.into(),
        require_all_actions: false,
        require_actions: Vec::new(),
        require_all_fields: false,
        require_fields: Vec::new(),
        max_stutters: None,
        max_states: None,
        want_json_report: false,
    };
    let error = client.call::<_, Value>("trace.check", &params).unwrap_err();
    assert_eq!(error.to_ascii_lowercase(), "method not found");

    // Generation can still warm and reuse the cache.
    let generation = TraceGenParams {
        spec: spec.to_str().unwrap().into(),
        model: None,
        root: None,
        strategy: Some("coverage".into()),
        count: Some(2),
        steps: Some(8),
        seed: Some(11),
        max_states: None,
        include_ghost: false,
    };
    let cold: TraceGenResult = client.call("trace.gen", &generation).expect("cold generation");
    assert!(!cold.cache_hit);
    assert_eq!(cold.traces.len(), 2);
    let gen_res: TraceGenResult = client.call("trace.gen", &generation).expect("warm generation");
    assert!(gen_res.cache_hit);
    assert_eq!(gen_res.traces.len(), 2);
    assert_eq!(gen_res.covered_actions.len(), 2);

    // A real open session permits exploration, but cannot validate events.
    let opened: SessionOpenResult = client
        .call(
            "session.open",
            &SessionOpenParams {
                spec: spec.to_str().unwrap().into(),
                model: None,
                root: None,
                name: Some("drive-test".into()),
            },
        )
        .expect("session.open");
    assert!(opened.cache_hit);

    let error = client
        .call::<_, Value>(
            "session.push",
            &SessionPushParams {
                session_id: opened.session_id.clone(),
                event_json: "{\"action\":\"State::init\",\"state\":{\"free\":2,\"held\":0}}".into(),
            },
        )
        .unwrap_err();
    assert_eq!(error.to_ascii_lowercase(), "method not found");

    let steps: SessionStepsResult = client
        .call(
            "session.steps",
            &SessionStepsParams {
                session_id: opened.session_id.clone(),
                limit: Some(16),
                include_next_state: true,
                include_ghost: false,
            },
        )
        .expect("session.steps");
    assert_eq!(steps.matched, 0);
    assert!(!steps.deadlock);
    assert_eq!(steps.steps.len(), 1);
    assert_eq!(steps.steps[0].action, "State::reserve");

    let chosen: SessionChooseResult = client
        .call(
            "session.choose",
            &SessionChooseParams {
                session_id: opened.session_id.clone(),
                strategy: Some("coverage".into()),
                seed: Some(1),
                include_next_state: true,
            },
        )
        .expect("session.choose");
    let next = chosen.step.expect("chosen step");
    assert_eq!(next.action, "State::reserve");

    // Even an empty session with a required coverage gate cannot issue a verdict.
    let error = client
        .call::<_, Value>(
            "session.finish",
            &SessionFinishParams {
                session_id: opened.session_id,
                require_all_actions: false,
                require_actions: Vec::new(),
                require_all_fields: true,
                require_fields: Vec::new(),
                max_stutters: None,
            },
        )
        .unwrap_err();
    assert_eq!(error.to_ascii_lowercase(), "method not found");

    let status: StatusInfo = client.call("status", &json!({})).expect("status");
    assert_eq!(status.active_sessions, 1);
    assert_eq!(status.cached_models.len(), 1);

    // Stop daemon cleanly.
    let stop = Command::new(spock_bin())
        .args(["daemon", "stop", "--socket", sock.to_str().unwrap()])
        .output()
        .expect("spock daemon stop");
    assert!(stop.status.success());
    finish_socket(socket_dir, &sock);
}

#[cfg(unix)]
#[test]
fn spock_mcp_hardened_stdio_protocol_and_root_containment() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let workspace = tmp.path().join("ws");
    let outside = tmp.path().join("outside");
    fs::create_dir_all(&workspace).unwrap();
    fs::create_dir_all(&outside).unwrap();
    let spec = write_transport_spec(&workspace);
    let outside_spec = write_transport_spec(&outside);
    let (socket_dir, sock) = daemon_socket();

    let mut child = Command::new(spock_bin())
        .args(["mcp", "--socket", sock.to_str().unwrap(), "--root", workspace.to_str().unwrap()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn spock mcp");

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    fn rpc(
        stdin: &mut std::process::ChildStdin,
        stdout: &mut BufReader<std::process::ChildStdout>,
        msg: Value,
    ) -> Value {
        writeln!(stdin, "{}", serde_json::to_string(&msg).unwrap()).unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        let n = stdout.read_line(&mut line).expect("read MCP response");
        assert!(n > 0, "MCP server closed stdout unexpectedly");
        serde_json::from_str(&line).expect("valid MCP JSON")
    }

    // 1. Initialize handshake.
    let init = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "protocolVersion": "2024-11-05",
                "capabilities": {},
                "clientInfo": { "name": "test-client", "version": "0.1.0" }
            }
        }),
    );
    assert_eq!(init["result"]["serverInfo"]["name"], "spock-mcp");
    assert!(init["result"]["instructions"].as_str().unwrap().contains("spockd"));

    // Send initialized notification (no response expected).
    writeln!(stdin, "{}", json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }))
        .unwrap();
    stdin.flush().unwrap();

    // 2. Keep generation and exploration discoverable, with no validation tools.
    let list = rpc(
        &mut stdin,
        &mut stdout,
        json!({ "jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {} }),
    );
    let tools = list["result"]["tools"].as_array().expect("tools array");
    let names: Vec<&str> = tools.iter().map(|t| t["name"].as_str().unwrap()).collect();
    for expected in [
        "spock_daemon_status",
        "spock_watch",
        "spock_check",
        "spock_prove",
        "spock_lint",
        "spock_fmt",
        "spock_trace_gen",
        "spock_session_open",
        "spock_session_steps",
        "spock_session_choose",
        "spock_session_list",
        "spock_violations",
        "spock_test_list",
    ] {
        assert!(names.contains(&expected), "missing MCP tool `{expected}` in {names:?}");
    }
    let instructions = init["result"]["instructions"].as_str().unwrap();
    assert!(instructions.contains("spock trace check"));
    for removed in ["spock_trace_check", "spock_session_push", "spock_session_finish"] {
        assert!(!names.contains(&removed), "unexpected MCP tool {removed}");
        assert!(!instructions.contains(removed));
    }

    // 3. Call `spock_check` inside workspace root -> succeeds.
    let check = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "spock_check",
                "arguments": { "spec": spec.to_str().unwrap() }
            }
        }),
    );
    assert_ne!(check["result"]["isError"], json!(true), "spock_check errored: {check}");
    let check_text = check["result"]["content"][0]["text"].as_str().unwrap();
    let check_val: Value = serde_json::from_str(check_text).unwrap();
    assert_eq!(check_val["passed"], true);

    // 4. Security: path outside `--root` must be refused cleanly.
    let escape = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "spock_check",
                "arguments": { "spec": outside_spec.to_str().unwrap() }
            }
        }),
    );
    let escape_is_err = escape.get("error").is_some() || escape["result"]["isError"] == json!(true);
    assert!(escape_is_err, "expected root containment error, got: {escape}");
    let escape_msg = escape.to_string();
    assert!(
        escape_msg.contains("escapes workspace root"),
        "expected workspace root message, got: {escape_msg}"
    );

    // 5. Generation works. Calls by name must also fail for the absent tools.
    let gen_resp = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "tools/call",
            "params": {
                "name": "spock_trace_gen",
                "arguments": { "spec": "ledger.spock", "count": 1, "steps": 6 }
            }
        }),
    );
    assert_ne!(gen_resp["result"]["isError"], json!(true), "spock_trace_gen errored: {gen_resp}");
    let gen_val: Value =
        serde_json::from_str(gen_resp["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    let ndjson = gen_val["traces"][0]["ndjson"].as_str().unwrap();

    let opened = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0", "id": 6, "method": "tools/call",
            "params": {"name": "spock_session_open","arguments": {"spec": "ledger.spock"}}
        }),
    );
    let session: SessionOpenResult =
        serde_json::from_str(opened["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    let mut unknown = None;
    for (id, name, arguments) in [
        (60, "spock_absent_tool", json!({})),
        (61, "spock_trace_check", json!({"spec": "ledger.spock","ndjson": ndjson})),
        (
            62,
            "spock_session_push",
            json!({"session_id": session.session_id,"event_json": ndjson.lines().next().unwrap()}),
        ),
        (
            63,
            "spock_session_finish",
            json!({"session_id": session.session_id,"require_all_fields": true}),
        ),
    ] {
        let reply = rpc(
            &mut stdin,
            &mut stdout,
            json!({
                "jsonrpc": "2.0", "id": id, "method": "tools/call",
                "params": {"name": name, "arguments": arguments}
            }),
        );
        assert!(reply.get("result").is_none(), "{name}: {reply}");
        let code = reply["error"]["code"].as_i64().expect("MCP error code");
        assert_eq!(code, *unknown.get_or_insert(code), "{name}: {reply}");
    }

    // 6. Call `spock_lint` over MCP on a spec with a dead action.
    let lint_spec = workspace.join("lint_dead.spock");
    std::fs::write(
        &lint_spec,
        r#"
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action inc(self) -> State {
        require self.n < 2;
        Self { n: self.n + 1 }
    }
    action never_runs(self) -> State {
        require self.n > 5;
        Self { n: 0 }
    }
    action next(self) -> State {
        any {
            self.inc(),
            self.never_runs(),
        }
    }
}
model m {
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#,
    )
    .unwrap();
    let lint_resp = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 7,
            "method": "tools/call",
            "params": {
                "name": "spock_lint",
                "arguments": { "spec": "lint_dead.spock" }
            }
        }),
    );
    assert_ne!(lint_resp["result"]["isError"], json!(true), "spock_lint errored: {lint_resp}");
    let lint_val: Value =
        serde_json::from_str(lint_resp["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    let codes: Vec<&str> =
        lint_val["lints"].as_array().unwrap().iter().filter_map(|l| l["code"].as_str()).collect();
    assert!(codes.contains(&"dead-action"), "expected dead-action lint via MCP, got: {lint_val}");

    // 7. Security: `spock_lint` must also enforce workspace root containment.
    let lint_escape = rpc(
        &mut stdin,
        &mut stdout,
        json!({
            "jsonrpc": "2.0",
            "id": 8,
            "method": "tools/call",
            "params": {
                "name": "spock_lint",
                "arguments": { "spec": outside_spec.to_str().unwrap() }
            }
        }),
    );
    let lint_escape_err =
        lint_escape.get("error").is_some() || lint_escape["result"]["isError"] == json!(true);
    assert!(lint_escape_err, "expected root containment error from spock_lint, got: {lint_escape}");

    // Only the real root's big model needs the guard. Inference finds the decoy by the entry.
    fs::create_dir(workspace.join("models")).unwrap();
    fs::write(workspace.join("limits.spock"), "const BIG: Int = 5;").unwrap();
    fs::write(workspace.join("models/limits.spock"), "const BIG: Int = 1;").unwrap();
    let models = include_str!("fixtures/lint_models.spock").replace("MAX = 5", "MAX = lim::BIG");
    fs::write(workspace.join("models/entry.spock"), format!("use limits as lim;\n{models}"))
        .unwrap();
    let mut lint_small = |id, root: Option<&str>| {
        let reply = rpc(
            &mut stdin,
            &mut stdout,
            json!({
                "jsonrpc": "2.0", "id": id, "method": "tools/call",
                "params": {
                    "name": "spock_lint",
                    "arguments": { "spec": "models/entry.spock", "model": "small", "root": root }
                }
            }),
        );
        assert_ne!(reply["result"]["isError"], true, "{reply}");
        let report: Value =
            serde_json::from_str(reply["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
        assert_eq!(report["model"], "small", "{report}");
        report
    };
    let inferred = lint_small(9, None);
    let explicit = lint_small(10, Some("."));

    use std::os::unix::fs::symlink;
    let nested = workspace.join("nested");
    fs::create_dir(&nested).unwrap();
    write_transport_spec(&nested);
    fs::write(nested.join("library.spock"), "const SIZE: Int = 2;").unwrap();
    let mut call = |id, name, arguments| {
        rpc(
            &mut stdin,
            &mut stdout,
            json!({
                "jsonrpc":"2.0", "id":id, "method":"tools/call",
                "params":{"name":name,"arguments":arguments}
            }),
        )
    };
    let inside = call(11, "spock_lint", json!({"spec":"nested"}));
    symlink(&outside, workspace.join("spec")).unwrap();
    symlink(&outside_spec, nested.join("outside.spock")).unwrap();
    let responses = [
        call(12, "spock_test_list", json!({})),
        call(13, "spock_test_list", json!({"path":"nested"})),
        call(14, "spock_lint", json!({"spec":"nested"})),
    ];

    let resources =
        rpc(&mut stdin, &mut stdout, json!({"jsonrpc":"2.0","id":15,"method":"resources/list"}));
    for (id, uri) in
        [(16, "spock://skill"), (17, "spock://daemon/status"), (18, "spock://violations")]
    {
        assert!(
            resources["result"]["resources"].as_array().unwrap().iter().any(|r| r["uri"] == uri),
            "{resources}"
        );
        let reply = rpc(
            &mut stdin,
            &mut stdout,
            json!({"jsonrpc":"2.0","id":id,"method":"resources/read","params":{"uri":uri}}),
        );
        let item = &reply["result"]["contents"][0];
        assert_eq!(item["uri"], uri, "{reply}");
        let text = item["text"].as_str().unwrap();
        match id {
            16 => assert!(text.contains("spock check")),
            17 => assert_eq!(serde_json::from_str::<StatusInfo>(text).unwrap().active_sessions, 1),
            _ => assert!(
                serde_json::from_str::<Vec<spock_cli::daemon::protocol::ViolationSummary>>(text)
                    .is_ok()
            ),
        }
    }

    // Tear down MCP client & daemon cleanly.
    drop(stdin);
    let _ = child.wait();
    let stop = Command::new(spock_bin())
        .args(["daemon", "stop", "--socket", sock.to_str().unwrap()])
        .output()
        .expect("spock daemon stop");
    assert!(stop.status.success());
    finish_socket(socket_dir, &sock);

    assert_eq!(inferred["lints"][0]["code"], "redundant-guard", "{inferred}");
    assert_eq!(explicit["lints"], json!([]), "{explicit}");
    assert!(inside["result"]["content"][0]["text"].as_str().unwrap().contains("small"), "{inside}");
    for reply in responses {
        assert!(reply.to_string().contains("escapes workspace root"), "{reply}");
    }
}

fn bounded_output(mut child: std::process::Child) -> std::process::Output {
    use std::time::{Duration, Instant};
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > Duration::from_secs(5) {
            child.kill().unwrap();
            child.wait().unwrap();
            break;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    child.wait_with_output().unwrap()
}

#[test]
fn stdio_ping_exits_on_eof() {
    let mut child = Command::new(spock_bin())
        .args(["daemon", "serve", "--stdio"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(child.stdin.take().unwrap(), "{}", json!({"jsonrpc":"2.0","id":1,"method":"ping"}))
        .unwrap();
    let output = bounded_output(child);
    assert!(output.status.success(), "stdio daemon did not exit cleanly after EOF");
    let pong: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(pong["result"]["pong"], true);
}

#[cfg(unix)]
#[test]
fn daemon_preserves_existing_non_socket() {
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("file");
    fs::write(&path, "keep me").unwrap();
    let child = Command::new(spock_bin())
        .args(["daemon", "serve", "--no-mesh", "--idle-secs", "1", "--socket"])
        .arg(&path)
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let out = bounded_output(child);
    assert!(
        fs::read_to_string(path).is_ok_and(|s| s == "keep me"),
        "daemon overwrote regular file"
    );
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("non-socket"));
}

#[cfg(unix)]
#[test]
fn generation_reloads_transitive_imports() {
    let tmp = tempfile::tempdir().unwrap();
    let spec = write_transport_spec(tmp.path());
    let source = fs::read_to_string(&spec).unwrap().replace("free: 2,", "free: helper::limit(),");
    fs::write(&spec, format!("use helper;\n{source}")).unwrap();
    fs::write(
        tmp.path().join("helper.spock"),
        "use limits;\nfn limit() -> Int { limits::value() }",
    )
    .unwrap();
    let limits = tmp.path().join("limits.spock");
    fs::write(&limits, "fn value() -> Int { 2 }").unwrap();
    let (socket_dir, sock) = daemon_socket();
    let start = Command::new(spock_bin())
        .env("SPOCK_NO_MESH", "1")
        .args(["daemon", "start", "--socket"])
        .arg(&sock)
        .output()
        .unwrap();
    assert!(start.status.success(), "{start:?}");
    let mut client = Client::connect(Some(&sock)).unwrap();
    let params = TraceGenParams {
        spec: spec.display().to_string(),
        root: Some(tmp.path().display().to_string()),
        model: None,
        strategy: None,
        count: Some(1),
        steps: Some(2),
        seed: Some(1),
        max_states: None,
        include_ghost: false,
    };
    let first: TraceGenResult = client.call("trace.gen", &params).unwrap();
    let warm: TraceGenResult = client.call("trace.gen", &params).unwrap();
    fs::write(&limits, "fn value() -> Int { 3 }").unwrap();
    let changed: TraceGenResult = client.call("trace.gen", &params).unwrap();
    fs::remove_file(&limits).unwrap();
    let removed = client.call::<_, TraceGenResult>("trace.gen", &params);
    let _: Value = client.call("shutdown", &json!({})).unwrap();
    finish_socket(socket_dir, &sock);
    assert!(!first.cache_hit && warm.cache_hit);
    assert_eq!(first.traces[0].events[0]["state"]["free"], 2);
    assert_eq!(changed.traces[0].events[0]["state"]["free"], 3);
    assert!(removed.is_err());
}
