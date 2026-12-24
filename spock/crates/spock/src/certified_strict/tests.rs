use std::os::unix::fs::PermissionsExt as _;

use spock_report::evidence::{Certification, Rejection};

use super::*;

const MODELS: &str = "struct S { n: Int }
impl S {
    action start() -> S { S { n: 0 } }
    action step(self) -> S { if self.n < 2 { S { n: self.n + 1 } } else { self } }
    fn safe(self) -> Bool { self.n < 3 }
    fn small(self) -> Bool { self.n < 5 }
}
spec behavior { init = S::start; next = S::step; }
model demo { spec = behavior; invariants = [S::safe, S::small]; }
model twin { spec = behavior; invariants = [S::safe, S::small]; }
";

fn script(dir: &Path, name: &str, body: &str) -> PathBuf {
    let path = dir.join(name);
    std::fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    path
}

fn python(program: &str, input: &str) -> String {
    let mut child = Command::new("python3")
        .args(["-I", "-B", "-c", program])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    String::from_utf8(out.stdout).unwrap().trim_end().to_owned()
}

#[test]
fn python_json_matches_the_collectors_encoding() {
    let value = json!({
        "z": "plain", "a": "é ü 中 😀", "ctl": "\u{1}\u{7f}\t\n\r\u{8}\u{c}\"\\/",
        "n": [1, -2, null, true, false], "nested": {"b": 1, "a": [{"y": 2, "x": 1}]},
    });
    let mut ours = String::new();
    python_json(&value, &mut ours);
    let theirs = python(
        "import json,sys\nprint(json.dumps(json.loads(sys.stdin.read()), sort_keys=True, \
         separators=(',', ':'), allow_nan=False))",
        &value.to_string(),
    );
    assert_eq!(ours, theirs);
}

#[test]
fn the_settings_digest_is_the_collectors() {
    let theirs = python(
        "import sys, types\nm = types.ModuleType('collector')\nsys.modules['collector'] = m\n\
         exec(sys.stdin.read(), m.__dict__)\nprint(m.digest(m.SETTINGS))",
        include_str!("../certified_run.py"),
    );
    assert_eq!(python_digest(&settings()).ok().map(|d| d.to_string()), Some(theirs));
}

fn artifact(text: &str) -> Artifact {
    Artifact::new(text.to_owned())
}

fn accepted(verdict: CheckerVerdict, sent: &Artifact) -> bool {
    // An accepting verdict is the only one `accept` lets through with a Safe candidate.
    let dir = tempfile::tempdir().unwrap();
    let fixture = Fixture::new(dir.path());
    let packet = fixture.packet(&fixture.ok());
    let candidate = packet.candidate(sent, &fixture.identity, &fixture.pins).ok().unwrap();
    let expected = fixture.expected();
    accept(candidate, verdict, &expected).is_ok()
}

#[test]
fn the_checker_accepts_only_by_its_own_exit_and_output() {
    let dir = tempfile::tempdir().unwrap();
    let sent = artifact("{}");
    let yes = script(dir.path(), "yes", "cat >/dev/null; echo certified");
    let refuse = script(
        dir.path(),
        "refuse",
        "cat >/dev/null; echo 'uncertified: lowering mismatch'; exit 1",
    );
    let killed = script(dir.path(), "killed", "cat >/dev/null; echo certified; kill -9 $$");
    let chatty = script(dir.path(), "chatty", "cat >/dev/null; echo certified; echo done");
    let limit = Duration::from_secs(30);
    let verdict = |path: &Path| run_checker(path, &sent, limit).ok().unwrap();
    assert_eq!(
        verdict(&yes),
        CheckerVerdict::from_process(sent.digest().ok().unwrap(), Some(0), b"certified\n")
    );
    for path in [&refuse, &killed, &chatty] {
        let v = verdict(path);
        assert_ne!(
            v,
            CheckerVerdict::from_process(sent.digest().ok().unwrap(), Some(0), b"certified\n"),
            "{path:?}"
        );
    }
}

#[test]
fn a_checker_past_its_limit_times_out() {
    let dir = tempfile::tempdir().unwrap();
    let slow = script(dir.path(), "slow", "sleep 30; echo certified");
    let start = Instant::now();
    let verdict = run_checker(&slow, &artifact("{}"), Duration::from_millis(200)).ok().unwrap();
    assert_eq!(verdict, CheckerVerdict::timed_out());
    assert!(start.elapsed() < Duration::from_secs(10));
}

/// A two-model source, the CLI's own view of `demo`, and a tool directory to pin.
struct Fixture {
    tools: PathBuf,
    selection: Selection,
    local: Local,
    identity: RunIdentity,
    inventory: RequestInventory,
    pins: Pins,
}

impl Fixture {
    fn new(dir: &Path) -> Fixture {
        let root = std::fs::canonicalize(dir).unwrap();
        std::fs::write(root.join("main.spock"), MODELS).unwrap();
        let tools = root.join("tools");
        std::fs::create_dir(&tools).unwrap();
        for name in TOOLS {
            std::fs::write(tools.join(name), name).unwrap();
        }
        let path = root.join("main.spock");
        let selection = Selection::of(&[path], Some("demo"), Some(&root)).ok().unwrap();
        let local = Local::load(&selection).ok().unwrap();
        let pins = pin(&tools).ok().unwrap();
        let nonce = "ab".repeat(32);
        let identity = expected_identity(&selection, &local, &pins, &nonce).ok().unwrap();
        let inventory =
            inventory(&selection.model_key().ok().unwrap(), &local.program, &local.names)
                .ok()
                .unwrap();
        Fixture { tools, selection, local, identity, inventory, pins }
    }

    fn expected(&self) -> Expected<'_> {
        Expected {
            identity: &self.identity,
            inventory: &self.inventory,
            scope: CertifiedScope::TypedModel,
        }
    }

    /// The collector's artifact for a pass of `demo`, as JSON.
    fn ok(&self) -> Value {
        let mut program = serde_json::to_value(&self.local.program).unwrap();
        program["files"] = json!(self.local.names.files);
        let requested = json!({
            "entry": "main.spock", "model": "demo", "bindings": "00",
            "sources": "00",
            "settings": python_digest(&settings()).ok().unwrap().as_str(),
            "tools": self.pins.digest().ok().unwrap().as_str(),
            "graph": self.local.graph.as_str(), "run": "ab".repeat(32),
        });
        json!({
            "requested": requested, "observed": requested, "kind": "ok", "name": "",
            "invariants": ["S::safe", "S::small"], "steps": [], "program": program,
            "cover": [1, 2, 3], "rows": [], "cached": false, "origin": null,
        })
    }

    fn packet(&self, value: &Value) -> Packet {
        Packet::parse(&artifact(&value.to_string())).ok().unwrap()
    }

    fn judge(&self, value: &Value) -> Result<Certification, EvidenceError> {
        let sent = artifact(&value.to_string());
        let packet = Packet::parse(&sent).map_err(|f| f.error)?;
        let candidate = packet.candidate(&sent, &self.identity, &self.pins).map_err(|f| f.error)?;
        let checker =
            CheckerVerdict::from_process(sent.digest().ok().unwrap(), Some(0), b"certified\n");
        accept(candidate, checker, &self.expected())
    }
}

#[test]
fn an_accepted_artifact_that_matches_the_clis_own_view_certifies() {
    let dir = tempfile::tempdir().unwrap();
    let fixture = Fixture::new(dir.path());
    assert!(matches!(fixture.judge(&fixture.ok()), Ok(Certification::Safe(_))));
    let sent = artifact(&fixture.ok().to_string());
    let digest = sent.digest().ok().unwrap();
    assert!(accepted(CheckerVerdict::from_process(digest, Some(0), b"certified\n"), &sent));
}

#[test]
fn an_artifact_missing_an_obligation_is_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let fixture = Fixture::new(dir.path());
    let mut value = fixture.ok();
    value["invariants"] = json!(["S::safe"]);
    assert!(matches!(
        fixture.judge(&value),
        Err(EvidenceError::Rejected(Rejection::MissingCoverage(_)))
    ));
    let mut value = fixture.ok();
    value["invariants"] = json!(["S::safe", "S::safe"]);
    assert!(matches!(fixture.judge(&value), Err(EvidenceError::Rejected(_))));
}

#[test]
fn an_artifact_for_a_crossed_model_is_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let fixture = Fixture::new(dir.path());
    let mut value = fixture.ok();
    value["requested"]["model"] = json!("twin");
    value["observed"]["model"] = json!("twin");
    assert!(matches!(fixture.judge(&value), Err(EvidenceError::Rejected(Rejection::Model { .. }))));
    let mut value = fixture.ok();
    value["observed"]["model"] = json!("twin");
    assert!(matches!(fixture.judge(&value), Err(EvidenceError::Malformed(_))));
}

#[test]
fn an_artifact_from_other_sources_tools_or_runs_is_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let fixture = Fixture::new(dir.path());
    for (key, value) in [("graph", "11"), ("tools", "22"), ("run", "33"), ("settings", "44")] {
        let mut packet = fixture.ok();
        let forged = value.repeat(32);
        packet["requested"][key] = json!(forged);
        packet["observed"][key] = json!(forged);
        assert!(matches!(fixture.judge(&packet), Err(EvidenceError::Rejected(_))), "{key}");
    }
}

#[test]
fn an_artifact_the_checker_did_not_see_is_not_accepted() {
    let dir = tempfile::tempdir().unwrap();
    let fixture = Fixture::new(dir.path());
    let checked = artifact(&fixture.ok().to_string());
    let mut other = fixture.ok();
    other["cover"] = json!([1, 2, 3, 4]);
    let shown = artifact(&other.to_string());
    let candidate = Packet::parse(&shown)
        .ok()
        .unwrap()
        .candidate(&shown, &fixture.identity, &fixture.pins)
        .ok()
        .unwrap();
    let checker =
        CheckerVerdict::from_process(checked.digest().ok().unwrap(), Some(0), b"certified\n");
    assert!(matches!(
        accept(candidate, checker, &fixture.expected()),
        Err(EvidenceError::Rejected(Rejection::Receipt { .. }))
    ));
}

#[test]
fn an_artifact_whose_program_differs_from_the_lowered_one_is_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let fixture = Fixture::new(dir.path());
    let mut value = fixture.ok();
    // Same names, sources digest and coverage lists; only a predicate's body differs.
    let lowered: Program = serde_json::from_value(value["program"].clone()).unwrap();
    let mut swapped = lowered.clone();
    let [safe, small] = [0, 1].map(|i| {
        let id = lowered.model.invariants[i];
        id.index()
    });
    swapped.fns[safe].body = lowered.fns[small].body.clone();
    value["program"] = serde_json::to_value(&swapped).unwrap();
    let collected = Collected { artifact: value.to_string(), exit: 0, report: json!({}) };
    let result = judge(
        &fixture.tools,
        &fixture.selection,
        &fixture.local,
        &fixture.pins,
        fixture.identity.clone(),
        fixture.inventory.clone(),
        collected,
    );
    let Err(failure) = result else { panic!("a swapped predicate body was accepted") };
    assert!(
        matches!(failure.error, EvidenceError::Rejected(Rejection::Identity)),
        "{}",
        failure.detail
    );
}

#[test]
fn a_checker_that_stops_reading_early_is_never_an_acceptance() {
    // Larger than any pipe buffer: the write fails once the checker closes its stdin.
    let dir = tempfile::tempdir().unwrap();
    let early = script(dir.path(), "early", "exec 0<&-; echo certified");
    let sent = artifact(&format!("{{\"pad\":\"{}\"}}", "x".repeat(8 << 20)));
    let result = run_checker(&early, &sent, Duration::from_secs(30));
    let accepted =
        CheckerVerdict::from_process(sent.digest().ok().unwrap(), Some(0), b"certified\n");
    match result {
        Ok(verdict) => assert_ne!(verdict, accepted, "a partly read artifact was accepted"),
        Err(failure) => {
            assert!(
                matches!(failure.error, EvidenceError::ToolFailure { .. }),
                "{}",
                failure.detail
            )
        }
    }
}

#[test]
fn inline_temporal_keys_follow_the_effective_list_and_written_sites() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().canonicalize().unwrap().join("inline.spock");
    let source = "struct S { n: 0..=1 }
impl S {
    action init() -> S { S { n: 0 } }
    action next(self) -> S { self }
    fn ok(self) -> Bool { self.n <= 1 }
    fn live() -> Temporal { always(S::ok) }
}
model base {
    init = S::init;
    next = S::next;
    properties = [S::live, eventually(S::ok), eventually(S::ok)];
}
model child { ..base; }
model replaced { ..child; properties = [always(S::ok)]; }
";
    std::fs::write(&path, source).unwrap();
    let load = |model: &str| {
        let selection = Selection::of(std::slice::from_ref(&path), Some(model), None).ok().unwrap();
        let local = Local::load(&selection).map_err(|e| e.detail).unwrap();
        (selection.model_key().ok().unwrap(), local)
    };
    let (child, mut local) = load("child");
    let goals = inventory(&child, &local.program, &local.names).map_err(|e| e.detail).unwrap();
    let [named, first, second] = goals.requests() else { panic!("{goals:?}") };
    assert_eq!(named.key.name.qualified(), Some("S::live"));
    assert_ne!(first.key.origin, second.key.origin);
    for (request, index) in [(first, 1), (second, 2)] {
        assert_eq!(request.key.model, child);
        assert_eq!(request.key.name, RequestName::InlineTemporal(index));
        let Origin::Source { site } = &request.key.origin else { panic!("{request:?}") };
        assert_eq!(&source[site.lo as usize..site.hi as usize], "eventually(S::ok)");
    }
    let (base, parent) = load("base");
    let inherited = inventory(&base, &parent.program, &parent.names).map_err(|e| e.detail).unwrap();
    assert_ne!(child, base);
    assert_eq!(first.key.origin, inherited.requests()[1].key.origin);
    let (replaced, other) = load("replaced");
    let updated = inventory(&replaced, &other.program, &other.names).map_err(|e| e.detail).unwrap();
    let [only] = updated.requests() else { panic!("{updated:?}") };
    assert_eq!(only.key.name, RequestName::InlineTemporal(0));
    let Origin::Source { site } = &only.key.origin else { panic!("{only:?}") };
    assert_eq!(&source[site.lo as usize..site.hi as usize], "always(S::ok)");

    local.program.model.properties[1].name = "S::live".to_owned();
    assert_eq!(inventory(&child, &local.program, &local.names).ok().unwrap(), goals);
    local.program.model.properties[0].name = "property 1".to_owned();
    assert!(inventory(&child, &local.program, &local.names).is_err());
}

#[test]
fn refines_is_one_source_request_instead_of_generated_step_and_initial_checks() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/refines-keying/refines.spock");
    let path = path.canonicalize().unwrap();
    let selection = Selection::of(&[path], Some("m"), None).ok().unwrap();
    let local = Local::load(&selection).map_err(|e| e.detail).unwrap();
    let model = selection.model_key().ok().unwrap();
    let goals = inventory(&model, &local.program, &local.names).map_err(|e| e.detail).unwrap();
    let [invariant, refinement] = goals.requests() else { panic!("{goals:?}") };
    assert_eq!(invariant.key.kind, ClaimKind::Invariant);
    assert_eq!(refinement.key.kind, ClaimKind::Refinement);
    assert_eq!(refinement.key.name.qualified(), Some("abs::main"));
    assert_eq!(refinement.key.occurrence, 1);
}

#[test]
fn inherited_refinements_keep_the_resolved_pair_and_each_written_occurrence() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/refines-keying/mixed.spock");
    let source = std::fs::read_to_string(&path).unwrap();
    let selection =
        Selection::of(&[path.canonicalize().unwrap()], Some("inherited"), None).ok().unwrap();
    let mut local = Local::load(&selection).map_err(|e| e.detail).unwrap();
    let model = selection.model_key().ok().unwrap();
    let read = |program: &Program| inventory(&model, program, &local.names).map_err(|e| e.detail);
    let goals = read(&local.program).unwrap();
    let keys: Vec<_> = goals.requests().iter().map(|r| &r.key).collect();
    assert_eq!(keys.len(), 7);
    assert_eq!(keys[0].kind, ClaimKind::Invariant);
    assert_eq!(keys[1].kind, ClaimKind::StepProperty);
    assert_eq!(keys[1].name.qualified(), Some("S::same"));
    assert_eq!(keys[2].kind, ClaimKind::Temporal);
    assert_eq!(keys[2].name.qualified(), Some("S::live"));
    let expected = [
        ("abs::main", "S::one", "abs::main via S::one"),
        ("abs::main", "S::two", "main via S::two"),
        ("fair", "S::one", "fair via S::one"),
        ("abs::main", "S::one", "abs::main via S::one"),
    ];
    for (index, (target, map, written)) in expected.into_iter().enumerate() {
        let key = keys[index + 3];
        assert_eq!(key.kind, ClaimKind::Refinement);
        assert_eq!(key.name.qualified(), Some(target));
        assert_eq!(key.occurrence as usize, index + 3);
        let Origin::Refinement { site, mapping, position } = &key.origin else { panic!("{key:?}") };
        assert_eq!(mapping.as_str(), map);
        assert_eq!(*position as usize, index);
        assert_eq!(site.file.as_str(), "mixed.spock");
        assert_eq!(&source[site.lo as usize..site.hi as usize], written);
        let wire = serde_json::to_vec(key).unwrap();
        assert_eq!(&serde_json::from_slice::<RequestKey>(&wire).unwrap(), key);
    }
    // Display labels are irrelevant, but a missing check or crossed mapping must fail closed.
    let program = &mut local.program;
    for id in &program.model.step_properties[1..] {
        program.fns[id.index()].name = "renamed step".to_owned();
    }
    for property in &mut program.model.properties[1..] {
        property.name = "renamed property".to_owned();
    }
    assert_eq!(read(program).unwrap(), goals);
    let mut crossed = program.clone();
    crossed.model.refinements[0].map = program.model.refinements[1].map;
    assert!(read(&crossed).is_err());
    let mut missing = program.clone();
    missing.model.step_properties.remove(1);
    assert!(read(&missing).is_err());
    program.model.properties.remove(4); // The fair spec's generated fairness check.
    assert!(read(program).is_err());
}
