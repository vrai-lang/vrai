use super::*;
use std::fs;
use std::path::Path;

const IMPORTED: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/compiled/language_coverage/imported.spock"
);
const CUTS: &str =
    concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/compiled/language_pairs/last/cuts.spock");

pub(super) fn copy_import(dir: &Path, name: &str) -> Result<String> {
    let path = dir.join(format!("{name}.spock"));
    fs::copy(IMPORTED, &path)?;
    fs::copy(Path::new(IMPORTED).with_file_name("bounds.spock"), dir.join("bounds.spock"))?;
    Ok(path.to_str().context("entry path")?.into())
}

// Each proposed witness is 0 -> 1 -> 2. Compare with a real ordinary search
// on the same lowered model, including when it reaches 2 by a different path.
const DEADLOCK_SYSTEM: &str = r#"
struct State { x: Int }
impl State {
    action zero() -> State { State { x: 0 } }
    action either() -> State { any x in {0, 1} { State { x: x } } }
    action stop(self) -> State {
        require self.x < 2;
        State { x: self.x + 1 }
    }
    action grow(self) -> State { State { x: self.x + 1 } }
    action wrap(self) -> State { State { x: (self.x + 1) % 3 } }
    action stay(self) -> State { State { x: if self.x == 2 { 2 } else { self.x + 1 } } }
    fn small(self) -> Bool { self.x <= 2 }
    fn below_nine(self) -> Bool { self.x < 9 }
    fn positive(self) -> Bool { self.x > 0 }
    fn skip_one(self) -> Bool { self.x != 1 }
    fn rises(self, after: State) -> Bool { after.x == self.x + 1 }
    fn first(self, after: State) -> Bool { self.x == 0 && after.x == 1 }
    fn done(self) -> Bool { self.x == 2 }
    fn halfway(self) -> Bool { self.x == 1 }
    fn broken(self) -> Bool { 1 / (2 - self.x) == 0 }
}
"#;

fn deadlock_case(name: &str, entries: &str, ordinary: i32, refusal: Option<&str>) -> Result<()> {
    let dir = tempfile::tempdir()?;
    let file = dir.path().join("case.spock");
    fs::write(&file, format!("{DEADLOCK_SYSTEM}model {name} {{ {entries} }}"))?;
    let entry = file.to_str().context("entry path")?;
    let snap = Snapshot::read(entry, name)?;
    let r = snap.request(entry, name)?;
    let search = spock_engine::check(
        &snap.program,
        &spock_engine::Options { workers: 1, ..Default::default() },
    );
    assert_eq!(search.outcome.exit_code(), ordinary, "{name}: {:?}", search.outcome);
    if refusal.is_none() {
        let spock_engine::Outcome::Deadlock { trace } = search.outcome else {
            bail!("{name}: expected ordinary deadlock");
        };
        let states: Vec<_> = trace.into_iter().map(|s| s.fields).collect();
        assert_eq!(states, [0, 1, 2].map(|x| vec![IrValue::Int(x)]));
    }
    let route::Scope::FullConstrained(labels) = snap.selected()?.scope() else {
        bail!("expected filtered request");
    };
    let mut filters = Vec::new();
    for l in labels {
        let key = match l.key {
            route::Listing::Constraints => Key::Constraints,
            route::Listing::StepConstraints => Key::StepConstraints,
            _ => bail!("unexpected filter"),
        };
        filters.push(Label { key, position: l.position, method: l.method.clone() });
    }
    let mut duties = vec![Duty::Named(Tag::Step)];
    if snap.program.model.terminal.is_some() {
        duties.push(Duty::At(Predicate::Terminal, 0));
    }
    if snap.program.model.deadlock {
        duties.push(Duty::Named(Tag::Deadlock));
    }
    let mut trace = Vec::new();
    for x in 0..=2 {
        trace.push(Constructor { k: 0, a: vec![WireValue(serde_json::value::to_raw_value(&x)?)] });
    }
    let mut reply = Envelope {
        schema_version: 2,
        model: name.into(),
        request_id: r.request_id.clone(),
        statement: STATEMENT.into(),
        outcome: WireOutcome::AcceptedViolation(Violation {
            scope: Scope::Filtered(Filters { kind: FilterKind::FullConstrained, filters }),
            duties,
            trace,
            failure: Failure::Deadlock,
            slot: None,
        }),
    };
    let check = |reply: &Envelope| {
        Delivery { status: 1, body: serde_json::to_vec(reply)?, checker: "fixture" }.validate(&r)
    };
    let result = check(&reply);
    if let Some(why) = refusal {
        let err = result.err().with_context(|| format!("accepted forged deadlock: {name}"))?;
        assert_eq!(err.to_string(), why, "{name}");
        println!("REFUSED {name} ordinary={ordinary} {err}");
        return Ok(());
    }
    let Finding::Violation(ls, "deadlock", None, path) = result? else {
        bail!("{name}: missing deadlock");
    };
    let states: Vec<_> = path.iter().map(|s| s.get()).collect();
    assert_eq!(states, [r#"{"k":0,"a":[0]}"#, r#"{"k":0,"a":[1]}"#, r#"{"k":0,"a":[2]}"#]);
    assert_eq!(ls.scope["kind"], "full_constrained");
    println!("PASS {name} ordinary={ordinary} deadlock slot=null {}", ls.scope);
    let WireOutcome::AcceptedViolation(v) = &mut reply.outcome else { unreachable!() };
    let Scope::Filtered(f) = &mut v.scope else { unreachable!() };
    if name == "ordered" {
        assert_eq!(
            ls.scope["filters"],
            serde_json::json!([
                {"key":"constraints","position":2,"method":"small"},
                {"key":"step_constraints","position":3,"method":"rises"}
            ])
        );
        f.filters.swap(0, 1);
        let err = check(&reply).err().context("accepted swapped filters")?;
        assert_eq!(err.to_string(), "route mismatch: Order");
        println!("REFUSED {name} {err}");
    } else {
        v.slot = Some(0);
        let err = check(&reply).err().context("accepted deadlock with slot")?;
        assert_eq!(err.to_string(), "unconfirmed trace endpoint");
        println!("REFUSED {name} slot {err}");
    }
    Ok(())
}

#[test]
fn filtered_deadlock_real_stops() -> Result<()> {
    let stop = "init = State::zero; next = State::stop;";
    let state = format!("{stop} constraints = [State::small];");
    deadlock_case("masked_deadlock", &state, 11, None)?;
    deadlock_case("step_stop", &format!("{stop} step_constraints = [State::rises];"), 11, None)?;
    deadlock_case("ordered", &format!("{state} step_constraints = [State::rises];"), 11, None)?;
    // True at 1 does not cut off the step to 2. At 2 terminal is false.
    deadlock_case("unfinished", &format!("{state} terminal = State::halfway;"), 11, None)
}

#[test]
fn filtered_deadlock_rejects_bad_start() -> Result<()> {
    deadlock_case(
        "bad_start",
        "init = State::either; next = State::stop; constraints = [State::positive];",
        11,
        Some("unconfirmed admitted start"),
    )
}

#[test]
fn filtered_deadlock_rejects_bad_state() -> Result<()> {
    deadlock_case(
        "bad_state",
        "init = State::zero; next = State::stop; constraints = [State::skip_one];",
        0,
        Some("unconfirmed admitted edge"),
    )
}

#[test]
fn filtered_deadlock_rejects_bad_step() -> Result<()> {
    deadlock_case(
        "bad_step",
        "init = State::zero; next = State::stop; step_constraints = [State::first];",
        0,
        Some("unconfirmed admitted edge"),
    )
}

#[test]
fn filtered_deadlock_rejects_cut_off() -> Result<()> {
    deadlock_case(
        "cut_off",
        "init = State::zero; next = State::grow; constraints = [State::small];",
        0,
        Some("enabled step at claimed deadlock"),
    )
}

#[test]
fn filtered_deadlock_rejects_allowed() -> Result<()> {
    deadlock_case(
        "allowed",
        "init = State::zero; next = State::wrap; constraints = [State::small];",
        0,
        Some("enabled step at claimed deadlock"),
    )
}

#[test]
fn filtered_deadlock_rejects_self_loop() -> Result<()> {
    deadlock_case(
        "self_loop",
        "init = State::zero; next = State::stay; step_constraints = [State::rises];",
        0,
        Some("enabled step at claimed deadlock"),
    )
}

#[test]
fn filtered_deadlock_rejects_disabled() -> Result<()> {
    deadlock_case(
        "disabled",
        "init = State::zero; next = State::stop; constraints = [State::small]; deadlock = false;",
        0,
        Some("deadlock check disabled"),
    )
}

#[test]
fn filtered_deadlock_rejects_finished() -> Result<()> {
    deadlock_case(
        "finished",
        "init = State::zero; next = State::stop; constraints = [State::small]; terminal = State::done;",
        0,
        Some("terminal state at claimed deadlock"),
    )
}

#[test]
fn filtered_deadlock_rejects_faulting() -> Result<()> {
    deadlock_case(
        "faulting",
        "init = State::zero; next = State::stop; constraints = [State::small]; terminal = State::broken;",
        150,
        Some("cannot confirm nonterminal endpoint"),
    )
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires the separately pinned Rust fixture"]
fn filtered_deadlock_finalized_delivery() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let file = dir.path().join("constrained.spock");
    let entries = "init = State::zero; next = State::stop; constraints = [State::small]; invariants = [State::below_nine];";
    fs::write(&file, format!("{DEADLOCK_SYSTEM}model masked_deadlock {{ {entries} }}"))?;
    let result = run(file.to_str().context("entry path")?, "masked_deadlock").unwrap();
    let Outcome::Violation { failure: "deadlock", slot: None, trace } = result.outcome() else {
        bail!("missing finalized deadlock");
    };
    assert_eq!(trace.len(), 3);
    assert_eq!(
        result.scope().unwrap()["filters"][0],
        serde_json::json!({
            "key":"constraints","position":2,"method":"small"
        })
    );
    Ok(())
}

#[test]
fn framing_is_exact() {
    let bytes = b"\0\0\0\x02{}";
    assert_eq!(read_reply(&bytes[..]).unwrap(), b"{}");
    for (wire, reason) in [
        (bytes[..3].to_vec(), "truncated reply header"),
        (bytes[..5].to_vec(), "truncated reply"),
        (bytes.repeat(2), "second reply header"),
        ([&bytes[..], b"!"].concat(), "trailing reply bytes"),
        ((REPLY as u32 + 1).to_be_bytes().to_vec(), "reply too large"),
    ] {
        assert_eq!(read_reply(&wire[..]).unwrap_err().to_string(), reason);
    }
}

#[test]
fn invalid_entry_never_starts() {
    assert!(matches!(run(IMPORTED,"missing"),Err(Error::Source(s)) if s=="unknown model"));
}

#[test]
fn unsupported_before_checker_setup() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/compiled/");
    for (file, model, reason) in [
        ("language_coverage/draw.spock", "drawn_ok", "reserved probability (random choice)"),
        ("language_coverage/visits.spock", "visits_ok", "reserved time"),
        ("language_coverage/visits.spock", "bounded_ok", "mixed duties"),
        ("language_pairs/last/paths.spock", "follows_toggle_ok", "reserved step properties"),
    ] {
        let result = run(&format!("{root}{file}"), model).err().expect("unsupported model");
        assert!(
            matches!(&result,Error::Unsupported(why) if why.starts_with(reason)),
            "{model} {result:?}"
        );
        println!("REFUSED {model} {result:?}");
    }
}

#[test]
fn reject_ambiguous_or_foreign_answers() -> Result<()> {
    let snap = Snapshot::read(IMPORTED, "below_ok")?;
    let r = snap.request(IMPORTED, "below_ok")?;
    let envelope = Envelope {
        schema_version: 1,
        model: r.model.clone(),
        request_id: r.request_id.clone(),
        statement: STATEMENT.into(),
        outcome: WireOutcome::AcceptedSafe(Safe {
            scope: Scope::Full,
            states: 2,
            duties: vec![
                Duty::Named(Tag::Step),
                Duty::At(Predicate::Invariant, 0),
                Duty::Named(Tag::Deadlock),
            ],
        }),
    };
    let body = serde_json::to_string(&envelope)?;
    let check = |value: String, status| {
        Delivery { status, body: value.into_bytes(), checker: "test" }.validate(&r)
    };
    assert!(matches!(check(body.clone(), 0)?, Finding::Safe(_, 2)));
    let old_id = "0".repeat(64);
    for (from, to, reason) in [
        (r.request_id.as_str(), old_id.as_str(), "foreign request id"),
        ("below_ok", "below_bad", "wrong reply model"),
        ("\"schema_version\":1", "\"schema_version\":2", "wrong reply version"),
        (STATEMENT, "different", "wrong statement"),
        ("\"model\":", "\"model\":\"below_ok\",\"model\":", "duplicate field `model`"),
        ("\"states\":", "\"states\":2,\"st\\u0061tes\":", "duplicate field `states`"),
        ("\"states\":", "\"other\":2,\"states\":", "unknown field `other`"),
        ("\"states\":2", "\"states\":0", "invalid cover size"),
        ("\"deadlock\"", "\"step\"", "duty mismatch"),
    ] {
        let altered = body.replacen(from, to, 1);
        assert_ne!(altered, body);
        let err = check(altered, 0).err().context("accepted changed response")?;
        assert!(format!("{err:#}").contains(reason), "{err:#} expected {reason}");
        println!("REFUSED {reason}");
    }
    for n in ["1e0", "1.0", "-0", "01", "+1"] {
        let changed = body.replacen("\"schema_version\":1", &format!("\"schema_version\":{n}"), 1);
        let err = check(changed, 0).err().context("ambiguous version")?;
        assert_eq!(err.to_string(), "invalid reply schema", "{n}: {err:#}");
    }
    assert_eq!(check(body, 1).err().unwrap().to_string(), "reply exit mismatch");
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires the separately pinned Rust fixture"]
fn runtime_pin_cannot_supply_or_override_build_identity() {
    let path = std::env::current_exe().unwrap().with_file_name("vrai-checker");
    let actual = format!("{:x}", <sha2::Sha256 as sha2::Digest>::digest(fs::read(&path).unwrap()));
    let result = run(IMPORTED, "below_ok");
    match option_env!("VRAI_CHECKER_SHA256") {
        Some(pin) => {
            assert_eq!(pin, actual);
            assert_eq!(result.unwrap().checker_sha256(), pin);
            println!("PASS embedded pin, runtime override ignored");
        }
        None => {
            assert_eq!(std::env::var("VRAI_CHECKER_SHA256").unwrap(), actual);
            assert!(matches!(result, Err(Error::Identity)));
            println!("REFUSED absent build pin despite correct runtime digest");
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires the separately pinned Rust fixture"]
fn exact_runner_both_routes() -> Result<()> {
    let _: fn(&str, &str) -> Result<Validated, Error> = run;
    for (entry, model, version, states, trace, key, method) in [
        (IMPORTED, "below_ok", 1, 2, vec![], "", ""),
        (IMPORTED, "below_bad", 1, 0, vec![0, 2], "", ""),
        (CUTS, "state_cut_ok", 2, 1, vec![], "constraints", "at_start"),
        (CUTS, "step_cut_bad", 2, 0, vec![0, 1, 2], "step_constraints", "successor"),
    ] {
        let reply = run(entry, model).unwrap();
        let pin =
            option_env!("VRAI_CHECKER_SHA256").context("fixture must be pinned at build time")?;
        assert_eq!(reply.checker_sha256(), pin);
        assert_eq!(reply.model(), model);
        assert_eq!(reply.schema_version(), version);
        let snap = Snapshot::read(entry, model)?;
        let r = snap.request(entry, model)?;
        assert_eq!(reply.request_id(), r.request_id);
        let body = reply.reply().get();
        let validate = |s: String| {
            Delivery { body: s.into_bytes(), status: i32::from(states == 0), checker: pin }
                .validate(&r)
        };
        assert!(validate(body.into()).is_ok());
        let expected = serde_json::json!(["step", ["invariant", 0], "deadlock"]);
        assert_eq!(reply.duties().unwrap(), expected.as_array().unwrap());
        if version == 1 {
            assert_eq!(reply.scope().unwrap(), "full");
        } else {
            let expected = serde_json::json!({"kind":"full_constrained","filters":[{"key":key,"position":3,"method":method}]});
            assert_eq!(reply.scope(), Some(&expected));
            let err =
                validate(body.replace(method, "alien")).err().context("accepted wrong method")?;
            assert_eq!(err.to_string(), "route mismatch: Method");
            let err = validate(body.replace("\"position\":3", "\"position\":4"))
                .err()
                .context("accepted wrong position")?;
            assert_eq!(err.to_string(), "route mismatch: Position");
        }
        if states > 0 {
            assert!(matches!(reply.outcome(),Outcome::Safe{states:n} if n==states));
        } else {
            let Outcome::Violation { failure, slot, trace: seen } = reply.outcome() else {
                bail!("missing witness")
            };
            assert_eq!((failure, slot), ("false", Some(0)));
            for n in ["1e0", "1.0", "-0"] {
                let forged = body.replacen("\"a\":[0]", &format!("\"a\":[{n}]"), 1);
                let why = validate(forged).err().context("accepted ambiguous witness integer")?;
                assert_eq!(why.to_string(), "invalid trace value (ElementType)", "{n}");
            }
            let exact: Vec<_> = trace.iter().map(|x| format!(r#"{{"k":0,"a":[{x}]}}"#)).collect();
            assert_eq!(seen.iter().map(|s| s.get()).collect::<Vec<_>>(), exact);
            let err = validate(body.replace("\"slot\":0", "\"slot\":1"))
                .err()
                .context("accepted wrong slot")?;
            assert_eq!(err.to_string(), "wrong failure slot");
        }
        println!("PASS {model} {body}");
    }
    Ok(())
}

#[cfg(target_os = "linux")]
#[test]
#[ignore = "requires the separately pinned Rust fixture"]
fn finalization_precedes_delivery() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let entry = |name| copy_import(dir.path(), name);
    let refusal = run(&entry("refuse")?, "below_ok").unwrap();
    assert!(matches!(
        refusal.outcome(),
        Outcome::Refused { kind: "unsupported", reason: "fixture" }
    ));
    assert!(refusal.scope().is_none() && refusal.duties().is_none());
    for (name, reason) in [("late", "reply exit mismatch"), ("noisy", "checker stderr")] {
        let err = run(&entry(name)?, "below_ok").err().context("delivered after failure")?;
        assert!(matches!(&err, Error::Transport(s) if s==reason), "{err:?}");
        println!("REFUSED {name} {reason}");
    }
    let entry = entry("timeout")?;
    let snap = Snapshot::read(&entry, "below_ok")?;
    let r = snap.request(&entry, "below_ok")?;
    let wire = snap.frame(&r)?;
    assert!(matches!(launch(wire, Instant::now() + Duration::from_secs(2)), Err(Error::Timeout)));
    let missing = dir.path().join("missing");
    assert!(matches!(linux::Image::pin(&missing),Err(Error::Setup(s)) if !s.is_empty()));
    Ok(())
}
