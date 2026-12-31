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
