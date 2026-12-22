//! Exercise failure handling at the checker process boundary without a proof.
//! Only these tests can construct a child outside the pinned installation.
use super::*;
use crate::certified_strict::search::report;
use serde_json::json;

fn claim(capture: &Captured, result: Answer) -> Result<Claim> {
    Ok(Claim {
        contract: None,
        schema: result.schema().into(),
        input: capture.stage()?.check(capture)?,
        run: capture.frozen.run.clone(),
        model: capture.frozen.selection.model.clone(),
        result,
    })
}

fn refused(c: &Captured, label: &str, err: anyhow::Error, reason: &str) {
    assert!(err.to_string().contains(reason), "{label}: unexpected {err:#}");
    let engine = json!({"exit": c.output.status.code(), "report": c.public});
    let (exit, out) = report(Err(&err), Some(engine.clone()));
    assert_eq!(exit, 150);
    assert_eq!(out["engine"], engine);
    assert_eq!(out["verdict"], "evidence_failure");
    assert_eq!(out["evidence"], serde_json::Value::Null);
    assert!(out.get("claim").is_none());
    println!("rejected {label}: {err}");
}

fn transport(c: &Captured, bytes: &[u8], mode: &str, label: &str, reason: &str) -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path().canonicalize()?;
    let stage = c.stage()?;
    let input = stage.check(c)?;
    fs::write(root.join("payload"), bytes)?;
    fs::write(root.join("mode"), mode)?;
    fs::write(
        root.join("rust_search_check.py"),
        r#"
from hashlib import sha256
from pathlib import Path
import signal
import sys
root = Path(__file__).parent
mode = (root / "mode").read_text()
data = (root / "payload").read_bytes()
reply = Path("claim.json")
if mode == "indirect":
    reply.symlink_to(root / "payload")
elif mode != "withhold":
    reply.write_bytes(data)
if mode != "silent":
    print("claim-sha256", sha256(data).hexdigest(), file=sys.stderr)
if mode == "rewrite":
    reply.write_bytes(data.replace(b'"slot":0', b'"slot":1'))
print("certified", flush=True)
if mode == "killed":
    signal.raise_signal(signal.SIGKILL)
if mode == "extra":
    print("certified")
sys.exit(1 if mode == "failed" else 0)
"#,
    )?;
    if mode == "prior" {
        fs::write(stage.directory.path().join("claim.json"), bytes)?;
    }
    let checker = Checker {
        root,
        python: PathBuf::from("/usr/bin/python3"),
        deadlock_replay: false,
        source_profile: false,
        seal: sha256(b"transport test").map_err(failure)?,
    };
    let err = checker.verify(c, &stage, input).err().expect(label);
    if mode == "withhold" {
        assert_eq!(
            err.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::NotFound
        );
    }
    refused(c, label, err, reason);
    Ok(())
}

fn replay(name: &str, occurrence: u32, slot: u32, trace_states: usize) -> Answer {
    Answer::Invariant { name: name.into(), occurrence, slot, trace_states }
}

fn contradict(c: &Captured, result: Answer, label: &str, reason: &str) -> Result<()> {
    // Require the specific contradiction before looking for an installation
    // pin or a successful verifier. No process is attested by this test.
    let err = c.accepted(claim(c, result)?, CheckerVerdict::not_run()).expect_err(label);
    refused(c, label, err, reason);
    Ok(())
}

pub(in crate::certified_strict::search) fn replies(one: &Captured, two: &Captured) -> Result<()> {
    contradict(
        two,
        Answer::Deadlock { trace_states: 5 },
        "deadlock for named failure",
        "checked conclusion contradicts the engine",
    )?;
    let name = "State::no_lost_update";
    // Even a replacement provider returning an otherwise matching positive
    // process verdict cannot authorize either polarity for a bound action.
    for (capture, result) in [(one, Answer::Closure { entries: 3 }), (two, replay(name, 0, 0, 5))] {
        let answer = claim(capture, result)?;
        let process = CheckerVerdict::from_process(answer.input.clone(), Some(0), b"certified\n");
        let err = capture.accepted(answer, process).expect_err("continuation bypass");
        refused(capture, "alternate provider", err, crate::certified_strict::order::UNSUPPORTED);
    }
    let original = claim(two, replay(name, 0, 0, 5))?;
    let bytes = serde_json::to_vec(&original)?;
    for (mode, reason) in [
        ("prior", "unexpected prior reply"),
        ("failed", "B1/B2 verifier Some(1)"),
        ("killed", "B1/B2 verifier None"),
        ("withhold", ""),
        ("extra", "B1/B2 verifier Some(0)"),
        ("indirect", "missing or indirect checked reply"),
        ("silent", "reply differs from checker process"),
        ("rewrite", "reply differs from checker process"),
    ] {
        transport(two, &bytes, mode, &format!("checker reply {mode}"), reason)?;
    }
    let other = claim(one, Answer::Closure { entries: 3 })?;
    for label in ["schema", "input", "model", "run"] {
        let mut changed = claim(two, replay(name, 0, 0, 5))?;
        match label {
            "schema" => changed.schema.push('0'),
            "input" => changed.input = other.input.clone(),
            "model" => changed.model = other.model.clone(),
            _ => changed.run = other.run.clone(),
        }
        let resealed = serde_json::to_vec(&changed)?;
        assert_ne!(bytes, resealed);
        transport(
            two,
            &resealed,
            "reseal",
            &format!("resealed reply {label}"),
            "reply identity differs",
        )?;
    }
    let malformed =
        |payload: &[u8], label, reason| transport(two, payload, "reseal", label, reason);
    let mut unknown = serde_json::to_value(&original)?;
    unknown["result"]["witness"] = json!(null);
    malformed(&serde_json::to_vec(&unknown)?, "extra reply field", "unknown field")?;
    let mut wrong_type = serde_json::to_value(&original)?;
    wrong_type["result"]["slot"] = json!(false);
    malformed(&serde_json::to_vec(&wrong_type)?, "boolean slot", "invalid type")?;
    let duplicated = std::str::from_utf8(&bytes)?.replace("\"slot\":0", "\"slot\":1,\"slot\":0");
    malformed(duplicated.as_bytes(), "duplicate reply slot", "duplicate JSON key")?;

    let crossed = "checked conclusion contradicts the engine";
    contradict(one, replay(name, 0, 0, 5), "replay for closure", crossed)?;
    contradict(two, Answer::Closure { entries: 5 }, "closure for replay", crossed)?;
    contradict(one, Answer::Closure { entries: 2 }, "partial closure", "wrong closure count")?;
    contradict(two, replay(name, 1, 1, 5), "extra occurrence", "unrequested occurrence")?;
    let mismatch = "replay does not identify this request and trace";
    contradict(two, replay("State::valid", 0, 0, 5), "wrong failure", mismatch)?;
    contradict(two, replay(name, 0, 2, 5), "impossible generated prefix", mismatch)?;
    contradict(two, replay(name, 0, 0, 4), "truncated reply trace", mismatch)
}

pub(in crate::certified_strict::search) fn blocked(c: &mut Captured) -> Result<()> {
    let answer = || Answer::Deadlock { trace_states: 3 };
    let crossed = "checked conclusion contradicts the engine";
    contradict(c, replay("State::bounded", 0, 0, 3), "predicate for deadlock", crossed)?;
    contradict(c, Answer::Closure { entries: 3 }, "closure for deadlock", crossed)?;
    contradict(
        c,
        Answer::Deadlock { trace_states: 2 },
        "short deadlock reply",
        "wrong mandatory replay trace",
    )?;
    let mut wrong = claim(c, answer())?;
    wrong.schema = "vrai.rust-search-claim/1".into();
    transport(
        c,
        &serde_json::to_vec(&wrong)?,
        "reseal",
        "legacy mandatory reply",
        "reply identity differs",
    )?;
    for field in ["name", "occurrence", "slot"] {
        let mut malformed = serde_json::to_value(claim(c, answer())?)?;
        malformed["result"][field] = json!(0);
        transport(c, &serde_json::to_vec(&malformed)?, "reseal", field, "unknown field")?;
    }
    for field in ["input", "model", "run"] {
        let mut changed = claim(c, answer())?;
        match field {
            "input" => changed.input = sha256(b"foreign packet").map_err(failure)?,
            "model" => changed.model = "mc".into(),
            _ => changed.run = "0".repeat(64),
        }
        transport(
            c,
            &serde_json::to_vec(&changed)?,
            "reseal",
            &format!("resealed mandatory {field}"),
            "reply identity differs",
        )?;
    }
    if let Some(checker) = &mut c.frozen.checker {
        // Exercise rejection past the selection guard even on the old install.
        // Neither call has a successful process for this input.
        checker.deadlock_replay = true;
        contradict(c, answer(), "mandatory without process", "source claim rejected: Missing")?;
        let other = sha256(b"foreign receipt").map_err(failure)?;
        let process = CheckerVerdict::from_process(other, Some(0), b"certified\n");
        let err = c.accepted(claim(c, answer())?, process).expect_err("foreign receipt");
        refused(c, "foreign mandatory receipt", err, "Rejected(Receipt");
    }
    if let Some(checker) = &mut c.frozen.checker {
        checker.deadlock_replay = false;
    }
    contradict(c, answer(), "closure-only installation", "unapproved mandatory replay")
}
