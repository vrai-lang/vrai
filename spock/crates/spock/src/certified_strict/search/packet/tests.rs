//! Exercised by experimental-rust-evidence-accept. No packet injection in the CLI.
mod substitutions;
use super::*;
use crate::certified_strict::search::{collect, input::Call, observe, report};
use std::{ffi::OsString, path::Path};

fn search(directory: &Path, source: &Path, model: &str) -> Result<Captured> {
    let args: Vec<OsString> = vec![
        "check".into(),
        "--experimental-certified-run".into(),
        "--experimental-require-certification".into(),
        source.as_os_str().to_owned(),
        "--model".into(),
        model.into(),
    ];
    let call = Call::read(&args, &[source.to_owned()], Some(model), None)?;
    collect(directory, call)
}

fn capture(directory: &Path, source: &Path, model: &str) -> Result<Captured> {
    let capture = search(directory, source, model)?;
    let staged = capture.stage()?;
    let digest = staged.check(&capture)?;
    capture.frozen.recheck()?;
    assert_eq!(staged.check(&capture)?, digest);
    assert!(!staged.directory.path().join("claim.json").exists());
    Ok(capture)
}

#[test]
#[ignore = "just b3-integration supplies the isolated B3 installation"]
fn unreviewed_deadlock_closure_keeps_the_result_without_materializing_the_cover() -> Result<()> {
    let directory = std::env::var("VRAI_B3_INSTALL")?;
    let tmp = tempfile::tempdir()?;
    let source = tmp.path().canonicalize()?.join("two_phase_handshake.spock");
    // Same model, transitions and filename as the reviewed closure, different source digest.
    let mut body = fs::read(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../specs/two_phase_handshake.spock"),
    )?;
    body.push(b'\n');
    fs::write(&source, body)?;
    let run = search(Path::new(&directory), &source, "mc")?;
    assert_eq!(run.output.status.code(), Some(0));
    assert_eq!(run.observed.report.distinct, 4);
    assert_eq!(run.observed.report.outcome, Outcome::Ok);
    let rows = std::str::from_utf8(&run.output.stderr)?
        .lines()
        .filter(|line| line.starts_with("#273 row "))
        .count();
    assert_eq!(rows, 0, "the engine serialized a cover that cannot be submitted");
    assert!(run.observed.cover.is_empty());
    assert!(run.stage().is_err(), "a summary cannot be staged as a closure");
    Ok(())
}

fn reject(capture: &Captured, label: &str, packet: Value, reason: &str) -> Result<()> {
    // Give the substitute a fresh staging record and matching byte digest.
    // The only independent authority left is the original parent observation.
    let staged = Staged { directory: tempfile::tempdir()?, bytes: serde_json::to_vec(&packet)? };
    let path = staged.directory.path().join("rust-run.json");
    fs::write(&path, &staged.bytes)?;
    let seal = sha256(&fs::read(path)?).map_err(failure)?;
    assert_eq!(seal, sha256(&staged.bytes).map_err(failure)?);
    assert_ne!(packet, serde_json::to_value(capture.packet()?)?, "vacuous {label}");
    let err = staged.check(capture).expect_err(label);
    assert!(err.to_string().contains(reason), "{label}: unexpected {err:#}");
    let engine = json!({"exit": capture.output.status.code(), "report": capture.public});
    let (exit, result) = report(Err(&err), Some(engine.clone()));
    assert_eq!(exit, 150);
    assert_eq!(result["engine"], engine);
    assert_eq!(result["verdict"], "evidence_failure");
    assert!(result["evidence"].is_null());
    assert!(!staged.directory.path().join("claim.json").exists());
    println!("rejected {label}: {err}");
    Ok(())
}

// #581 SemCorruptControls.interleaving_not_detected. Keep the map keys
// in order. Exchange the two processes' program counters, not their IDs.
fn switch_interleaving(rows: &mut [Row]) {
    assert_eq!(rows.len(), 5);
    let before = rows.to_vec();
    let expected = [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)];
    for (row, pair) in rows.iter_mut().zip(expected) {
        let Row::Struct(_, fields) = row else { panic!("state") };
        let [Row::Int(_), Row::Map(pc), Row::Map(_)] = fields.as_mut_slice() else {
            panic!("fields")
        };
        let [(Row::Atom(_, 0), a), (Row::Atom(_, 1), b)] = pc.as_mut_slice() else { panic!("pc") };
        let (Row::Ctor(_, left, _), Row::Ctor(_, right, _)) = (&*a, &*b) else {
            panic!("pc values")
        };
        assert_eq!((*left, *right), pair);
        std::mem::swap(a, b);
    }
    assert_eq!(before[0], rows[0]);
    assert_ne!(before[1], rows[1]);
    assert_eq!(before[2], rows[2]);
    assert_ne!(before[3], rows[3]);
    assert_eq!(before[4], rows[4]);
}

fn corrupt_events(capture: &Captured) -> Result<()> {
    let raw = std::str::from_utf8(&capture.output.stderr)?;
    let event =
        raw.lines().find(|s| s.starts_with("#273 execution ")).context("no execution event")?;
    let mut changed = decode(event.trim_start_matches("#273 execution ").as_bytes())?;
    changed["total_actions"].as_array_mut().unwrap().push(json!(4294967295u32));
    for (name, replacement, reason) in [
        ("missing execution", String::new(), "reordered search events"),
        ("duplicate execution", format!("{event}\n{event}"), "unexpected or repeated cover event"),
        ("derived actions", format!("#273 execution {changed}"), "executed program"),
    ] {
        let mut child = capture.output.clone();
        child.stderr = raw.replacen(event, &replacement, 1).into_bytes();
        let err = observe::observe(&capture.frozen, &child, &capture.public).err().expect(name);
        assert!(err.to_string().contains(reason), "{name}: {err}");
        println!("rejected {name}: {err}");
    }
    let result = raw.lines().find(|s| s.starts_with("#273 result ")).context("no result")?;
    let mut cached = decode(result.trim_start_matches("#273 result ").as_bytes())?;
    cached["cached"] = json!(true);
    let mut child = capture.output.clone();
    child.stderr = raw.replacen(result, &format!("#273 result {cached}"), 1).into_bytes();
    let err = observe::observe(&capture.frozen, &child, &capture.public).err().unwrap();
    assert!(err.to_string().contains("result identity"));
    println!("rejected cached result: {err}");
    let mut public = capture.public.clone();
    public["trace"].as_array_mut().unwrap().remove(1);
    let err = observe::observe(&capture.frozen, &capture.output, &public).err().unwrap();
    assert!(err.to_string().contains("public report differs"));
    println!("rejected public trace: {err}");
    Ok(())
}

fn same_cover_substitutions(directory: &Path, source: &Path, one: &Captured) -> Result<()> {
    let repeated = capture(directory, source, "one_proc")?;
    assert_eq!(one.observed.cover, repeated.observed.cover);
    assert_ne!(one.frozen.run, repeated.frozen.run);
    reject(
        one,
        "same model stale run",
        serde_json::to_value(repeated.packet()?)?,
        "staged packet differs",
    )?;

    let scratch = tempfile::tempdir()?;
    let file = scratch.path().canonicalize()?.join("lost_update.spock");
    let body = fs::read_to_string(source)?;
    fs::write(&file, body.replace("== Read;", "== Read && self.x == 0;"))?;
    let modified = capture(directory, &file, "one_proc")?;
    assert_eq!(one.observed.cover, modified.observed.cover);
    assert_ne!(one.frozen.inputs.program, modified.frozen.inputs.program);
    let mut graph = one.packet()?;
    graph.graph = &modified.frozen.inputs.graph;
    reject(one, "changed guard graph only", serde_json::to_value(graph)?, "staged packet differs")?;
    reject(
        one,
        "changed guard same cover",
        serde_json::to_value(modified.packet()?)?,
        "staged packet differs",
    )?;
    fs::write(&file, format!("{}\n", fs::read_to_string(&file)?))?;
    let err = modified.frozen.recheck().expect_err("ignored byte-only edit");
    assert!(err.to_string().contains("original inputs changed"));
    println!("rejected byte-only edit: {err}");
    Ok(())
}

#[test]
#[ignore = "just b3-integration supplies the isolated B3 installation"]
fn enabled_refusal_checks_the_generated_initial_predicate() -> Result<()> {
    let directory = std::env::var("VRAI_B3_INSTALL")?;
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/continuation_enabled/enabled_through_bind.spock");
    let run = capture(Path::new(&directory), &source, "test")?;
    let loaded = run.frozen.inputs.before_properties.as_ref().context("original IR")?;
    assert_eq!(run.output.status.code(), Some(0));
    assert_eq!(run.packet()?.program.fns.len(), loaded.fns.len() + 1);
    let staged = run.stage()?;
    assert!(!run.check_order(&staged.check(&run)?)?);

    let raw = std::str::from_utf8(&run.output.stderr)?;
    let prefix = "#273 execution ";
    let line = raw.lines().find(|s| s.starts_with(prefix)).context("execution")?;
    let mut event = decode(line.trim_start_matches(prefix).as_bytes())?;
    let functions = event["program"]["fns"].as_array_mut().context("functions")?;
    functions.last_mut().context("initial predicate")?["body"]["kind"] = json!({"Bool": true});
    let mut child = run.output.clone();
    child.stderr = raw.replacen(line, &format!("{prefix}{event}"), 1).into_bytes();
    let error =
        observe::observe(&run.frozen, &child, &run.public).err().expect("changed predicate");
    assert!(error.to_string().contains("executed program"), "{error}");
    println!("rejected substituted refinement initial predicate: {error}");
    Ok(())
}

#[test]
#[ignore = "just b3-integration supplies the isolated B3 installation"]
fn retained_engine_observation_rejects_resealed_substitutions() -> Result<()> {
    let directory = std::env::var("VRAI_B3_INSTALL")?;
    let scratch = std::env::var("VRAI_B3_SCRATCH")?;
    let directory = Path::new(&directory);
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../specs/lost_update.spock")
        .canonicalize()?;
    let one = capture(directory, &source, "one_proc")?;
    let two = capture(directory, &source, "two_procs")?;
    let commit = capture(directory, &source.with_file_name("tcommit.spock"), "three_rms")?;
    assert_eq!(one.output.status.code(), Some(0));
    assert_eq!(two.output.status.code(), Some(12));
    assert_eq!(commit.output.status.code(), Some(0));
    assert_eq!(commit.observed.cover.len(), 34);
    assert_eq!(one.observed.cover.len(), 3);
    assert_ne!(one.frozen.run, two.frozen.run);
    assert_ne!(commit.frozen.run, one.frozen.run);
    assert_ne!(commit.frozen.run, two.frozen.run);
    for c in [&one, &two, &commit] {
        let folder = Path::new(&scratch).join(&c.frozen.selection.model);
        fs::create_dir(&folder)?;
        fs::write(folder.join("stdout"), &c.output.stdout)?;
        fs::write(folder.join("stderr"), &c.output.stderr)?;
        fs::write(folder.join("rust-run.json"), &c.stage()?.bytes)?;
    }
    let other = serde_json::to_value(one.packet()?)?;
    reject(&commit, "Lost Update for tcommit", other.clone(), "staged cover differs")?;
    reject(
        &one,
        "tcommit for Lost Update",
        serde_json::to_value(commit.packet()?)?,
        "staged cover differs",
    )?;
    let mut changed = serde_json::to_value(commit.packet()?)?;
    changed["requests"] = other["requests"].clone();
    reject(&commit, "foreign tcommit request", changed, "staged packet differs")?;
    let mut relabelled = serde_json::to_value(commit.packet()?)?;
    for key in ["requested", "observed", "options", "requests"] {
        relabelled[key] = other[key].clone();
    }
    reject(&commit, "wrong proof family on intact cover", relabelled, "staged packet differs")?;
    let mut missing = commit.packet()?;
    missing.cover = &missing.cover[..33];
    missing.distinct = 33;
    reject(
        &commit,
        "tcommit state removed",
        serde_json::to_value(missing)?,
        "staged cover differs",
    )?;
    reject(
        &one,
        "two_procs for one_proc",
        serde_json::to_value(two.packet()?)?,
        "trace on a closure",
    )?;
    reject(
        &two,
        "one_proc for two_procs",
        serde_json::to_value(one.packet()?)?,
        "staged trace differs",
    )?;
    let mut interleaving = two.packet()?;
    assert_eq!(interleaving.name, "State::no_lost_update");
    switch_interleaving(&mut interleaving.rows);
    reject(
        &two,
        "alternate legal interleaving",
        serde_json::to_value(interleaving)?,
        "staged trace differs",
    )?;

    let mut missing = one.packet()?;
    missing.cover = &one.observed.cover[..2];
    missing.distinct = 2;
    reject(
        &one,
        "dropped state and count",
        serde_json::to_value(missing)?,
        "staged cover differs",
    )?;

    let other = serde_json::to_value(one.packet()?)?;
    let original = serde_json::to_value(two.packet()?)?;
    let reject_field = |name: &str, value: Value| -> Result<()> {
        let mut substituted = original.clone();
        assert_ne!(substituted[name], value, "vacuous {name} mutation");
        substituted[name] = value;
        reject(&two, name, substituted, "staged packet differs")
    };
    for key in
        ["program", "requests", "options", "observed", "requested", "capture", "exit", "origin"]
    {
        reject_field(key, other[key].clone())?;
    }
    let mut reversed = two.frozen.call.options.clone();
    reversed.reverse();
    reject_field("options", json!(reversed))?;
    reject_field("mandatory", json!([Mandatory::Initialization]))?;
    reject_field("cached", json!(true))?;
    reject_field("name", json!("State::terminated"))?;
    let mut settings = settings();
    settings["workers"] = json!(2);
    let mut altered = original.clone();
    for key in ["requested", "observed", "origin"] {
        altered[key]["settings"] = json!(digest(&settings)?);
    }
    altered["settings"] = settings;
    reject(&two, "resealed settings", altered, "staged packet differs")?;
    let mut stale = original.clone();
    for key in ["requested", "observed", "origin"] {
        stale[key]["run"] = json!(one.frozen.run);
    }
    reject(&two, "stale nonce", stale, "staged packet differs")?;
    let mut crossed = original.clone();
    for key in ["requested", "observed", "origin"] {
        crossed[key]["model"] = json!("one_proc");
        crossed[key]["bindings"] = other["requested"]["bindings"].clone();
    }
    crossed["options"] = other["options"].clone();
    reject(&two, "relabelled model and bindings", crossed, "staged packet differs")?;
    corrupt_events(&two)?;
    same_cover_substitutions(directory, &source, &one)?;
    substitutions::run(directory, &source, &one, &two)?;
    crate::certified_strict::search::checker::tests::replies(&one, &two)?;
    Ok(())
}

#[test]
#[ignore = "just b3-integration supplies the isolated B3 installation"]
fn handshake_binds_deadlock_to_the_original_search_and_all_four_states() -> Result<()> {
    let directory = std::env::var("VRAI_B3_INSTALL")?;
    let scratch = std::env::var("VRAI_B3_SCRATCH")?;
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../specs/two_phase_handshake.spock")
        .canonicalize()?;
    let run = capture(Path::new(&directory), &source, "mc")?;
    let packet = run.packet()?;
    assert!(packet.program.model.deadlock);
    assert_eq!(packet.exit, 0);
    assert_eq!(packet.distinct, 4);
    assert_eq!(packet.cover.len(), 4);
    let mut summary = run.output.clone();
    summary.stderr = std::str::from_utf8(&run.output.stderr)?
        .lines()
        .filter(|line| !line.starts_with("#273 row "))
        .collect::<Vec<_>>()
        .join("\n")
        .into_bytes();
    assert!(
        observe::observe(&run.frozen, &summary, &run.public)
            .is_err_and(|err| err.to_string() == "incomplete cover")
    );
    let mut mandatory =
        BTreeSet::from([Mandatory::Initialization, Mandatory::TypeChecks, Mandatory::Deadlock]);
    assert_eq!(packet.mandatory, &mandatory);
    let folder = Path::new(&scratch).join("mc");
    fs::create_dir(&folder)?;
    fs::write(folder.join("stdout"), &run.output.stdout)?;
    fs::write(folder.join("stderr"), &run.output.stderr)?;
    fs::write(folder.join("rust-run.json"), &run.stage()?.bytes)?;

    let mut short = run.packet()?;
    short.cover = &packet.cover[..3];
    short.distinct = 3;
    reject(
        &run,
        "missing handshake successor",
        serde_json::to_value(short)?,
        "staged cover differs",
    )?;
    mandatory.remove(&Mandatory::Deadlock);
    let mut missing = run.packet()?;
    missing.mandatory = &mandatory;
    reject(&run, "dropped deadlock", serde_json::to_value(&missing)?, "staged packet differs")?;
    let mut disabled = packet.program.clone();
    disabled.model.deadlock = false;
    missing.program = &disabled;
    reject(
        &run,
        "disabled deadlock and inventory",
        serde_json::to_value(missing)?,
        "staged packet differs",
    )?;
    Ok(())
}

#[test]
#[ignore = "just closure-capture supplies the isolated B3 installation"]
fn blocked_trace_is_bound_to_the_original_exit_11_and_policy() -> Result<()> {
    let directory = std::env::var("VRAI_B3_INSTALL")?;
    let scratch = std::env::var("VRAI_B3_SCRATCH")?;
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../formal/experimental/deadlock/halt.spock")
        .canonicalize()?;
    let mut run = capture(Path::new(&directory), &source, "halt")?;
    let packet = run.packet()?;
    assert_eq!(packet.schema, "vrai.rust-search/2");
    assert_eq!(packet.exit, 11);
    assert!(packet.program.model.deadlock && packet.name.is_empty() && packet.cover.is_empty());
    assert!(packet.origin == Some(&packet.requested));
    assert_eq!(
        packet.mandatory,
        &BTreeSet::from([Mandatory::Initialization, Mandatory::TypeChecks, Mandatory::Deadlock])
    );
    let expected: Vec<_> =
        (0..3).map(|x| Row::Struct(packet.program.state, vec![Row::Int(x)])).collect();
    assert_eq!(packet.rows, expected);
    let folder = Path::new(&scratch).join("halt");
    fs::create_dir(&folder)?;
    fs::write(folder.join("stdout"), &run.output.stdout)?;
    fs::write(folder.join("stderr"), &run.output.stderr)?;
    fs::write(folder.join("rust-run.json"), &run.stage()?.bytes)?;
    let mut skipped = run.packet()?;
    skipped.rows.remove(1);
    reject(&run, "skipped step", serde_json::to_value(skipped)?, "staged trace differs")?;
    let mut reordered = run.packet()?;
    reordered.rows.swap(0, 1);
    reject(&run, "wrong trace order", serde_json::to_value(reordered)?, "staged trace differs")?;
    let mut disabled = packet.program.clone();
    disabled.model.deadlock = false;
    let missing = BTreeSet::from([Mandatory::Initialization, Mandatory::TypeChecks]);
    let mut changed = run.packet()?;
    changed.program = &disabled;
    changed.mandatory = &missing;
    reject(&run, "disabled replay", serde_json::to_value(changed)?, "staged packet differs")?;
    for (field, value) in [
        ("origin", Value::Null),
        ("exit", json!(12)),
        ("name", json!("State::bounded")),
        ("schema", json!("vrai.rust-search/1")),
    ] {
        let mut other = serde_json::to_value(&packet)?;
        other[field] = value;
        reject(&run, field, other, "staged packet differs")?;
    }
    crate::certified_strict::search::checker::tests::blocked(&mut run)
}

#[test]
#[ignore = "b3-source-check supplies the experimental installation"]
fn crossed_issuers() -> Result<()> {
    let directory = std::env::var("VRAI_B3_INSTALL")?;
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures");
    for (model, expected, crossed) in [
        ("b0_safe", Contract::Source, Contract::Recording),
        ("continuation_free", Contract::Recording, Contract::Source),
    ] {
        let run = capture(Path::new(&directory), &fixtures.join(format!("{model}.spock")), model)?;
        assert_eq!(run.contract(), Some(expected));
        let checker = run.frozen.checker.as_ref().context("missing checker")?;
        let mut packet = run.packet()?;
        packet.contract = Some(crossed);
        let staged =
            Staged { directory: tempfile::tempdir()?, bytes: serde_json::to_vec(&packet)? };
        fs::write(staged.directory.path().join("rust-run.json"), &staged.bytes)?;
        let digest = sha256(&staged.bytes).map_err(failure)?;
        let err = checker.verify(&run, &staged, digest).err().context("crossed issuer accepted")?;
        assert!(err.to_string().contains("wrong issuing contract"), "{model}: {err:#}");
        assert!(!staged.directory.path().join("claim.json").exists());
    }
    Ok(())
}

#[cfg(feature = "experimental-p2-capture")]
#[test]
#[ignore = "formal/experimental/p2 supplies a fresh, checker-free installation"]
fn p2_terminal_capture() -> Result<()> {
    let directory = std::env::var("VRAI_B3_INSTALL")?;
    let scratch = std::env::var("VRAI_B3_SCRATCH")?;
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../specs/two_phase_handshake.spock")
        .canonicalize()?;
    // Keep the ordinary strict capture as a live #608 negative control.
    let baseline = capture(Path::new(&directory), &source, "mc")?;
    let original = baseline.stage()?;
    assert!(!baseline.check_order(&original.check(&baseline)?)?);
    let mut parent = baseline.frozen;
    ensure!(parent.checker.is_none(), "P2 is capture only");
    parent.run = crate::certified_strict::nonce().map_err(failure)?;
    parent.env.insert("VRAI_CAPTURE".into(), parent.run.clone());
    parent.env.insert("VRAI_P2_TERMINAL".into(), "1".into());
    parent.inputs.program = parent.inputs.program.terminal_choice()?;
    parent.recheck()?;
    let run = Captured::search(parent)?;
    let staged = run.stage()?;
    let input = staged.check(&run)?;
    assert!(run.check_order(&input)?);
    let packet = run.packet()?;
    assert_eq!(packet.exit, 0);
    assert_eq!(packet.distinct, 4);
    assert_eq!(packet.cover.len(), 4);
    assert_eq!(packet.cover, baseline.observed.cover);
    assert_eq!(packet.program.terminal_calls.len(), 2);
    assert!(!has_continuation(packet.program));
    assert_eq!(packet.program.total_actions, packet.program.compute_total_actions());
    let mut wrong = packet.program.clone();
    wrong.terminal_calls.swap(0, 1);
    let mut forged = run.packet()?;
    forged.program = &wrong;
    reject(
        &run,
        "reassigned terminal calls",
        serde_json::to_value(forged)?,
        "staged packet differs",
    )?;
    let mut short = run.packet()?;
    short.cover = &packet.cover[..3];
    short.distinct = 3;
    reject(
        &run,
        "missing terminal successor",
        serde_json::to_value(short)?,
        "staged cover differs",
    )?;
    run.frozen.recheck()?;
    assert_eq!(input, staged.check(&run)?);
    let folder = Path::new(&scratch).join("terminal");
    fs::create_dir(&folder)?;
    fs::write(folder.join("expected.json"), serde_json::to_vec(&packet.requested)?)?;
    fs::write(folder.join("input"), input.as_str())?;
    fs::write(folder.join("stderr"), &run.output.stderr)?;
    fs::write(folder.join("stdout"), &run.output.stdout)?;
    fs::write(folder.join("original.json"), &original.bytes)?;
    fs::write(folder.join("rust-run.json"), &staged.bytes)?;
    println!(
        "P2 rows=4 binds=0 calls=2 packet={} ir={}",
        input.as_str(),
        run.observed.executed_ir.as_str()
    );
    Ok(())
}

#[cfg(feature = "experimental-handshake-installed")]
#[test]
#[ignore = "requires a sealed handshake installation"]
fn handshake_refuses_crossed_inputs_without_recording_retry() -> Result<()> {
    let directory = std::env::var("VRAI_B3_INSTALL")?;
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../specs/two_phase_handshake.spock")
        .canonicalize()?;
    let run = capture(Path::new(&directory), &source, "mc")?;
    assert_eq!(run.contract(), Some(Contract::Handshake));
    let checker = run.frozen.checker.as_ref().context("missing handshake checker")?;
    // Bypass the first custody check to exercise the sealed provider independently.
    let refuse = |packet: Packet<'_>, reason: &str| -> Result<()> {
        let staged =
            Staged { directory: tempfile::tempdir()?, bytes: serde_json::to_vec(&packet)? };
        fs::write(staged.directory.path().join("rust-run.json"), &staged.bytes)?;
        assert!(staged.check(&run).is_err());
        let digest = sha256(&staged.bytes).map_err(failure)?;
        let err = checker.verify(&run, &staged, digest).err().context("forged input accepted")?;
        assert!(err.to_string().contains(reason), "{err:#}");
        assert!(!staged.directory.path().join("claim.json").exists());
        Ok(())
    };
    let mut crossed = run.packet()?;
    crossed.requested.run = crate::certified_strict::nonce().map_err(failure)?;
    refuse(crossed, "crossed invocation")?;

    let mut changed = run.frozen.inputs.program.clone();
    changed.terminal_calls[0].call.lo += 1;
    let mut site = run.packet()?;
    site.program = &changed;
    refuse(site, "terminal program mismatch")?;

    let original = crate::certified_strict::Local::load(&run.frozen.selection).map_err(failure)?;
    assert!(has_continuation(&original.program));
    let mut residual = run.packet()?;
    residual.program = &original.program;
    refuse(residual, "terminal program mismatch")?;

    let mut recording = run.packet()?;
    recording.schema = "vrai.rust-search/3";
    recording.contract = Some(Contract::Recording);
    refuse(recording, "expected checker-free packet")
}

#[cfg(feature = "experimental-quantified-installed")]
#[test]
#[ignore = "just quantified-tests supplies the sealed /3 installation"]
fn quantified_packet_binds_original_calls_and_residual_order() -> Result<()> {
    let directory = std::env::var("VRAI_B3_INSTALL")?;
    let source =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../specs/tcommit.spock").canonicalize()?;
    let run = capture(Path::new(&directory), &source, "three_rms")?;
    let staged = run.stage()?;
    assert!(run.check_order(&staged.check(&run)?)?);
    #[cfg(not(feature = "experimental-multi-issuer"))]
    assert_eq!(run.contract(), Some(Contract::Recording));
    #[cfg(feature = "experimental-multi-issuer")]
    assert_eq!(run.contract(), Some(Contract::TCommit));
    let packet = run.packet()?;
    assert_eq!((packet.distinct, packet.cover.len()), (34, 34));
    let original =
        spock_types::load("tcommit.spock", &fs::read_to_string(&source)?, Some("three_rms"))
            .expect("load original");
    let wire = decode(&staged.bytes)?;
    #[cfg(feature = "experimental-multi-issuer")]
    let wire = &wire["packet"];
    let restored: Program = serde_json::from_value(wire["program"].clone())?;
    assert_eq!(&original.restore_quantified_terminal(restored)?, packet.program);
    assert!(has_continuation(&original));
    for label in ["crossed calls", "altered span", "stripped sites", "residual bind"] {
        let mut wrong = packet.program.clone();
        match label {
            "crossed calls" => wrong.terminal_calls.swap(0, 1),
            "altered span" => {
                let arg = wrong.terminal_calls[1].argument.as_mut().context("missing argument")?;
                arg.lo -= 1;
                arg.hi -= 1;
            }
            "stripped sites" => wrong.terminal_calls.clear(),
            _ => wrong = original.clone(),
        }
        let mut forged = run.packet()?;
        forged.program = &wrong;
        reject(&run, label, decode(&run.wire(&forged)?)?, "staged packet differs")?;
    }
    let mut short = run.packet()?;
    short.cover = &packet.cover[..33];
    short.distinct = 33;
    reject(&run, "short quantified cover", decode(&run.wire(&short)?)?, "staged")?;
    let mut crossed = run.packet()?;
    crossed.contract = Some(Contract::Source);
    reject(&run, "crossed issuer", decode(&run.wire(&crossed)?)?, "staged packet differs")?;

    #[cfg(feature = "experimental-multi-issuer")]
    for tag in [Contract::Recording, Contract::Handshake, Contract::Source, Contract::Deadlock] {
        let mut mixed = decode(&staged.bytes)?;
        mixed["contract"] = serde_json::to_value(tag)?;
        reject(&run, "foreign tcommit tag", mixed.clone(), "staged packet differs")?;
        let bad = Staged { directory: tempfile::tempdir()?, bytes: serde_json::to_vec(&mixed)? };
        fs::write(bad.directory.path().join("rust-run.json"), &bad.bytes)?;
        let digest = sha256(&bad.bytes).map_err(failure)?;
        let checker = run.frozen.checker.as_ref().context("missing checker")?;
        let err = checker.verify(&run, &bad, digest).err().context("foreign tag accepted")?;
        assert!(err.to_string().contains("wrong tcommit contract"), "{err:#}");
        assert!(!bad.directory.path().join("claim.json").exists());
    }

    // Same filename and executable model, different source bytes. Preserve
    // the ordinary search and refuse the residual binds at both order checks.
    let tmp = tempfile::tempdir()?;
    let altered = tmp.path().join("tcommit.spock");
    fs::write(&altered, format!("{}\n", fs::read_to_string(&source)?))?;
    let other = capture(Path::new(&directory), &altered.canonicalize()?, "three_rms")?;
    assert_eq!(other.observed.cover, run.observed.cover);
    assert_eq!(other.frozen.inputs.program, original);
    let raw = other.stage()?;
    let digest = raw.check(&other)?;
    assert!(!other.check_order(&digest)?);
    let checker = other.frozen.checker.as_ref().context("missing checker")?;
    let err = checker.verify(&other, &raw, digest).err().context("residual bind accepted")?;
    assert!(err.to_string().contains("nested action continuation"), "{err:#}");
    assert!(!raw.directory.path().join("claim.json").exists());
    Ok(())
}

#[cfg(feature = "experimental-multi-issuer")]
#[test]
#[ignore = "requires a sealed multi-issuer installation"]
fn reserved_issuers_reject_every_crossed_contract_and_packet() -> Result<()> {
    let directory = std::env::var("VRAI_B3_INSTALL")?;
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut captures = Vec::new();
    for (model, file, issuer) in [
        ("b0_safe", "tests/fixtures/b0_safe.spock", Contract::Source),
        ("mc", "../../specs/two_phase_handshake.spock", Contract::Handshake),
        ("three_rms", "../../specs/tcommit.spock", Contract::TCommit),
        ("halt", "../../../formal/experimental/deadlock/halt.spock", Contract::Deadlock),
    ] {
        let run = capture(Path::new(&directory), &root.join(file).canonicalize()?, model)?;
        assert_eq!(run.contract(), Some(issuer));
        captures.push((issuer, run));
    }
    for (issuer, run) in &captures {
        let original = run.stage()?;
        let digest = original.check(run)?;
        assert!(run.check_order(&digest)?);
        for (other, peer) in &captures {
            if issuer == other {
                continue;
            }
            assert!(original.check(peer).is_err(), "{issuer:?} packet accepted by {other:?}");
            assert!(peer.check_order(&digest).is_err(), "{other:?} accepted foreign digest");
            let mut wrong = decode(&original.bytes)?;
            wrong["contract"] = serde_json::to_value(other)?;
            let changed =
                Staged { directory: tempfile::tempdir()?, bytes: serde_json::to_vec(&wrong)? };
            fs::write(changed.directory.path().join("rust-run.json"), &changed.bytes)?;
            let err = changed.check(run).expect_err("changed contract accepted");
            assert!(err.to_string().contains("staged packet differs"), "{err:#}");
            assert_eq!(run.contract(), Some(*issuer));
            assert_eq!(original.check(run)?, digest);
            println!("rejected crossed packet, digest and contract {issuer:?} -> {other:?}");
        }
    }
    Ok(())
}
