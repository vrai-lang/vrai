//! Exercised by experimental-rust-evidence-accept. No packet injection in the CLI.
mod substitutions;
use super::*;
use crate::certified_strict::search::{collect, input::Call, observe, report};
use std::{ffi::OsString, path::Path};

fn capture(directory: &Path, source: &Path, model: &str) -> Result<Captured> {
    let args: Vec<OsString> = vec![
        "check".into(),
        "--experimental-certified-run".into(),
        "--experimental-require-certification".into(),
        source.as_os_str().to_owned(),
        "--model".into(),
        model.into(),
    ];
    let call = Call::read(&args, &[source.to_owned()], Some(model), None)?;
    let capture = collect(directory, call)?;
    let staged = capture.stage()?;
    let digest = staged.check(&capture)?;
    capture.frozen.recheck()?;
    assert_eq!(staged.check(&capture)?, digest);
    assert!(!staged.directory.path().join("claim.json").exists());
    Ok(capture)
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
#[ignore = "experimental read-back preflight requires an installed B3"]
fn capture_read_back() -> Result<()> {
    let directory = std::env::var("VRAI_B3_INSTALL")?;
    let scratch = std::env::var("VRAI_B3_SCRATCH")?;
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../formal/experimental/semantics/fixtures/write_read.spock")
        .canonicalize()?;
    let tail = capture(Path::new(&directory), &source, "tail")?;
    let zero = capture(Path::new(&directory), &source, "zero")?;
    assert_ne!(tail.frozen.run, zero.frozen.run);
    let success = tail.packet()?;
    let failure = zero.packet()?;
    assert_eq!(success.graph, failure.graph);
    assert_eq!(success.exit, 0);
    assert!(matches!(success.kind, Kind::Ok));
    assert_eq!((success.distinct, success.cover.len()), (13, 13));
    assert!(success.rows.is_empty());
    assert_eq!(failure.exit, 12);
    assert!(matches!(failure.kind, Kind::Invariant));
    assert_eq!(failure.name, "State::read_back");
    assert_eq!(failure.rows.len(), 2);
    assert!(failure.cover.is_empty());
    for c in [&tail, &zero] {
        let packet = c.packet()?;
        assert_eq!(packet.requests.len(), 1);
        assert_eq!(packet.requests[0].key.name.as_str(), "State::read_back");
        let folder = Path::new(&scratch).join(&c.frozen.selection.model);
        fs::create_dir(&folder)?;
        let stage = c.stage()?;
        let digest = stage.check(c)?;
        fs::write(folder.join("stdout"), &c.output.stdout)?;
        fs::write(folder.join("stderr"), &c.output.stderr)?;
        fs::write(folder.join("rust-run.json"), &stage.bytes)?;
        println!(
            "{} capture only: cover {}, trace {}, sha256 {}",
            c.frozen.selection.model,
            packet.cover.len(),
            packet.rows.len(),
            digest.as_str()
        );
    }
    Ok(())
}
