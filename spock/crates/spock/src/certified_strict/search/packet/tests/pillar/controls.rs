//! Host-only probes. The two guards run as siblings. No verifier runs under cargo.
mod scalar;
use super::*;
use std::path::PathBuf;
use std::time::{Duration, Instant};

struct Host {
    root: PathBuf,
    next: usize,
    attempts: Vec<Issuer>,
    selectors: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Status {
    exit: i32,
    provider: Option<Issuer>,
    digest: Digest,
    budget: bool,
}

impl Host {
    fn exchange(
        &mut self,
        provider: Option<Issuer>,
        packet: &[u8],
        fault: bool,
        scalar: Option<(&Identity, scalar::Challenge)>,
    ) -> Result<(Status, Vec<u8>)> {
        let directory = self.root.join(self.next.to_string());
        self.next += 1;
        fs::create_dir(&directory)?;
        fs::write(directory.join("packet.json"), packet)?;
        let expected = scalar.map(|(identity, _)| serde_json::to_vec(identity)).transpose()?;
        if let Some(identity) = &expected {
            fs::write(directory.join("expected.json"), identity)?;
        }
        let mut job = json!({"provider": provider, "fault": fault});
        if let Some((_, challenge)) = scalar {
            job["challenge"] = serde_json::to_value(challenge)?;
        }
        let job = serde_json::to_vec(&job)?;
        fs::write(directory.join("job"), job)?;
        fs::rename(directory.join("job"), directory.join("ready"))?;
        let done = directory.join("done");
        let deadline = Instant::now() + Duration::from_secs(500);
        while !done.try_exists()? {
            ensure!(!directory.join("abort").try_exists()?, "Lean host failed");
            ensure!(Instant::now() < deadline, "guarded Lean host timeout");
            std::thread::sleep(Duration::from_millis(100));
        }
        ensure!(fs::read(directory.join("packet.json"))? == packet, "changed in transit");
        ensure!(!directory.join("claim.json").try_exists()?, "attempted issuance");
        let read = |file: &str| -> Result<Vec<u8>> {
            let path = directory.join(file);
            ensure!(path.symlink_metadata()?.is_file(), "indirect process file");
            Ok(fs::read(path)?)
        };
        let status: Status = serde_json::from_slice(&read("done")?)?;
        if let Some(identity) = expected {
            ensure!(read("expected.json")? == identity, "wrong parent identity");
            ensure!(
                read("input")? == sha256(packet).map_err(failure)?.as_str().as_bytes(),
                "input digest changed"
            );
            if status.exit == 0 {
                ensure!(read("checked.packet")? == packet, "wrong quoted bytes");
            }
        }
        ensure!(status.provider == provider, "unexpected process");
        let bytes = read("response")?;
        if scalar.is_some() && status.exit == 0 {
            ensure!(read("proposal.json")? == bytes, "proposal changed");
        }
        ensure!(sha256(&bytes).map_err(failure)? == status.digest, "host bytes differ");
        Ok((status, bytes))
    }

    fn classify(&mut self, retained: Source<'_>) -> Result<Decision> {
        self.selectors += 1;
        let (status, bytes) = self.exchange(None, &serde_json::to_vec(&retained)?, false, None)?;
        ensure!(!status.budget, "packet limit 128 > 127");
        ensure!(status.exit == 0, "preflight failed");
        decode(&bytes)?;
        if option_env!("PILLAR_B1_SEAL").is_some() {
            return scalar::decision(&bytes);
        }
        Ok(serde_json::from_slice(&bytes)?)
    }

    fn attempt(&mut self, issuer: Issuer, packet: &[u8], fault: bool) -> Result<Process> {
        self.attempts.push(issuer);
        let (status, bytes) = self.exchange(Some(issuer), packet, fault, None)?;
        Ok(Process {
            issuer: status.provider.context("missing provider")?,
            exit: status.exit,
            digest: status.digest,
            bytes,
        })
    }
}

fn crossed(issuer: Issuer) -> Issuer {
    match issuer {
        Issuer::Source => Issuer::Recording,
        Issuer::Recording | Issuer::Blocked | Issuer::Scalar => Issuer::Source,
    }
}

// Malformed byte strings and resealed reply substitutions, not provider launches.
fn reply_controls(plan: &Plan<'_>, packet: &[u8], good: &Process) -> Result<()> {
    let input = plan.check_packet(packet)?;
    plan.check_reply(&input, good)?;
    let mutate = |change: fn(&mut Reply), issuer| -> Result<()> {
        let mut reply: Reply = serde_json::from_slice(&good.bytes)?;
        change(&mut reply);
        let bytes = serde_json::to_vec(&reply)?;
        let process = Process { issuer, exit: 0, digest: sha256(&bytes).map_err(failure)?, bytes };
        ensure!(plan.check_reply(&input, &process).is_err(), "accepted crossed reply");
        Ok(())
    };
    let issuer = plan.expected;
    mutate(|r| r.schema = "vrai.rust-search-claim/1".into(), issuer)?;
    mutate(|r| r.schema = "vrai.rust-search-claim/2".into(), issuer)?;
    mutate(|r| r.run = "0".repeat(64), issuer)?;
    mutate(|r| r.input = Digest::parse(&"0".repeat(64)).unwrap(), issuer)?;
    mutate(|r| r.contract = crossed(r.contract), issuer)?;
    mutate(|r| r.contract = crossed(r.contract), crossed(issuer))?;
    mutate(
        |r| {
            r.result = match r.result {
                Answer::Closure { .. } => Answer::Deadlock { trace_states: 3 },
                _ => Answer::Closure { entries: 2 },
            }
        },
        issuer,
    )?;
    let mut bytes = good.bytes.clone();
    bytes.push(b' ');
    let changed = Process { issuer, exit: 0, digest: good.digest.clone(), bytes };
    ensure!(plan.check_reply(&input, &changed).is_err(), "accepted changed bytes");
    Ok(())
}

fn exercise(host: &mut Host, parent: &Captured, expected: Issuer, fault: bool) -> Result<()> {
    let before = host.attempts.len();
    let plan = Plan::select(parent)?;
    assert_eq!(plan.expected, expected);
    let bytes = serde_json::to_vec(&plan.shipment()?)?;
    let mut candidates = Vec::new();
    for schema in ["vrai.rust-search/1", "vrai.rust-search/2"] {
        let mut wrong = plan.shipment()?;
        wrong.body.schema = schema;
        candidates.push(serde_json::to_vec(&wrong)?);
    }
    let mut foreign = plan.shipment()?;
    foreign.contract = crossed(expected);
    candidates.push(serde_json::to_vec(&foreign)?);
    let mut nonce = serde_json::to_value(plan.shipment()?)?;
    for key in ["requested", "observed", "origin"] {
        if !nonce[key].is_null() {
            nonce[key]["run"] = json!("0".repeat(64));
        }
    }
    candidates.push(serde_json::to_vec(&nonce)?);
    let mut extra = bytes.clone();
    extra.push(b' ');
    candidates.push(extra);
    for bad in candidates {
        let trial = Plan { original: plan.original.clone(), ..plan };
        let result = trial.dispatch(&bad, |issuer, p| host.attempt(issuer, p, false));
        assert_eq!(
            result.err().context("accepted bad packet")?.to_string(),
            "packet differs from assignment"
        );
        assert_eq!(host.attempts.len(), before);
    }
    let original = plan.original.clone();
    let result = plan.dispatch(&bytes, |issuer, p| {
        let process = host.attempt(issuer, p, fault)?;
        if !fault {
            reply_controls(&Plan { parent, expected, original }, p, &process)?;
        }
        Ok(process)
    });
    assert_eq!(&host.attempts[before..], &[expected]);
    if fault {
        assert_eq!(result.err().context("accepted failed proof")?.to_string(), "provider failed");
    } else {
        match (parent.frozen.selection.model.as_str(), result?) {
            ("b0_safe" | "continuation_free", Answer::Closure { entries: 2 }) => {}
            ("b0_bad", Answer::Invariant { name, occurrence: 2, slot: 2, trace_states: 2 })
                if name == "Lamps::daylight" => {}
            ("halt", Answer::Deadlock { trace_states: 3 }) => {}
            _ => bail!("wrong diagnostic outcome"),
        }
    }
    println!(
        "{} {expected:?} proof_fault={fault} predispatch=5x0 dispatch=1",
        parent.frozen.selection.model
    );
    Ok(())
}

fn freeze(directory: &Path, source: &Path, model: &str) -> Result<Frozen> {
    let args: Vec<OsString> = vec![
        "check".into(),
        "--experimental-certified-run".into(),
        "--experimental-require-certification".into(),
        source.as_os_str().to_owned(),
        "--model".into(),
        model.into(),
    ];
    let call = Call::read(&args, &[source.to_owned()], Some(model), None)?;
    let selection = call.selection()?;
    let run = crate::certified_strict::nonce().map_err(failure)?;
    Frozen::new(directory, call, selection, run)
}

fn once(host: &mut Host, f: Frozen) -> Result<Captured> {
    let before = host.selectors;
    f.prepare(|source| host.classify(source))?;
    f.prepare(|_| panic!("selector invoked twice"))?;
    f.recheck()?;
    f.validate_binding()?;
    let parent = Captured::search(f)?;
    parent.frozen.checked_ticket()?;
    assert_eq!(host.selectors, before + 1);
    Ok(parent)
}

#[test]
fn isolated_dispatch() -> Result<()> {
    let root = PathBuf::from(std::env::var("PILLAR_SCRATCH")?);
    let install = PathBuf::from(std::env::var("VRAI_B3_INSTALL")?);
    let mut host = Host { root: root.clone(), next: 0, attempts: vec![], selectors: 0 };
    for (model, issuer) in [
        ("b0_safe", Issuer::Source),
        ("b0_bad", Issuer::Source),
        ("continuation_free", Issuer::Recording),
        ("halt", Issuer::Blocked),
    ] {
        let path = root.join("fixtures").join(format!("{model}.spock"));
        let parent = once(&mut host, freeze(&install, &path, model)?)?;
        exercise(&mut host, &parent, issuer, false)?;
        if model == "b0_safe" {
            // A failing proof gets a fresh capture, never a second attempt.
            let fault = once(&mut host, freeze(&install, &path, model)?)?;
            assert_ne!(fault.frozen.run, parent.frozen.run);
            exercise(&mut host, &fault, issuer, true)?;
        }
    }
    let handshake = root.join("fixtures/two_phase_handshake.spock");
    let enabled = once(&mut host, freeze(&install, &handshake, "mc")?)?;
    let unsupported = Plan::select(&enabled);
    assert_eq!(unsupported.err().context("accepted bind")?.to_string(), "#608");
    // cd26ecc94 b0_v1_trials.deep, at the classifier boundary only. This is
    // not a claim that the frontend lowered a 128-deep source successfully.
    let safe = freeze(&install, &root.join("fixtures/b0_safe.spock"), "b0_safe")?;
    let exhausted = safe.prepare(|mut r| {
        let graph = &mut r.graph;
        let items = graph["files"][0]["ast"]["items"].as_array_mut().unwrap();
        let methods = items.iter_mut().find(|i| i.get("Impl").is_some()).unwrap();
        let methods = methods["Impl"]["items"].as_array_mut().unwrap();
        let method = methods.iter_mut().find(|i| i["name"]["text"] == "exclusive").unwrap();
        let tail = &mut method["body"]["tail"];
        let mut field = tail["kind"]["Unary"]["operand"]["kind"]["Binary"]["lhs"].take();
        assert!(field["kind"].get("Field").is_some());
        for depth in 0..125 {
            field = json!({"kind": {"Unary": {"op": "Not", "operand": field}},
                           "span": {"lo": 1000 - depth, "hi": 1024}});
        }
        *tail = field;
        host.classify(r)
    });
    assert_eq!(exhausted.err().context("accepted budget")?.to_string(), "packet limit 128 > 127");
    assert_eq!(
        host.attempts,
        [Issuer::Source, Issuer::Source, Issuer::Source, Issuer::Recording, Issuer::Blocked]
    );
    assert!(safe.prepare(|_| panic!("retried exhausted preflight")).is_err());
    assert_eq!(host.selectors, 7);
    println!("handshake #608=0 budget=0 selectors=7 providers=5 issuance=0");
    Ok(())
}
