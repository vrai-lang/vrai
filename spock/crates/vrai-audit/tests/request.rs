use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::{MetadataExt, symlink};
use std::path::{Path, PathBuf};
use std::process::Command;

use sha2::{Digest, Sha256};
use tempfile::TempDir;
use vrai_audit::stage::Failure;
use vrai_audit::stage::request::{
    Custody, Exited, Frozen, Invocation, Limits, Manifest, Observation, RequestRecord, Sealed,
    Target, audit_exit, verify,
};

const OBJECT: &str = "objects/FairPastDecision.olean";
const SOURCE: &str = "generated/FairPastDecision.lean";
const TOOL: &str = "tools/lean";
const FILES: &[&str] = &[
    TOOL,
    SOURCE,
    OBJECT,
    "objects/FairPastCert.olean",
    "spock",
    "stdin",
    "engine.json",
    "graph.json",
    "fair.json",
    "audited.json",
];

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn rejected<T>(result: Result<T, Failure>, why: &str) {
    match result {
        Err(Failure::Rejected(message)) => {
            assert!(message.contains(why), "{message} (expected {why})")
        }
        Err(other) => panic!("wanted rejection for {why}, got {other:?}"),
        Ok(_) => panic!("accepted despite {why}"),
    }
}

fn missing(result: Result<Custody, Failure>) {
    assert_eq!(audit_exit(&result), 2);
    assert!(matches!(result, Err(Failure::Missing(_))), "{result:?}");
}

struct Run {
    _temp: TempDir,
    package: PathBuf,
    request: PathBuf,
    target: Target,
}

impl Run {
    fn start(refuted: bool) -> (Self, Frozen, Observation) {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let package = root.join("package");
        let request = root.join("external.json");
        fs::create_dir(root.join("lib")).unwrap();
        fs::write(root.join("history.spock"), b"entry bytes").unwrap();
        fs::write(root.join("lib/helper.spock"), b"import bytes").unwrap();
        let invocation = Invocation {
            revision: "a".repeat(40),
            tree: "b".repeat(40),
            root,
            entry: "history.spock".into(),
            imports: vec!["lib/helper.spock".into()],
            model: if refuted { "history_bad" } else { "history_ok" }.into(),
            flags: vec!["--experimental-fair-past".into()],
            limits: Limits { work: 2048, memory_bytes: 1 << 30, seconds: 60 },
            effective_settings: vec!["workers=1".into(), "progress=false".into()],
        };
        let frozen = Frozen::freeze(&package, invocation).unwrap();
        let target = frozen.target().clone();
        // Opaque bytes from the capture hook. No claim about their semantics.
        for name in FILES {
            let path = package.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, format!("retained {name} for {}", target.frozen_inputs.model)).unwrap();
        }
        let run = Observation {
            tools: vec![TOOL.into()],
            build_options: vec!["--locked".into()],
            generated_sources: vec![SOURCE.into()],
            confirmation_objects: vec![OBJECT.into(), "objects/FairPastCert.olean".into()],
            stdout: if refuted { b"refuted\n".to_vec() } else { b"verified-full\n".to_vec() },
            exit: u8::from(refuted),
        };
        (Self { _temp: temp, package, request, target }, frozen, run)
    }

    fn exited(refuted: bool) -> (Self, Exited) {
        let (f, frozen, run) = Self::start(refuted);
        let exited = frozen.after_exit(&f.target.frozen_inputs, run).unwrap();
        (f, exited)
    }

    fn sealed(refuted: bool) -> (Self, Sealed) {
        let (f, exited) = Self::exited(refuted);
        (f, exited.seal().unwrap())
    }

    fn whole(refuted: bool) -> Self {
        let (f, sealed) = Self::sealed(refuted);
        sealed.finalize(&f.request).unwrap();
        f.intact();
        f
    }

    fn check(&self) -> Result<Custody, Failure> {
        verify(&self.target, Some(&self.request), &self.package)
    }

    fn intact(&self) {
        let result = self.check();
        assert_eq!(audit_exit(&result), 2);
        result.unwrap();
    }

    fn rejects(&self, why: &str) {
        let result = self.check();
        assert_eq!(audit_exit(&result), 1, "{result:?}");
        rejected(result, why);
    }

    fn record(&self) -> RequestRecord {
        serde_json::from_slice(&fs::read(&self.request).unwrap()).unwrap()
    }

    fn manifest(&self) -> Manifest {
        serde_json::from_slice(&fs::read(self.package.join("manifest.json")).unwrap()).unwrap()
    }

    // Only for testing deeper checks with a fresh trusted digest.
    fn pin_bytes(&self, bytes: &[u8]) {
        let mut record = self.record();
        record.manifest_sha256 = sha(bytes);
        fs::write(self.package.join("manifest.json"), bytes).unwrap();
        fs::write(&self.request, serde_json::to_vec(&record).unwrap()).unwrap();
    }

    fn change(&self, name: &str) {
        let contents = match name {
            "exit" if self.target.frozen_inputs.model == "history_ok" => b"1".as_slice(),
            "exit" => b"0",
            _ => b"changed",
        };
        fs::write(self.package.join(name), contents).unwrap();
    }

    fn rehash(&self, name: &str) -> RequestRecord {
        let mut manifest = self.manifest();
        let member = match name {
            OBJECT => &mut manifest.confirmation_objects[0],
            "stdout" => &mut manifest.stdout,
            "exit" => &mut manifest.exit,
            _ => panic!("unexpected edit"),
        };
        assert_eq!(member.path, Path::new(name));
        member.sha256 = sha(&fs::read(self.package.join(name)).unwrap());
        let bytes = serde_json::to_vec(&manifest).unwrap();
        fs::write(self.package.join("manifest.json"), &bytes).unwrap();
        RequestRecord { target: self.target.clone(), manifest_sha256: sha(&bytes) }
    }
}

#[test]
fn changed_entry_or_import_cannot_be_sealed() {
    for name in ["history.spock", "lib/helper.spock"] {
        let (f, frozen, run) = Run::start(false);
        let path = f.target.frozen_inputs.root.join(name);
        fs::write(path, "changed").unwrap();
        rejected(frozen.after_exit(&f.target.frozen_inputs, run), "source changed");
        assert!(!f.package.join("manifest.json").exists());
    }
    let (f, frozen, run) = Run::start(false);
    let root = &f.target.frozen_inputs.root;
    fs::write(root.join("copy"), "entry bytes").unwrap();
    fs::rename(root.join("copy"), root.join("history.spock")).unwrap();
    rejected(frozen.after_exit(&f.target.frozen_inputs, run), "source changed");
}

#[test]
fn executed_selection_must_match_before_sealing() {
    let edits: &[fn(&mut Invocation)] = &[
        |i| i.model.push('x'),
        |i| i.flags.push("--extra".into()),
        |i| i.limits.work += 1,
        |i| i.limits.seconds += 1,
        |i| i.limits.memory_bytes += 1,
        |i| i.effective_settings[0] = "workers=2".into(),
        |i| i.entry = "elsewhere".into(),
        |i| i.root.push("elsewhere"),
        |i| i.imports.clear(),
        |i| i.revision = "c".repeat(40),
        |i| i.tree = "d".repeat(40),
    ];
    for edit in edits {
        let (f, frozen, run) = Run::start(false);
        let mut observed = f.target.frozen_inputs.clone();
        edit(&mut observed);
        rejected(frozen.after_exit(&observed, run), "executed invocation");
    }
}

#[test]
fn cannot_reseal_a_changed_snapshot_between_exit_and_seal() {
    for name in [OBJECT, "inputs/history.spock", "inputs/lib/helper.spock", "stdout", "exit"] {
        let (f, exited) = Run::exited(false);
        f.change(name);
        rejected(exited.seal(), &format!("artifact digest mismatch: {name}"));
        assert!(!f.package.join("manifest.json").exists());
    }
}

#[test]
fn intact_is_incomplete_for_both_command_exits() {
    for refuted in [false, true] {
        let f = Run::whole(refuted);
        let stdout = if refuted { "refuted\n" } else { "verified-full\n" };
        assert_eq!(fs::read(f.package.join("stdout")).unwrap(), stdout.as_bytes());
        assert_eq!(
            fs::read(f.package.join("exit")).unwrap(),
            u8::from(refuted).to_string().as_bytes()
        );
        assert_eq!(fs::read(f.package.join("inputs/history.spock")).unwrap(), b"entry bytes");
        assert_eq!(fs::read(f.package.join("inputs/lib/helper.spock")).unwrap(), b"import bytes");
        assert_eq!(
            f.record().manifest_sha256,
            sha(&fs::read(f.package.join("manifest.json")).unwrap())
        );
    }
}

#[test]
fn swapped_runs_fail_before_decoding_and_verification_is_stateless() {
    fn snapshot(root: &Path) -> BTreeMap<PathBuf, (u64, i64, i64)> {
        let mut result = BTreeMap::new();
        for entry in fs::read_dir(root).unwrap() {
            let path = entry.unwrap().path();
            let meta = fs::metadata(&path).unwrap();
            result.insert(path.clone(), (meta.ino(), meta.ctime(), meta.ctime_nsec()));
            if meta.is_dir() {
                result.extend(snapshot(&path));
            }
        }
        result
    }
    let a = Run::whole(false);
    let b = Run::whole(true);
    for (this, other) in [(&a, &b), (&b, &a)] {
        let before = snapshot(&this.target.frozen_inputs.root);
        this.intact();
        rejected(
            verify(&other.target, Some(&other.request), &this.package),
            "manifest digest mismatch",
        );
        rejected(
            verify(&other.target, Some(&this.request), &this.package),
            "request target mismatch",
        );
        this.intact();
        this.intact();
        assert_eq!(before, snapshot(&this.target.frozen_inputs.root));
    }
    a.change(OBJECT);
    rejected(verify(&b.target, Some(&b.request), &a.package), "manifest digest mismatch");
}

#[test]
fn matching_pin_is_insufficient_when_target_differs() {
    let f = Run::whole(false);
    let edits: &[fn(&mut Target)] = &[
        |t| t.frozen_inputs.revision = "f".repeat(40),
        |t| t.frozen_inputs.tree = "e".repeat(40),
        |t| t.frozen_inputs.model.push('x'),
        |t| t.frozen_inputs.effective_settings.push("changed".into()),
        |t| t.sources[1].sha256 = sha(b"new import"),
    ];
    let original = f.record();
    for edit in edits {
        let mut target = original.target.clone();
        edit(&mut target);
        let request = RequestRecord {
            target: target.clone(),
            manifest_sha256: original.manifest_sha256.clone(),
        };
        fs::write(&f.request, serde_json::to_vec(&request).unwrap()).unwrap();
        rejected(verify(&target, Some(&f.request), &f.package), "request target mismatch");
    }
}

#[test]
fn changed_member_then_rehashed_manifest_fail_at_distinct_checks() {
    for refuted in [false, true] {
        for name in [OBJECT, "stdout", "exit"] {
            let f = Run::whole(refuted);
            f.change(name);
            f.rejects(&format!("artifact digest mismatch: {name}"));
            let candidate = f.rehash(name);
            f.rejects("manifest digest mismatch");
            fs::write(f.package.join("request.json"), serde_json::to_vec(&candidate).unwrap())
                .unwrap();
            f.rejects("manifest digest mismatch");

            // A fresh trusted pin would match. This isolates rejection at
            // the original pin from any accidental internal inconsistency.
            fs::remove_file(f.package.join("request.json")).unwrap();
            f.pin_bytes(&fs::read(f.package.join("manifest.json")).unwrap());
            f.intact();
        }
    }
}

#[test]
fn every_retained_byte_is_bound_even_for_multiple_changes() {
    let f = Run::whole(false);
    for name in FILES.iter().copied().chain(["inputs/history.spock", "inputs/lib/helper.spock"]) {
        let path = f.package.join(name);
        let original = fs::read(&path).unwrap();
        f.change(name);
        f.rejects(&format!("artifact digest mismatch: {name}"));
        fs::write(path, original).unwrap();
    }
    for (a, b) in [(OBJECT, "stdout"), ("stdout", "exit")] {
        let run = Run::whole(true);
        run.change(a);
        run.change(b);
        run.rejects("artifact digest mismatch");
    }
}

#[test]
fn manifest_pin_precedes_even_invalid_json() {
    let f = Run::whole(false);
    fs::write(f.package.join("manifest.json"), b"{").unwrap();
    f.rejects("manifest digest mismatch");
    f.pin_bytes(b"{");
    f.rejects("invalid manifest");
}

#[test]
fn no_external_authority_means_incomplete_before_candidate_read() {
    let f = Run::whole(false);
    fs::copy(&f.request, f.package.join("request.json")).unwrap();
    fs::remove_file(&f.request).unwrap();
    missing(verify(&f.target, None, &f.package));
    missing(f.check());
    f.change(OBJECT);
    missing(f.check());
    f.rehash(OBJECT);
    missing(f.check());
    fs::write(f.package.join("manifest.json"), b"{").unwrap();
    missing(f.check());
    missing(verify(&f.target, None, &f.package));
}

#[test]
fn crash_and_non_overwriting_publication() {
    let (f, sealed) = Run::sealed(false);
    missing(f.check());
    fs::write(&f.request, b"existing").unwrap();
    assert!(matches!(sealed.finalize(&f.request), Err(Failure::Missing(_))));
    assert_eq!(fs::read(&f.request).unwrap(), b"existing");
    let (other, sealed) = Run::sealed(true);
    rejected(sealed.finalize(&other.package.join("request.json")), "candidate-supplied");
}

#[test]
fn local_pin_is_never_external_even_via_an_alias() {
    let f = Run::whole(true);
    let local = f.package.join("request.json");
    fs::copy(&f.request, &local).unwrap();
    f.rejects("unexpected object");
    rejected(verify(&f.target, Some(&local), &f.package), "candidate-supplied");
    let alias = f.target.frozen_inputs.root.join("alias");
    symlink(&local, &alias).unwrap();
    rejected(verify(&f.target, Some(&alias), &f.package), "alias");
    fs::remove_file(&alias).unwrap();
    symlink(&f.package, &alias).unwrap();
    rejected(verify(&f.target, Some(&alias.join("request.json")), &f.package), "alias");
}

#[test]
fn missing_package_is_incomplete_but_missing_members_are_rejected() {
    let f = Run::whole(false);
    missing(verify(&f.target, Some(&f.request), &f.package.with_file_name("absent")));
    for name in [OBJECT, "audited.json", "stdout", "exit", "manifest.json"] {
        let path = f.package.join(name);
        let original = fs::read(&path).unwrap();
        fs::remove_file(&path).unwrap();
        f.rejects(name);
        fs::write(path, original).unwrap();
    }
}

#[test]
fn strict_inventory_excludes_extras_links_and_fifos() {
    for name in ["extra", "objects/extra.olean", "objects/empty"] {
        let f = Run::whole(false);
        let path = f.package.join(name);
        if name.ends_with("empty") {
            fs::create_dir(path).unwrap();
        } else {
            fs::write(path, "extra").unwrap();
        }
        f.rejects("unexpected object");
    }
    let f = Run::whole(false);
    let member = f.package.join(OBJECT);
    let outside = f.target.frozen_inputs.root.join("outside");
    fs::rename(&member, &outside).unwrap();
    symlink(&outside, &member).unwrap();
    f.rejects("unexpected object");
    fs::remove_file(&member).unwrap();
    fs::hard_link(&outside, &member).unwrap();
    f.rejects("one link");
    fs::remove_file(&member).unwrap();
    assert!(Command::new("mkfifo").arg(&member).status().unwrap().success());
    f.rejects("unexpected object");
    let manifest = f.package.join("manifest.json");
    fs::remove_file(&manifest).unwrap();
    assert!(Command::new("mkfifo").arg(&manifest).status().unwrap().success());
    f.rejects("regular file");
}

#[test]
fn unsafe_or_duplicate_artifact_paths_are_rejected_even_when_pinned() {
    let f = Run::whole(true);
    let mut m = f.manifest();
    for path in [
        "../escape",
        "/abs",
        "objects/../escape",
        "objects/a\0b",
        "objects//dup",
        "objects/./a",
        "objects/a/",
        OBJECT,
    ] {
        m.confirmation_objects[1].path = path.into();
        f.pin_bytes(&serde_json::to_vec(&m).unwrap());
        f.rejects("invalid or duplicate artifact");
    }
}

#[test]
fn all_manifest_fields_are_mandatory_and_lists_cannot_be_vacuous() {
    let f = Run::whole(false);
    // Remove fields only at the malformed wire boundary.
    let original = serde_json::to_value(f.manifest()).unwrap();
    for pointer in
        ["", "/target", "/target/frozen_inputs", "/target/frozen_inputs/limits", "/stdout"]
    {
        for key in original.pointer(pointer).unwrap().as_object().unwrap().keys() {
            let mut bad = original.clone();
            bad.pointer_mut(pointer).unwrap().as_object_mut().unwrap().remove(key).unwrap();
            f.pin_bytes(&serde_json::to_vec(&bad).unwrap());
            f.rejects("invalid manifest");
        }
    }
    for key in ["tools", "build_options", "generated_sources", "confirmation_objects"] {
        let mut bad = original.clone();
        bad[key].as_array_mut().unwrap().clear();
        f.pin_bytes(&serde_json::to_vec(&bad).unwrap());
        f.rejects("incomplete manifest");
    }
}

fn corrupt(bytes: Vec<u8>) -> Vec<Vec<u8>> {
    let original = String::from_utf8(bytes).unwrap();
    let first = original.strip_prefix('{').unwrap();
    let value: serde_json::Value = serde_json::from_str(&original).unwrap();
    let target = &value["target"];
    vec![
        vec![],
        original.as_bytes()[..original.len() / 2].to_vec(),
        b"not json".to_vec(),
        format!("{{\"unknown\":0,{first}").into_bytes(),
        format!("{{\"target\":{target},{first}").into_bytes(),
        format!("{original}x").into_bytes(),
        format!("{original} ").into_bytes(),
    ]
}

#[test]
fn strict_decoding_distinguishes_bad_external_from_bad_candidate() {
    let f = Run::whole(true);
    let request = f.record();
    let mut malformed = corrupt(serde_json::to_vec(&request).unwrap());
    let mut bad = f.record();
    bad.manifest_sha256 = "Z".repeat(64);
    malformed.push(serde_json::to_vec(&bad).unwrap());
    for bytes in malformed {
        fs::write(&f.request, bytes).unwrap();
        missing(f.check());
    }
    fs::write(&f.request, serde_json::to_vec(&request).unwrap()).unwrap();
    f.intact();
    for bytes in corrupt(serde_json::to_vec(&f.manifest()).unwrap()) {
        f.pin_bytes(&bytes);
        f.rejects("invalid manifest");
    }
}

#[test]
fn bounded_metadata_and_streamed_large_members() {
    let f = Run::whole(false);
    let oversized = vec![b' '; (1 << 20) + 1];
    let original = fs::read(&f.request).unwrap();
    fs::write(&f.request, &oversized).unwrap();
    let result = f.check();
    assert!(matches!(&result, Err(Failure::Missing(reason)) if reason.contains("too large")));
    missing(result);
    fs::write(&f.request, original).unwrap();
    f.pin_bytes(&oversized);
    f.rejects("manifest too large");

    let (f, frozen, run) = Run::start(false);
    fs::write(f.package.join(OBJECT), &oversized).unwrap();
    frozen
        .after_exit(&f.target.frozen_inputs, run)
        .unwrap()
        .seal()
        .unwrap()
        .finalize(&f.request)
        .unwrap();
    f.intact();
    let path = f.package.join(OBJECT);
    fs::write(path, &oversized[..1 << 20]).unwrap();
    f.rejects("artifact digest mismatch");
}

#[test]
fn malformed_expected_is_setup_even_with_a_bad_package_path() {
    let f = Run::whole(false);
    let alias = f.package.with_file_name("alias");
    symlink(&f.package, &alias).unwrap();
    for path in [&f.package, &alias] {
        let mut bad = f.target.clone();
        bad.frozen_inputs.revision = "HEAD".into();
        missing(verify(&bad, Some(&f.request), path));
        let mut incomplete = f.target.clone();
        incomplete.sources.clear();
        missing(verify(&incomplete, Some(&f.request), path));
    }
}

#[test]
fn wrong_expected_precedes_manifest_authentication() {
    let f = Run::whole(false);
    let mut wrong = f.target.clone();
    wrong.frozen_inputs.model = "history_bad".into();
    fs::write(f.package.join("manifest.json"), b"{").unwrap();
    rejected(verify(&wrong, Some(&f.request), &f.package), "request target mismatch");
    f.rejects("manifest digest mismatch");
}

#[test]
fn reviewer_links_are_setup_errors() {
    let f = Run::whole(false);
    let alias = f.request.with_file_name("alias");
    symlink(&f.request, &alias).unwrap();
    missing(verify(&f.target, Some(&alias), &f.package));
    let root = &f.target.frozen_inputs.root;
    let dir = root.join("reviewer");
    symlink(root, &dir).unwrap();
    for path in [dir.join("external.json"), root.join("lib/../external.json")] {
        missing(verify(&f.target, Some(&path), &f.package));
    }
    f.intact();
}

#[test]
fn reviewer_link_cannot_publish() {
    let (f, sealed) = Run::sealed(false);
    let root = &f.target.frozen_inputs.root;
    let alias = root.join("reviewer");
    symlink(root, &alias).unwrap();
    assert!(matches!(sealed.finalize(&alias.join("external.json")), Err(Failure::Missing(_))));
    assert!(!f.request.exists());
}

#[test]
fn rehashed_local_pin_is_refused_before_manifest_decode() {
    let f = Run::whole(true);
    let local = f.package.join("request.json");
    f.change(OBJECT);
    let mut forged = f.rehash(OBJECT);
    fs::write(&local, serde_json::to_vec(&forged).unwrap()).unwrap();
    rejected(verify(&f.target, Some(&local), &f.package), "candidate-supplied");
    f.rejects("manifest digest mismatch");

    fs::write(f.package.join("manifest.json"), b"{").unwrap();
    forged.manifest_sha256 = sha(b"{");
    fs::write(&local, serde_json::to_vec(&forged).unwrap()).unwrap();
    rejected(verify(&f.target, Some(&local), &f.package), "candidate-supplied");
}
