use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::Command;

use sha2::{Digest, Sha256};
use tempfile::TempDir;
use vrai_audit::records::{Component, DeclarationRow, Level, ModuleRow, Name, Node, Payload};
use vrai_audit::stage::{Checked, Failure, Inputs, Policy, Source};
use vrai_audit::{Inventory, Root};

fn name(s: &str) -> Name {
    vec![Component::Text(s.into())]
}

fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn modules() -> Vec<ModuleRow> {
    vec![
        (name("Core"), false, vec![], vec![name("propext")]),
        (name("Cert"), true, vec![(name("Core"), false, true, false)], vec![]),
    ]
}

fn records(rows: &[ModuleRow]) -> String {
    let decl: DeclarationRow = (
        name("Cert"),
        name("sound"),
        vec![],
        false,
        vec![Node::Sort(Level::Zero)],
        Payload::Theorem,
    );
    let mut wire = String::from("4.37.0\n");
    for row in rows {
        wire.push_str(&serde_json::to_string(row).unwrap());
        wire.push('\n');
    }
    wire.push_str(&serde_json::to_string(&decl).unwrap());
    wire.push('\n');
    wire
}

struct Fixture {
    _scratch: TempDir,
    root: PathBuf,
    policy: Policy,
    pin: String,
}

impl Fixture {
    fn new() -> Self {
        let scratch = tempfile::tempdir().unwrap();
        let root = scratch.path().canonicalize().unwrap();
        let inventory = Inventory {
            version: 1,
            roots: vec![Root { module: name("Cert"), theorem: name("sound") }],
        };
        let selection = serde_json::to_vec(&inventory).unwrap();
        let base = records(&modules());
        fs::write(root.join("inventory"), &selection).unwrap();
        fs::write(root.join("baseline"), &base).unwrap();
        fs::write(root.join("records"), &base).unwrap();
        fs::write(root.join("toolchain"), b"archive").unwrap();
        fs::write(root.join("extractor"), b"extract").unwrap();
        fs::create_dir(root.join("objects")).unwrap();
        fs::write(root.join("objects/Cert.olean"), b"object").unwrap();
        let policy = Policy {
            version: 1,
            baseline: hash(base.as_bytes()),
            inventory: hash(&selection),
            toolchain: hash(b"archive"),
            extractor: hash(b"extract"),
            modules: modules(),
            sources: vec![Source { module: name("Cert"), path: "src/Cert.lean".into() }],
        };
        let mut fixture = Self { _scratch: scratch, root, policy, pin: String::new() };
        fixture.seal();
        fixture
    }

    fn seal(&mut self) {
        let bytes = serde_json::to_vec(&self.policy).unwrap();
        self.pin = hash(&bytes);
        fs::write(self.root.join("policy"), bytes).unwrap();
    }

    fn load(&self) -> Result<Checked, Failure> {
        Checked::load(Inputs {
            policy: &self.root.join("policy"),
            digest: &self.pin,
            baseline: &self.root.join("baseline"),
            inventory: &self.root.join("inventory"),
            toolchain: &self.root.join("toolchain"),
            extractor: &self.root.join("extractor"),
        })
    }

    fn command(&self) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_vrai"));
        cmd.current_dir(&self.root)
            .args(["audit", "--baseline", "baseline", "--inventory", "inventory"])
            .args(["--policy", "policy", "--policy-sha256", &self.pin])
            .args(["--toolchain", "toolchain", "--extractor", "extractor"]);
        cmd
    }

    fn cli(&self, args: &[&str], code: i32) -> serde_json::Value {
        let out = self.command().arg("--json").args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        serde_json::from_slice(&out.stdout).unwrap()
    }
}

#[test]
fn substituted_material_fails_before_parsing_and_absence_is_incomplete() {
    for key in ["policy", "baseline", "inventory", "toolchain", "extractor"] {
        let f = Fixture::new();
        let path = f.root.join(key);
        fs::write(&path, b"not json or records").unwrap();
        let report = f.cli(&["--objects", "objects"], 1);
        assert_eq!(report["reason"], format!("{key} digest mismatch"));
        fs::remove_file(path).unwrap();
        let report = f.cli(&["--objects", "objects"], 2);
        assert_eq!(report["stage"], "pins");
    }
}

#[test]
fn policy_pins_exact_imports_modules_and_declared_axioms() {
    let mut f = Fixture::new();
    f.policy.modules[1].2[0].2 = false;
    f.seal();
    assert!(matches!(f.load(), Err(Failure::Missing(_))));
    let mut f = Fixture::new();
    f.policy.modules[0].3.clear();
    f.seal();
    assert!(matches!(f.load(), Err(Failure::Missing(_))));
    let mut f = Fixture::new();
    f.policy.modules.push(modules().remove(0));
    f.seal();
    assert!(matches!(f.load(), Err(Failure::Missing(_))));
    let mut f = Fixture::new();
    f.policy.sources.push(Source { module: name("Cert"), path: "shadow/Cert.lean".into() });
    f.seal();
    assert!(matches!(f.load(), Err(Failure::Missing(_))));
}

#[test]
fn unexpected_imports_in_detached_records_reject_but_matches_cannot_pass() {
    let f = Fixture::new();
    let args = ["--objects", "objects", "--records", "records", "Cert"];
    let report = f.cli(&args, 2);
    assert_eq!(report["mode"], "objects");
    assert!(report.get("commit").is_none() && report.get("tree").is_none());
    assert_eq!(report["artifacts"][0]["sha256"], hash(b"object"));
    assert!(report["omissions"].to_string().contains("replay"));
    assert!(report["omissions"].to_string().contains("axiom check"));
    assert!(report["omissions"].to_string().contains("P1 source drift"));
    assert_eq!(report["baseline_sha256"], f.policy.baseline);
    assert_eq!(report["inventory_sha256"], f.policy.inventory);
    let mut rows = modules();
    rows[1].2.push((name("Shadow"), false, false, false));
    let path = f.root.join("records");
    fs::write(&path, records(&rows)).unwrap();
    let report = f.cli(&args, 1);
    assert_eq!(report["stage"], "comparison");
    assert_eq!(report["comparison"]["first"]["record"], "module");
    assert_eq!(report["comparison"]["first"]["name"][0], "Cert");
}

#[test]
fn invalid_targets_are_invocation_errors() {
    let f = Fixture::new();
    for targets in [vec!["Unknown"], vec!["Cert", "Cert"]] {
        let mut args = vec!["--objects", "objects"];
        args.extend(targets);
        assert_eq!(f.cli(&args, 2)["status"], "incomplete");
    }
}

#[test]
fn copies_only_expected_files_and_seals_the_disposable_directory() {
    let f = Fixture::new();
    let checked = f.load().unwrap();
    let plan = checked.inspect(&f.root.join("objects")).unwrap();
    let staged = plan.copy().unwrap();
    let root = staged.path().to_owned();
    let path = root.join("Cert.olean");
    assert!(root.metadata().unwrap().permissions().readonly());
    assert!(path.metadata().unwrap().permissions().readonly());
    fs::write(f.root.join("objects/Cert.olean"), b"later").unwrap();
    assert_eq!(fs::read(path).unwrap(), b"object");
    drop(staged);
    assert!(!root.exists());
}

#[test]
fn refuses_missing_modules_extra_files_and_toolchain_shadows() {
    let f = Fixture::new();
    let args = ["--objects", "objects"];
    let dir = f.root.join("objects");
    for extra in ["Core.olean", "Extra.olean", "Cert.olean.private", "plugin.so"] {
        let path = dir.join(extra);
        fs::write(&path, b"unused").unwrap();
        assert!(f.cli(&args, 1)["reason"].as_str().unwrap().contains("unexpected"));
        fs::remove_file(path).unwrap();
    }
    fs::remove_file(dir.join("Cert.olean")).unwrap();
    assert!(f.cli(&args, 1)["reason"].as_str().unwrap().contains("missing module"));
    fs::remove_dir(dir).unwrap();
    assert_eq!(f.cli(&args, 2)["status"], "incomplete");
}

#[test]
fn rejects_file_directory_and_hard_links() {
    let f = Fixture::new();
    let dir = f.root.join("objects");
    let object = dir.join("Cert.olean");
    let checked = f.load().unwrap();
    symlink(&dir, f.root.join("alias")).unwrap();
    assert!(matches!(checked.inspect(&f.root.join("alias")), Err(Failure::Rejected(_))));
    fs::remove_file(&object).unwrap();
    symlink(f.root.join("extractor"), &object).unwrap();
    assert!(matches!(checked.inspect(&dir), Err(Failure::Rejected(_))));
    fs::remove_file(&object).unwrap();
    fs::hard_link(f.root.join("extractor"), &object).unwrap();
    assert!(matches!(checked.inspect(&dir), Err(Failure::Rejected(_))));
}

#[test]
fn replacement_between_inspection_and_copy_fails_even_with_equal_bytes() {
    let f = Fixture::new();
    let dir = f.root.join("objects");
    let checked = f.load().unwrap();
    let plan = checked.inspect(&dir).unwrap();
    fs::write(f.root.join("new"), b"object").unwrap();
    fs::rename(f.root.join("new"), dir.join("Cert.olean")).unwrap();
    assert!(matches!(plan.copy(), Err(Failure::Rejected(reason)) if reason.contains("changed")));
}

fn git(repo: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .current_dir(repo)
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .args(["-c", "user.name=Fixture", "-c", "user.email=test@example.invalid"])
        .args(args)
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).unwrap().trim().into()
}

#[test]
fn revision_uses_original_git_blobs_without_replacements_or_worktree_objects() {
    let f = Fixture::new();
    let root = &f.root;
    git(root, &["init", "-q"]);
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("src/Cert.lean"), b"original").unwrap();
    git(root, &["add", "src", "objects"]);
    git(root, &["commit", "-qm", "original"]);
    let commit = git(root, &["rev-parse", "HEAD"]);
    let tree = git(root, &["rev-parse", "HEAD^{tree}"]);
    fs::write(root.join("src/Cert.lean"), b"replacement").unwrap();
    git(root, &["commit", "-qam", "replacement"]);
    git(root, &["replace", &commit, "HEAD"]);
    fs::write(root.join("src/Cert.lean"), b"dirty").unwrap();
    let revision = f.load().unwrap().revision(root, &commit).unwrap();
    assert_eq!(revision.tree(), tree);
    let sources = revision.sources().path();
    assert_eq!(fs::read(sources.join("Cert.lean")).unwrap(), b"original");
    assert_eq!(fs::read_dir(sources).unwrap().count(), 1);
    let report = f.cli(&["--revision", &commit], 2);
    assert_eq!(report["stage"], "build");
    assert_eq!(report["commit"], commit);
    assert_eq!(report["tree"], tree);
    assert_eq!(f.cli(&["--revision", &tree], 1)["status"], "rejected");
}

#[test]
fn mixed_modes_and_malformed_revision_are_invocation_errors() {
    let f = Fixture::new();
    let commit = "a".repeat(40);
    for args in [
        vec!["--revision", "HEAD"],
        vec!["--repository", ".", "--objects", "objects"],
        vec!["--revision", &commit, "--objects", "objects"],
        vec!["--revision", &commit, "--records", "records"],
    ] {
        assert_eq!(f.cli(&args, 2)["status"], "incomplete");
    }
}

#[test]
fn invalid_pinned_root_precedes_project_and_candidate_checks() {
    let mut f = Fixture::new();
    let root = Root { module: name("Core"), theorem: name("sound") };
    let inventory = Inventory { version: 1, roots: vec![root] };
    let bytes = serde_json::to_vec(&inventory).unwrap();
    fs::write(f.root.join("inventory"), &bytes).unwrap();
    f.policy.inventory = hash(&bytes);
    f.seal();
    fs::write(f.root.join("records"), "malformed").unwrap();
    let report = f.cli(&["--objects", "objects", "--records", "records"], 2);
    assert_eq!(report["stage"], "pins");
    assert!(report["reason"].as_str().unwrap().contains("expected baseline theorem"));

    let mut f = Fixture::new();
    f.policy.sources.clear();
    f.seal();
    let report = f.cli(&["--objects", "objects"], 2);
    assert!(report["reason"].as_str().unwrap().contains("missing project root"));
}

#[test]
fn inconsistent_pinned_axioms_precede_missing_candidate() {
    let mut f = Fixture::new();
    f.policy.modules[0].3.clear();
    f.seal();
    let report = f.cli(&["--objects", "nonexistent"], 2);
    assert_eq!(report["status"], "incomplete");
    assert_eq!(report["stage"], "pins");
    assert!(report["reason"].as_str().unwrap().contains("axiom mismatch"));
}

#[test]
fn invalid_pinned_source_paths_precede_object_checks() {
    for bad in ["src//Cert.lean", "../Cert.lean", "src\0/Cert.lean"] {
        let mut f = Fixture::new();
        f.policy.sources[0].path = bad.into();
        f.seal();
        assert_eq!(f.cli(&["--objects", "objects"], 2)["stage"], "pins");
    }
}

#[test]
fn trusted_parent_path_is_incomplete() {
    let f = Fixture::new();
    let out = Command::new(env!("CARGO_BIN_EXE_vrai"))
        .current_dir(f.root.join("objects"))
        .args(["audit", "--json", "--baseline", "../baseline", "--inventory", "../inventory"])
        .args(["--policy", "../policy", "--policy-sha256", &f.pin])
        .args(["--toolchain", "../toolchain", "--extractor", "../extractor", "--objects", "."])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["stage"], "pins");
    assert!(report["reason"].as_str().unwrap().contains("../policy"));
}

#[test]
fn missing_pins_precede_mixed_modes() {
    let out = Command::new(env!("CARGO_BIN_EXE_vrai"))
        .args(["audit", "--json", "--baseline", "B", "--inventory", "I"])
        .args(["--revision", &"a".repeat(40), "--objects", "objects"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["status"], "incomplete");
    assert!(report["reason"].as_str().unwrap().contains("--policy"));
}

#[test]
fn missing_mode_precedes_invalid_target() {
    let f = Fixture::new();
    let report = f.cli(&["Unknown"], 2);
    assert!(report["reason"].as_str().unwrap().contains("--objects"));
}

#[test]
fn trusted_links_are_setup_errors_but_candidate_links_reject() {
    for key in ["policy", "baseline", "inventory", "toolchain", "extractor", "records"] {
        let f = Fixture::new();
        let path = f.root.join(key);
        let target = f.root.join("original");
        fs::rename(&path, &target).unwrap();
        let args = ["--objects", "objects", "--records", "records"];
        let code = if key == "records" { 1 } else { 2 };
        symlink(&target, &path).unwrap();
        f.cli(&args, code);
        fs::remove_file(&path).unwrap();
        fs::hard_link(&target, &path).unwrap();
        f.cli(&args, code);
    }
}

#[test]
fn only_well_formed_substitutions_reject() {
    for bad in ["bad".into(), "A".repeat(64), "g".repeat(64), "0".repeat(65)] {
        let mut f = Fixture::new();
        f.pin = bad;
        let report = f.cli(&["--objects", "objects"], 2);
        assert!(report["policy_sha256"].is_null());
        assert!(report["reason"].as_str().unwrap().contains("invalid policy digest"));
    }
    for key in ["baseline", "inventory", "toolchain", "extractor"] {
        let mut f = Fixture::new();
        let digest = match key {
            "baseline" => &mut f.policy.baseline,
            "inventory" => &mut f.policy.inventory,
            "toolchain" => &mut f.policy.toolchain,
            _ => &mut f.policy.extractor,
        };
        *digest = "0".repeat(63);
        f.seal();
        let report = f.cli(&["--objects", "objects"], 2);
        assert_eq!(report["reason"], format!("invalid {key} digest"));
    }
}

#[test]
fn mismatched_policy_reports_expected_pin() {
    let mut f = Fixture::new();
    f.pin = "0".repeat(64);
    let report = f.cli(&["--objects", "objects"], 1);
    assert_eq!(report["policy_sha256"], f.pin);
    assert_eq!(report["reason"], "policy digest mismatch");
}

#[test]
fn report_binds_matched_records() {
    let f = Fixture::new();
    let report = f.cli(&["--objects", "objects", "--records", "records"], 2);
    assert_eq!(report["records_sha256"], f.policy.baseline);
}

#[test]
fn report_binds_different_records() {
    let f = Fixture::new();
    let mut rows = modules();
    rows[1].2.clear();
    let bytes = records(&rows);
    fs::write(f.root.join("records"), &bytes).unwrap();
    let report = f.cli(&["--objects", "objects", "--records", "records"], 1);
    assert_eq!(report["records_sha256"], hash(bytes.as_bytes()));
    assert_eq!(report["comparison"]["first"]["record"], "module");
}

#[test]
fn report_binds_malformed_records() {
    let f = Fixture::new();
    for bytes in [b"truncated".as_slice(), b"\xff"] {
        fs::write(f.root.join("records"), bytes).unwrap();
        let report = f.cli(&["--objects", "objects", "--records", "records"], 1);
        assert_eq!(report["records_sha256"], hash(bytes));
        assert!(report["comparison"].is_null());
    }
}

#[test]
fn report_names_verified_tools() {
    let f = Fixture::new();
    let args = ["--objects", "objects", "Cert"];
    let report = f.cli(&args, 2);
    assert_eq!(report["toolchain_sha256"], f.policy.toolchain);
    assert_eq!(report["extractor_sha256"], f.policy.extractor);
}

#[test]
fn report_records_requested_modules() {
    let f = Fixture::new();
    let report = f.cli(&["--objects", "objects", "Cert"], 2);
    assert_eq!(report["requested_modules"][0][0], "Cert");
}

#[test]
fn text_names_all_pins() {
    let f = Fixture::new();
    let text = f.command().args(["--objects", "objects", "Cert"]).output().unwrap();
    assert_eq!(text.status.code(), Some(2));
    let text = String::from_utf8(text.stdout).unwrap();
    let p = &f.policy;
    for pin in [&f.pin, &p.baseline, &p.inventory, &p.toolchain, &p.extractor] {
        assert!(text.contains(pin), "{text}");
    }
}

#[test]
fn module_directory_io_error_is_not_a_missing_member() {
    let mut f = Fixture::new();
    // A component too long to open must not be confused with ENOENT.
    let long = "a".repeat(4097);
    let module = vec![Component::Text(long.clone()), Component::Text("Inside".into())];
    f.policy.modules.push((module.clone(), false, vec![], vec![]));
    f.policy.sources.push(Source { module, path: Path::new(&long).join("Inside.lean") });
    let base = records(&f.policy.modules);
    fs::write(f.root.join("baseline"), &base).unwrap();
    f.policy.baseline = hash(base.as_bytes());
    f.seal();
    let checked = f.load().unwrap();
    assert!(matches!(checked.inspect(&f.root.join("objects")), Err(Failure::Missing(_))));
}

#[test]
fn repository_metadata_symlink_is_not_a_trusted_checkout() {
    let f = Fixture::new();
    git(&f.root, &["init", "-q"]);
    git(&f.root, &["commit", "--allow-empty", "-qm", "no sources"]);
    let commit = git(&f.root, &["rev-parse", "HEAD"]);
    fs::rename(f.root.join(".git"), f.root.join("other")).unwrap();
    symlink("other", f.root.join(".git")).unwrap();
    let report = f.cli(&["--revision", &commit], 2);
    assert!(report["reason"].as_str().unwrap().contains("gitfile"));
}
