use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::Command;

use records::{Component, DeclarationRow, Level, ModuleRow, Name, Node, Payload, Safety};
use sha2::{Digest, Sha256};
use stage::{Failure, Inputs, Policy, Source};
use tempfile::TempDir;
use vrai_audit::{Inventory, Root, records, stage};

#[path = "../src/release_policy.rs"]
pub mod release_policy;
use release_policy::{
    Candidate, Channel, Evidence, Prepared, Release, Route, RouteId, Support, Writer, prepare,
};

fn name(s: &str) -> Name {
    s.split('.').map(|x| Component::Text(x.into())).collect()
}
fn hash(bytes: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
fn git(repo: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .current_dir(repo)
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .args(["-c", "user.name=Fixture", "-c", "user.email=test@example.org"])
        .args(args)
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).unwrap().trim().into()
}

fn route(id: RouteId, entry: &str, roots: &[(&str, &str)]) -> Route {
    use Channel::*;
    Route {
        id,
        entry: format!("F0.V11.Compiled.{entry}"),
        roots: roots
            .iter()
            .map(|(m, t)| Root { module: name(m), theorem: name(&format!("F0.V11.Compiled.{t}")) })
            .collect(),
        writers: [Native, Constructor, Text, Json, Log, Count, Timeout, Exit]
            .into_iter()
            .map(|channel| Writer { symbol: format!("emit_{channel:?}"), channel })
            .collect(),
    }
}

fn wire(modules: &[ModuleRow], roots: &[Root], level: Level) -> String {
    let mut text = String::from("4.37.0\n");
    for m in modules {
        text += &serde_json::to_string(m).unwrap();
        text.push('\n');
    }
    let ty = || vec![Node::Sort(Level::Zero)];
    let mut decls: Vec<DeclarationRow> = roots
        .iter()
        .map(|r| (r.module.clone(), r.theorem.clone(), vec![], false, ty(), Payload::Theorem))
        .collect();
    decls[0].4 = vec![Node::Const(name("Helper"), vec![])];
    decls.push((
        name("CheckBytes"),
        name("Helper"),
        vec![],
        false,
        ty(),
        Payload::Definition(Safety::Safe, vec![Node::Sort(level)]),
    ));
    for d in decls {
        text += &serde_json::to_string(&d).unwrap();
        text.push('\n');
    }
    text
}

struct Fixture {
    _dir: TempDir,
    trusted: PathBuf,
    repo: PathBuf,
    files: PathBuf,
    release: Release,
    changed: String,
}
impl Fixture {
    fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let trusted = dir.path().canonicalize().unwrap();
        let repo = trusted.join("checkout");
        let files = trusted.join("files");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::create_dir_all(files.join("objects")).unwrap();
        let routes = vec![
            route(
                RouteId::Plain,
                "checkBytes",
                &[("CheckBytes", "checkBytes_sound"), ("Route", "Routing.route_sound")],
            ),
            route(
                RouteId::Filtered,
                "checkFilteredBytes",
                &[
                    ("CheckFilteredBytes", "checkFilteredBytes_sound"),
                    ("CheckFilteredBytes", "filteredResult_of_ok"),
                    ("CheckConstrained", "checkConstrained_sound"),
                    ("CheckConstrained", "checkConstrained_exclusive"),
                ],
            ),
        ];
        let inventory =
            Inventory { version: 1, roots: routes.iter().flat_map(|r| r.roots.clone()).collect() };
        let mut modules: Vec<ModuleRow> = vec![(name("Core"), false, vec![], vec![])];
        let mut sources = vec![];
        for m in ["CheckBytes", "Route", "CheckFilteredBytes", "CheckConstrained"] {
            modules.push((name(m), true, vec![(name("Core"), false, true, false)], vec![]));
            let path = PathBuf::from(format!("src/{m}.lean"));
            fs::write(repo.join(&path), m).unwrap();
            fs::write(files.join(format!("objects/{m}.olean")), m).unwrap();
            sources.push(Source { module: name(m), path });
        }
        let base = wire(&modules, &inventory.roots, Level::Zero);
        let changed = wire(&modules, &inventory.roots, Level::Succ(Box::new(Level::Zero)));
        let selection = serde_json::to_vec(&inventory).unwrap();
        fs::write(files.join("records"), &base).unwrap();
        fs::write(trusted.join("baseline"), &base).unwrap();
        fs::write(trusted.join("inventory"), &selection).unwrap();
        fs::write(trusted.join("toolchain"), "archive").unwrap();
        fs::write(trusted.join("extractor"), "extract").unwrap();
        let policy = Policy {
            version: 1,
            baseline: hash(base),
            inventory: hash(selection),
            toolchain: hash("archive"),
            extractor: hash("extract"),
            modules,
            sources,
        };
        let bytes = serde_json::to_vec(&policy).unwrap();
        fs::write(trusted.join("policy"), &bytes).unwrap();
        fs::write(repo.join("dispatch.c"), "dispatch").unwrap();
        git(&repo, &["init", "-q"]);
        git(&repo, &["add", "."]);
        git(&repo, &["commit", "-qm", "fixture"]);
        let release = Release {
            version: 1,
            stage_sha256: hash(bytes),
            commit: git(&repo, &["rev-parse", "HEAD"]),
            tree: git(&repo, &["rev-parse", "HEAD^{tree}"]),
            support: vec![Support {
                symbol: "dispatch".into(),
                source: "dispatch.c".into(),
                sha256: hash("dispatch"),
                may_call: routes.iter().map(|r| r.entry.clone()).collect(),
            }],
            routes,
        };
        Self { _dir: dir, trusted, repo, files, release, changed }
    }

    fn run(
        &self,
        candidate: Candidate<'_>,
        pin: Option<&str>,
        location: &Path,
    ) -> Result<Prepared, Failure> {
        let policy = location.join("release");
        let bytes = serde_json::to_vec(&self.release).unwrap();
        fs::write(&policy, &bytes).unwrap();
        self.load(candidate, &policy, pin.unwrap_or(&hash(bytes)))
    }
    fn commit(&mut self) {
        git(&self.repo, &["commit", "-qm", "fixture update"]);
        self.release.commit = git(&self.repo, &["rev-parse", "HEAD"]);
        self.release.tree = git(&self.repo, &["rev-parse", "HEAD^{tree}"]);
    }
    fn load(
        &self,
        candidate: Candidate<'_>,
        policy: &Path,
        digest: &str,
    ) -> Result<Prepared, Failure> {
        let p = |s: &str| self.trusted.join(s);
        prepare(
            candidate,
            policy,
            digest,
            Inputs {
                policy: &p("policy"),
                digest: &hash(fs::read(p("policy")).unwrap()),
                baseline: &p("baseline"),
                inventory: &p("inventory"),
                toolchain: &p("toolchain"),
                extractor: &p("extractor"),
            },
        )
    }
    fn files(&self) -> Result<Prepared, Failure> {
        self.run(Candidate::Files(&self.files), None, &self.trusted)
    }
    fn checkout(&self) -> Result<Prepared, Failure> {
        self.run(Candidate::Checkout(&self.repo), None, &self.trusted)
    }
}

fn rejected(result: Result<Prepared, Failure>, parts: &[&str]) {
    let err = result.err().expect("unexpectedly prepared");
    let Failure::Rejected(msg) = err else { panic!("{err:?}") };
    for part in parts {
        assert!(msg.contains(part), "missing {part} in {msg}");
    }
    println!("rejected {msg}");
}

#[test]
fn files_have_no_revision_and_git_replacements_cannot_change_staged_sources() {
    let f = Fixture::new();
    let files = f.files().unwrap();
    let Evidence::Files { objects, records_sha256, unreachable_changes } = files.evidence else {
        panic!()
    };
    assert!(unreachable_changes.is_empty());
    assert_eq!(objects.artifacts().len(), 4);
    assert_eq!(records_sha256, files.checked.baseline_sha256);
    let original = git(&f.repo, &["rev-parse", "HEAD:src/CheckBytes.lean"]);
    let replacement = git(&f.repo, &["rev-parse", "HEAD:src/Route.lean"]);
    git(&f.repo, &["replace", &original, &replacement]);
    assert_eq!(git(&f.repo, &["show", "HEAD:src/CheckBytes.lean"]), "Route");
    let dispatch = git(&f.repo, &["rev-parse", "HEAD:dispatch.c"]);
    git(&f.repo, &["replace", &dispatch, &replacement]);
    assert_eq!(git(&f.repo, &["show", "HEAD:dispatch.c"]), "Route");
    let rev = f.checkout().unwrap();
    assert_eq!(rev.support(Path::new("dispatch.c")), Some(b"dispatch".as_slice()));
    let Evidence::Revision(staged) = rev.evidence else { panic!() };
    assert_eq!(staged.tree(), rev.release.tree);
    assert_eq!(staged.commit(), rev.release.commit);
    assert_eq!(fs::read(staged.sources().path().join("CheckBytes.lean")).unwrap(), b"CheckBytes");
}

#[test]
fn missing_pin_differs_from_mismatch_and_candidate_pins_are_rejected() {
    let f = Fixture::new();
    let load = |pin| f.run(Candidate::Files(&f.files), Some(pin), &f.trusted);
    assert!(matches!(load(""),Err(Failure::Missing(msg)) if msg.contains("release pin")));
    rejected(load(&hash("wrong")), &["release pin mismatch"]);
    rejected(
        f.run(Candidate::Files(&f.files), None, &f.files),
        &["candidate pin", "files/release"],
    );
    rejected(
        f.run(Candidate::Checkout(&f.repo), None, &f.repo),
        &["candidate pin", "checkout/release"],
    );
}

#[test]
fn shadow_import_and_changed_definition_below_same_statement() {
    let f = Fixture::new();
    let shadow = f.files.join("objects/Core.olean");
    fs::write(&shadow, "extra").unwrap();
    rejected(f.files(), &["unexpected object", "Core.olean"]);
    fs::remove_file(shadow).unwrap();
    fs::write(f.files.join("records"), &f.changed).unwrap();
    rejected(f.files(), &["records", "checkBytes_sound", "Helper", "Definition"]);
}

#[test]
fn release_keeps_exact_root_ownership_and_writer_channels() {
    let mut f = Fixture::new();
    let (plain, filtered) = f.release.routes.split_at_mut(1);
    std::mem::swap(&mut plain[0].roots[0], &mut filtered[0].roots[0]);
    rejected(f.files(), &["Plain.roots", "exchanged", "checkFilteredBytes_sound"]);
    let mut f = Fixture::new();
    let plain = &mut f.release.routes[0];
    plain.roots.push(plain.roots[0].clone());
    rejected(f.files(), &["Plain.roots", "duplicate", "checkBytes_sound"]);
    let mut f = Fixture::new();
    f.release.routes[1].writers.retain(|w| w.channel != Channel::Timeout);
    rejected(f.files(), &["Filtered.writers", "missing Timeout"]);
}

#[test]
fn pin_support_sources_and_allow_calls_only_out_of_support() {
    let mut f = Fixture::new();
    f.release.support[0].sha256 = hash("other");
    rejected(f.checkout(), &["support.dispatch", "digest mismatch", "dispatch.c"]);
    f.release.support[0].may_call.push("unknown".into());
    rejected(f.files(), &["support.dispatch -> unknown"]);
    f.release.support[0].symbol = f.release.routes[0].entry.clone();
    rejected(f.files(), &["support.F0.V11.Compiled.checkBytes", "invalid symbol"]);
}

#[test]
fn revision_requires_both_ids_and_a_clean_tree_including_hidden_paths() {
    let mut f = Fixture::new();
    std::mem::swap(&mut f.release.tree, &mut f.release.commit);
    rejected(f.checkout(), &["HEAD differs"]);
    f.release.commit = git(&f.repo, &["rev-parse", "HEAD"]);
    rejected(f.checkout(), &["HEAD^{tree} differs"]);
    f.release.tree = git(&f.repo, &["rev-parse", "HEAD^{tree}"]);
    fs::write(f.repo.join("dispatch.c"), "edited").unwrap();
    rejected(f.checkout(), &["dirty tree", "dispatch.c"]);
    git(&f.repo, &["update-index", "--assume-unchanged", "dispatch.c"]);
    rejected(f.checkout(), &["unchecked index path", "dispatch.c"]);
}

fn missing(result: Result<Prepared, Failure>) {
    assert!(matches!(result.err(), Some(Failure::Missing(_))));
}

#[test]
fn reject_candidate_directory_links() {
    let f = Fixture::new();
    for (dir, files) in [(&f.repo, false), (&f.files, true)] {
        let alias = dir.with_extension("alias");
        symlink(dir, &alias).unwrap();
        rejected(
            f.run(
                if files { Candidate::Files(&alias) } else { Candidate::Checkout(&alias) },
                None,
                &f.trusted,
            ),
            &["candidate directory", "alias"],
        );
    }
}

#[test]
fn reject_gitfile_before_invoking_git() {
    let f = Fixture::new();
    let dir = f.repo.join(".git");
    let moved = f.trusted.join("outside");
    fs::rename(&dir, &moved).unwrap();
    let link = f.trusted.join("link");
    symlink(&moved, &link).unwrap();
    fs::write(&dir, format!("gitdir: {}\n", link.display())).unwrap();
    rejected(f.checkout(), &[".git", "directory"]);
}

#[test]
fn reject_linked_git_directory() {
    let f = Fixture::new();
    let dir = f.repo.join(".git");
    let moved = f.trusted.join("outside");
    fs::rename(&dir, &moved).unwrap();
    symlink(moved, &dir).unwrap();
    rejected(f.checkout(), &[".git", "directory"]);
}

#[test]
fn reject_linked_git_controls() {
    let f = Fixture::new();
    let config = f.repo.join(".git/config");
    let moved = f.trusted.join("outside");
    fs::rename(&config, &moved).unwrap();
    symlink(moved, &config).unwrap();
    rejected(f.checkout(), &[".git/config", "link"]);
}

macro_rules! forbidden_metadata {
    ($($name:ident:$path:literal),* $(,)?) => {$(
        #[test]
        fn $name(){
            let f=Fixture::new();
            let path=f.repo.join(".git").join($path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path,b"").unwrap();
            rejected(f.checkout(),&[".git/",$path]);
        }
    )*}
}
forbidden_metadata! {
    reject_alternates:"objects/info/alternates",
    reject_http_alternates:"objects/info/http-alternates",
    reject_grafts:"info/grafts",
    reject_shallow:"shallow",
    reject_worktree_config:"config.worktree",
    reject_attribute_overrides:"info/attributes",
    reject_hook:"hooks/post-checkout",
}

#[test]
fn reject_uninitialized_submodule() {
    let mut f = Fixture::new();
    git(
        &f.repo,
        &["update-index", "--add", "--cacheinfo", &format!("160000,{},nested", f.release.commit)],
    );
    fs::create_dir(f.repo.join("nested")).unwrap();
    f.commit();
    rejected(f.checkout(), &["160000", "nested"]);
}

#[test]
fn reject_filter_before_reading_attributed_bytes() {
    let mut f = Fixture::new();
    fs::write(f.repo.join(".gitattributes"), "dispatch.c filter=fixture\n").unwrap();
    git(&f.repo, &["add", ".gitattributes"]);
    f.commit();
    git(
        &f.repo,
        &["config", "filter.fixture.clean", "printf invoked > .git/filter-ran && printf dispatch"],
    );
    fs::write(f.repo.join("dispatch.c"), "modified bytes").unwrap();
    let checked = f.checkout();
    assert!(!f.repo.join(".git/filter-ran").exists(), "candidate filter ran during audit");
    rejected(checked, &[".git/config", "filter"]);
}

#[test]
fn reject_includes_and_hook_config() {
    for (key, value) in [
        ("include.path", "other"),
        ("includeIf.gitdir:*.path", "other"),
        ("core.hooksPath", "elsewhere"),
        ("core.fsmonitor", "false"),
    ] {
        let f = Fixture::new();
        git(&f.repo, &["config", key, value]);
        rejected(f.checkout(), &[".git/config"]);
    }
}

#[test]
fn reject_executable_drift_even_if_git_ignores_modes() {
    let f = Fixture::new();
    git(&f.repo, &["config", "core.filemode", "false"]);
    fs::set_permissions(f.repo.join("dispatch.c"), fs::Permissions::from_mode(0o755)).unwrap();
    rejected(f.checkout(), &["mode", "dispatch.c"]);
}

#[test]
fn raw_byte_and_link_identity_do_not_follow_attributes_or_symlinks() {
    let mut f = Fixture::new();
    fs::write(f.repo.join(".gitattributes"), "note text\n").unwrap();
    fs::write(f.repo.join("note"), "dispatch\n").unwrap();
    let link = f.repo.join("alias");
    symlink("dispatch.c", &link).unwrap();
    git(&f.repo, &["add", "."]);
    f.commit();
    f.checkout().unwrap();
    fs::write(f.repo.join("note"), "dispatch\r\n").unwrap();
    rejected(f.checkout(), &["dirty tree", "note"]);
    fs::write(f.repo.join("note"), "dispatch\n").unwrap();
    fs::remove_file(&link).unwrap();
    symlink("./dispatch.c", &link).unwrap();
    rejected(f.checkout(), &["dirty tree", "alias"]);
}

#[test]
fn ignored_entries_and_index_only_edits_are_dirty() {
    let f = Fixture::new();
    fs::write(f.repo.join(".git/info/exclude"), "extra\n").unwrap();
    fs::write(f.repo.join("extra"), "ignored").unwrap();
    rejected(f.checkout(), &["dirty tree", "extra"]);
    fs::remove_file(f.repo.join("extra")).unwrap();
    let file = f.repo.join("dispatch.c");
    fs::write(&file, "other").unwrap();
    git(&f.repo, &["add", "dispatch.c"]);
    fs::write(&file, "dispatch").unwrap();
    rejected(f.checkout(), &["index", "dispatch.c"]);
}

#[test]
fn missing_authenticated_fields_are_incomplete_and_mismatches_are_rejected() {
    let f = Fixture::new();
    let path = f.trusted.join("release");
    for field in ["stage_sha256", "commit", "tree", "sha256"] {
        for value in [None, Some(serde_json::Value::Null), Some("".into())] {
            let mut raw = serde_json::to_value(&f.release).unwrap();
            let target = if field == "sha256" { &mut raw["support"][0] } else { &mut raw };
            if let Some(v) = value {
                target[field] = v;
            } else {
                target.as_object_mut().unwrap().remove(field).unwrap();
            }
            let bytes = serde_json::to_vec(&raw).unwrap();
            fs::write(&path, &bytes).unwrap();
            missing(f.load(Candidate::Files(&f.files), &path, &hash(bytes)));
        }
    }
    let mut f = Fixture::new();
    f.release.stage_sha256 = hash("other");
    rejected(f.files(), &["stage pin mismatch"]);
    f.release.support[0].source = "bad\0path".into();
    f.release.stage_sha256 = hash(fs::read(f.trusted.join("policy")).unwrap());
    rejected(f.files(), &["support.dispatch", "invalid"]);
}

#[test]
fn interior_pins_are_rejected_before_resolution_and_external_links_are_setup_errors() {
    let f = Fixture::new();
    let path = f.files.join("pin");
    let load = |p: &Path| f.load(Candidate::Files(&f.files), p, &hash("pin"));
    rejected(load(&path), &["candidate pin"]);
    symlink("absent", &path).unwrap();
    rejected(load(&path), &["candidate pin"]);
    let external = f.trusted.join("external");
    fs::write(&external, "pin").unwrap();
    let link = f.trusted.join("alias");
    symlink(&external, &link).unwrap();
    missing(load(&link));
    let target = f.files.join("records");
    let inside = f.trusted.join("inside");
    symlink(&target, &inside).unwrap();
    rejected(load(&inside), &["candidate pin"]);
    let hard = f.trusted.join("hard");
    fs::hard_link(target, &hard).unwrap();
    rejected(load(&hard), &["regular file"]);
}

#[test]
fn every_stage_input_must_be_external() {
    let f = Fixture::new();
    for label in ["policy", "inventory", "baseline", "extractor", "toolchain"] {
        let outside = f.trusted.join(label);
        let inside = f.files.join(label);
        fs::rename(&outside, &inside).unwrap();
        symlink(&inside, &outside).unwrap();
        rejected(f.files(), &["candidate pin", label]);
        fs::remove_file(&outside).unwrap();
        fs::rename(inside, outside).unwrap();
    }
}
