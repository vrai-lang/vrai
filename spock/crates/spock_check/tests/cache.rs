//! The cache answers a run only with the report of the same build on the same program and
//! options (RFD0002): every edit that can change the answer misses, and nothing else does.

use spock_cache::{BuildId, Digest};
use spock_check::{Cache, Checked, Source, check, check_in};
use spock_engine::{ErrorKind, Options, Outcome, Report};
use spock_ir::Program;

/// A counter with two models: `a` violates `small` after 4 states, `b` stops at 2.
const SPEC: &str = "const N: Int;
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        require self.x < N;
        Self { ..self, x: self.x + 1 }
    }
    fn small(self) -> Bool { self.x < 3 }
}
model a { const N = 5; init = State::init; next = State::next; invariants = [State::small]; }
model b { const N = 2; init = State::init; next = State::next; deadlock = false; }
";

fn load(source: &str, model: &str) -> Program {
    spock_types::load("test.spock", source, Some(model))
        .unwrap_or_else(|d| panic!("{}", d.render("test.spock", source)))
}

#[test]
fn no_history_goals_preserves_program_cache_digest() {
    // Program component of the cache key at c96e9ae6, before Model::covers.
    let p = load(SPEC, "a");
    assert!(p.model.covers.is_empty());
    assert_eq!(
        spock_cache::Digest::of(&p).to_string(),
        "d8d856af4899ca958dc2481e0647b06bb602cbfdb78deedde1d23da9f4d056e4"
    );
}

fn options(workers: usize) -> Options {
    Options { workers, progress: false, max_distinct: None, ..Options::default() }
}

/// What a report says, without how long the run took.
fn answer(report: &Report) -> (u64, u64, u32, Outcome, Vec<String>) {
    let r = report;
    (r.distinct, r.generated, r.depth, r.outcome.clone(), r.unchecked.clone())
}

fn cached(checked: &Checked) -> bool {
    matches!(checked.source, Source::Cache { .. })
}

struct Fixture {
    _dir: tempfile::TempDir,
    cache: Cache,
}

fn cache() -> Fixture {
    let dir = tempfile::tempdir().unwrap();
    let cache = Cache::open(dir.path()).expect("a cache in a fresh directory");
    Fixture { _dir: dir, cache }
}

#[test]
fn a_second_run_is_answered_with_the_first_runs_report() {
    let f = cache();
    let program = load(SPEC, "a");
    let first = check(&program, &options(1), Some(&f.cache));
    assert!(!cached(&first));
    assert!(matches!(first.report.outcome, Outcome::InvariantViolated { .. }));
    let second = check(&program, &options(1), Some(&f.cache));
    assert!(cached(&second));
    assert_eq!(answer(&second.report), answer(&first.report));
    assert_eq!(second.report.elapsed, first.report.elapsed, "the time is the first run's");
    let fresh = check(&program, &options(1), None);
    assert!(!cached(&fresh));
    assert_eq!(answer(&fresh.report), answer(&first.report));
    let suite = check_in(&program, &options(1), None);
    assert!(!cached(&suite));
    assert_eq!(answer(&suite.report), answer(&first.report));
}

#[test]
fn the_worker_count_isnt_in_the_key() {
    let f = cache();
    let program = load(SPEC, "a");
    check(&program, &options(1), Some(&f.cache));
    let four = check(&program, &options(4), Some(&f.cache));
    assert!(cached(&four));
    let hinted = Options { progress: true, expected_distinct: Some(20), ..options(1) };
    assert!(cached(&check(&program, &hinted, Some(&f.cache))));
}

#[test]
fn every_edit_that_can_change_the_answer_misses() {
    let edits = [
        ("a constant", "model a { const N = 5;", "model a { const N = 6;"),
        ("an invariant", "self.x < 3 }", "self.x < 4 }"),
        ("next", "x: self.x + 1", "x: self.x + 2"),
        ("a span", "struct State", "\nstruct State"),
    ];
    for (what, old, new) in edits {
        let f = cache();
        check(&load(SPEC, "a"), &options(1), Some(&f.cache));
        assert_eq!(SPEC.matches(old).count(), 1, "{what}");
        let edited = check(&load(&SPEC.replace(old, new), "a"), &options(1), Some(&f.cache));
        assert!(!cached(&edited), "editing {what} misses");
    }
}

#[test]
fn a_budget_stop_is_never_reused_or_recorded_as_the_model_size() {
    let f = cache();
    let program = load(SPEC, "b");
    let capped = Options { max_distinct: Some(1), ..options(1) };
    let first = check(&program, &capped, Some(&f.cache));
    let retry = check_in(&program, &capped, Some(&f.cache.session()));
    for stopped in [first, retry] {
        assert_eq!(stopped.source, Source::Checked);
        assert!(matches!(stopped.report.outcome, Outcome::Error { kind: ErrorKind::Budget, .. }));
        assert_eq!(stopped.report.outcome.exit_code(), 20);
    }
    assert_eq!(f.cache.expected_distinct(&program), None);
    assert!(!cached(&check(&program, &capped, Some(&f.cache))));
    assert_eq!(check(&program, &options(1), Some(&f.cache)).report.outcome, Outcome::Ok);
    assert!(!cached(&check_in(&program, &capped, Some(&f.cache.session()))));
    assert_eq!(f.cache.expected_distinct(&program), Some(3));
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn a_warm_success_cannot_hide_a_memory_stop() {
    let f = cache();
    let program = load(SPEC, "b");
    let limited = Options { max_memory_bytes: Some(1), ..options(1) };
    assert_eq!(check(&program, &options(1), Some(&f.cache)).report.outcome, Outcome::Ok);
    for stopped in [
        check_in(&program, &limited, Some(&f.cache.session())),
        check(&program, &limited, Some(&f.cache)),
    ] {
        assert!(stopped.report.outcome.is_out_of_memory(), "{:?}", stopped.report);
        assert_eq!(stopped.source, Source::Checked);
        assert_eq!(stopped.report.outcome.exit_code(), 150);
    }
    assert_eq!(f.cache.expected_distinct(&program), Some(3));
    assert!(cached(&check(&program, &options(1), Some(&f.cache))));
}

#[test]
fn limits_and_reductions_separate_single_and_suite_reports() {
    let f = cache();
    let program = load(SPEC, "b");
    let full = options(1);
    for opts in [
        full,
        Options { max_distinct: Some(10), ..full },
        Options { max_memory_bytes: Some(u64::MAX), ..full },
        Options { coi: true, ..full },
        Options { por: true, ..full },
        Options { coi: true, por: true, ..full },
    ] {
        let first = check_in(&program, &opts, Some(&f.cache.session()));
        assert!(!cached(&first), "{opts:?}");
        assert_eq!(first.report.outcome, Outcome::Ok);
        let hit = check(&program, &opts, Some(&f.cache));
        assert!(cached(&hit), "{opts:?}");
        assert_eq!(answer(&hit.report), answer(&check_in(&program, &opts, None).report));
    }
}

#[test]
fn the_build_and_the_resolved_import_are_both_part_of_the_key() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.spock");
    let source = SPEC
        .replace("const N: Int;", "use bounds;\nconst N: Int;")
        .replace("self.x < N", "self.x < bounds::LIMIT");
    let program = |limit| {
        std::fs::write(dir.path().join("bounds.spock"), format!("const LIMIT: Int = {limit};"))
            .unwrap();
        spock_types::load(path.to_str().unwrap(), &source, Some("b")).unwrap()
    };
    let build =
        |id| Cache::open_with_build(dir.path(), BuildId::from_digest(Digest::of(&id))).unwrap();
    let a = build(1);
    let b = build(2);
    let original = program(2);
    assert_eq!(check(&original, &options(1), Some(&a)).report.distinct, 3);
    assert!(!cached(&check_in(&original, &options(1), Some(&b.session()))));
    let edited = program(4);
    let fresh = check_in(&edited, &options(1), Some(&a.session()));
    assert!(!cached(&fresh));
    assert_eq!(fresh.report.distinct, 5);
    assert!(cached(&check(&edited, &options(1), Some(&a))));
}

#[test]
fn the_execution_graph_includes_totality_information_skipped_by_ir_json() {
    let f = cache();
    let mut program = load(SPEC, "b");
    assert!(!program.total_actions.is_empty());
    let original = check(&program, &options(1), Some(&f.cache));
    program.total_actions.clear();
    let fresh = check_in(&program, &options(1), Some(&f.cache.session()));
    assert!(!cached(&fresh));
    assert_eq!(answer(&original.report), answer(&fresh.report));
}

// Isolate process-wide switches from other tests and share only the on-disk cache.
#[test]
fn effective_environment_separates_reports() {
    const DIR: &str = "SPOCK_TEST_CACHE_PATH";
    if let Some(path) = std::env::var_os(DIR) {
        let cache =
            Cache::open_with_build(path.as_ref(), BuildId::from_digest(Digest::of(&1))).unwrap();
        let program = load(SPEC, "b");
        let opts = options(1);
        let first = check_in(&program, &opts, Some(&cache.session()));
        let expected = std::env::var("SPOCK_TEST_RESULT").unwrap();
        assert_eq!(cached(&first), expected == "hit");
        assert_eq!(first.report.outcome, Outcome::Ok);
        if std::env::var_os("VRAI_CAPTURE").is_some() {
            // The stale-cache control observes a real miss then hit under capture.
            assert!(cached(&check_in(&program, &opts, Some(&cache.session()))));
            assert!(!cached(&check_in(&program, &opts, None)));
        }
        assert_eq!(cached(&check(&program, &opts, Some(&cache))), expected != "bypass");
        if std::env::var_os("SPOCK_MAX_MEMORY").is_some() {
            let explicit = Options { max_memory_bytes: Some(16 << 30), ..opts };
            assert!(cached(&check(&program, &explicit, Some(&cache))));
        }
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let cases = [
        ("VRAI_CAPTURE", "test", "miss"),
        ("SPOCK_VM", "0", "hit"),
        ("SPOCK_VM", "1", "miss"),
        ("SPOCK_VM", "yes", "hit"),
        ("SPOCK_PACK", "0", "miss"),
        ("SPOCK_SROA", "0", "miss"),
        ("SPOCK_SROA", "handlers", "miss"),
        ("SPOCK_FLAT", "0", "miss"),
        ("SPOCK_LIVE_KEPT_EDGES", "0", "miss"),
        ("SPOCK_MAX_MEMORY", "16GiB", "miss"),
        ("SPOCK_MAX_MEMORY", "16384MiB", "hit"),
        ("SPOCK_PERF_MAP", "1", "bypass"),
    ];
    let mut failures = Vec::new();
    for (name, value, expected) in cases {
        let mut cmd = std::process::Command::new(std::env::current_exe().unwrap());
        cmd.args(["--exact", "effective_environment_separates_reports"])
            .env(DIR, dir.path())
            .env("SPOCK_TEST_RESULT", expected);
        for (key, ..) in cases {
            cmd.env_remove(key);
        }
        let output = cmd.env(name, value).output().unwrap();
        if !output.status.success() {
            failures.push(format!("{name}={value} expected {expected}: {output:?}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn an_edit_to_another_model_keeps_the_key() {
    let f = cache();
    check(&load(SPEC, "a"), &options(1), Some(&f.cache));
    let edited = SPEC.replace("model b { const N = 2;", "model b { const N = 3;");
    assert!(cached(&check(&load(&edited, "a"), &options(1), Some(&f.cache))));
    assert!(!cached(&check(&load(&edited, "b"), &options(1), Some(&f.cache))));
}

#[test]
fn a_corrupt_store_is_a_miss_and_is_written_again() {
    let dir = tempfile::tempdir().unwrap();
    let cache = Cache::open(dir.path()).unwrap();
    let program = load(SPEC, "b");
    let first = check(&program, &options(1), Some(&cache));
    let store = dir.path().join("v1/store");
    let bytes = std::fs::read(&store).expect("a run writes the store");
    std::fs::write(&store, &bytes[..bytes.len() / 2]).unwrap();
    let again = check(&program, &options(1), Some(&cache));
    assert!(!cached(&again), "a truncated store is a miss");
    assert_eq!(answer(&again.report), answer(&first.report));
    assert!(cached(&check(&program, &options(1), Some(&cache))));
}

#[test]
fn a_cache_that_cant_be_created_isnt_opened() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("file");
    std::fs::write(&file, "").unwrap();
    assert!(Cache::open(&file.join("cache")).is_none());
}

#[test]
fn a_sweep_of_more_checks_than_the_paired_models_keeps_every_report() {
    let f = cache();
    let models: Vec<Program> = (0..200)
        .map(|n| {
            load(
                &SPEC.replace("model b { const N = 2;", &format!("model b {{ const N = {n};")),
                "b",
            )
        })
        .collect();
    for program in &models {
        assert!(!cached(&check(program, &options(1), Some(&f.cache))));
    }
    for program in &models {
        assert!(cached(&check(program, &options(1), Some(&f.cache))));
    }
}

#[test]
fn an_edit_misses_the_report_but_keeps_the_models_size() {
    let f = cache();
    assert_eq!(f.cache.expected_distinct(&load(SPEC, "b")), None);
    check(&load(SPEC, "b"), &options(1), Some(&f.cache));
    let edited = load(&SPEC.replace("model b { const N = 2;", "model b { const N = 3;"), "b");
    assert_eq!(f.cache.expected_distinct(&edited), Some(3), "the count of the last check of b");
    assert!(!cached(&check(&edited, &options(1), Some(&f.cache))));
    assert_eq!(f.cache.expected_distinct(&edited), Some(4));
    assert_eq!(f.cache.expected_distinct(&load(SPEC, "a")), None, "another model's isn't");
}

#[test]
fn session_batches_hits_and_misses_into_one_commit() {
    let f = cache();
    let models: Vec<Program> = (0..16)
        .map(|n| {
            load(
                &SPEC.replace("model b { const N = 2;", &format!("model b {{ const N = {n};")),
                "b",
            )
        })
        .collect();
    // Cold session: all misses, single commit populates the store.
    {
        let session = f.cache.session();
        for program in &models {
            assert!(!cached(&spock_check::check_in(program, &options(1), Some(&session))));
        }
        session.commit();
    }
    // Warm session: all hits answered from the single snapshot.
    {
        let session = f.cache.session();
        for program in &models {
            let hit = spock_check::check_in(program, &options(1), Some(&session));
            assert!(cached(&hit));
            assert_eq!(hit.report.outcome, Outcome::Ok);
        }
        session.commit();
    }
}

#[test]
fn sessions_share_keys_and_retain_model_sizes_across_edits() {
    let f = cache();
    let original = load(SPEC, "b");
    let edited = load(&SPEC.replace("model b { const N = 2;", "model b { const N = 3;"), "b");
    let first = check(&original, &options(1), Some(&f.cache));
    {
        let session = f.cache.session();
        let hit = spock_check::check_in(&original, &options(4), Some(&session));
        assert!(cached(&hit));
        assert_eq!(answer(&hit.report), answer(&first.report));
        let fresh = spock_check::check_in(&edited, &options(1), Some(&session));
        assert!(!cached(&fresh));
        assert_eq!(fresh.report.distinct, 4);
        assert_eq!(f.cache.expected_distinct(&edited), Some(3));
    }
    assert_eq!(f.cache.expected_distinct(&edited), Some(4));
    assert!(cached(&check(&edited, &options(1), Some(&f.cache))));
    assert_eq!(f.cache.expected_distinct(&load(SPEC, "a")), None);
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn a_session_memory_stop_preserves_the_previous_hint_and_allows_a_retry() {
    let f = cache();
    let original = load(SPEC, "b");
    let edited = load(&SPEC.replace("model b { const N = 2;", "model b { const N = 3;"), "b");
    check(&original, &options(1), Some(&f.cache));
    let limited = Options { max_memory_bytes: Some(1), ..options(1) };
    for _ in 0..2 {
        let session = f.cache.session();
        let stopped = spock_check::check_in(&edited, &limited, Some(&session));
        assert!(!cached(&stopped));
        assert!(stopped.report.outcome.is_out_of_memory());
        session.commit();
        assert_eq!(f.cache.expected_distinct(&edited), Some(3));
    }
    let session = f.cache.session();
    let retry = spock_check::check_in(&edited, &options(1), Some(&session));
    assert!(!cached(&retry));
    assert_eq!(retry.report.outcome, Outcome::Ok);
    session.commit();
    assert_eq!(f.cache.expected_distinct(&edited), Some(4));
    assert!(cached(&check(&edited, &options(1), Some(&f.cache))));
}
