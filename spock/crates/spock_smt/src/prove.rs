//! Automatic inductive invariant proofs via SMT (RFD0009, Slice 2–3).
//!
//! Splits initiation (`Init => Ind`), consecution (`Ind /\ Next => Ind'`, per `(action, conjunct)`),
//! safety (`Ind => Invariants`), and step properties (`Ind /\ Next => StepProperties`) into
//! independent small SMT-LIB2 queries executed in parallel with `rayon`, decoding any `sat`
//! response into a concrete two-state counterexample to induction (CTI).
//!
//! A model with `constraints` or `step_constraints` is proved as the constrained system (F0017
//! §5): `C` is assumed of every pre-state and of the initial states `Ind` is established on, and
//! consecution is over the steps into the model, `Next /\ C(s')`. What `spock check` also checks
//! of a state the constraints exclude is a separate obligation: its declared invariants, the
//! properties of the step into it, and that the constraints evaluate on it. Integers are
//! checked 64-bit, so each `+`, `-`, `*`, unary `-` and partial sum owes a bounds VC, reported
//! as an `integer overflow` well-definedness obligation at the state it is evaluated in.

use crate::source::Source;
use std::{
    iter,
    path::PathBuf,
    time::{Duration, Instant},
};

use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use spock_ir::{ActionId, Program, Span};

use crate::{
    cache::VcCache,
    decode::{DecodedState, decode_state_with_card},
    encode::{Branch, Encoded, EvalCheck, NamedPred, Skolem, encode_for},
    evidence::ObligationKind,
    progress::{
        ObligationId, ObligationOutcome, ObligationPlan, ObligationScope, ProofSource,
        ProveObserver, ProvePhase, ProveProgress, Silent,
    },
    sexp::{Sexp, parse_one},
    solver::{CheckSat, Session, Solver},
};

mod liveness;
mod nonvacuity;

pub use liveness::{Agree, LivenessReport, SubAction};

/// Options for [`prove`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveOptions {
    pub solver: Solver,
    /// Per-obligation solver timeout.
    pub timeout: Duration,
    /// Maximum parallel solver workers (0 = rayon default).
    pub workers: usize,
    /// Check assumptions and initial-state existence for every admitted valuation.
    pub check_vacuity: bool,
    /// Record SMT-LIB2 transcripts for debugging (`--dump-smt`).
    pub dump_smt: bool,
    /// Disable the on-disk per-VC proof cache (`--no-cache`).
    pub no_cache: bool,
    /// Override the base cache directory (`--cache-dir`; VCs live under `<dir>/smt`).
    pub cache_dir: Option<PathBuf>,
}

impl Default for ProveOptions {
    fn default() -> Self {
        ProveOptions {
            solver: Solver::Z3,
            timeout: Duration::from_secs(10),
            workers: 0,
            check_vacuity: true,
            dump_smt: false,
            no_cache: false,
            cache_dir: None,
        }
    }
}

/// A concrete counterexample to induction (or to initiation / safety implication).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cti {
    /// Pre-state (satisfying `Ind`), None for initiation obligations.
    pub pre: Option<DecodedState>,
    /// Post-state (or initial state for initiation), with action + args when a step ran.
    pub post: Option<DecodedState>,
}

/// A failed proof obligation with its decoded counterexample.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Failure {
    pub kind: ObligationKind,
    /// Human-readable obligation label, e.g. `State::rm_prepare preserves State::inv#2`.
    pub label: String,
    pub action: Option<ActionId>,
    pub target: String,
    pub cti: Cti,
    pub smt: Option<String>,
}

/// An obligation the solver could not decide (`unknown` or timeout).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnknownObligation {
    pub kind: ObligationKind,
    pub label: String,
    pub reason: String,
    pub smt: Option<String>,
}

/// Summary outcome of [`prove`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProveOutcome {
    /// Every obligation was proved (`unsat`), and assumptions (if checked) are satisfiable.
    Proved,
    /// One or more obligations failed (`sat`) with concrete counterexamples.
    Failed { failures: Vec<Failure> },
    /// No obligation failed, but one or more returned `unknown` or timed out.
    Unknown { unknowns: Vec<UnknownObligation> },
    /// Encoding or solver error.
    Error { message: String, span: Option<Span> },
}

impl ProveOutcome {
    /// Exit code matching RFD0009 (0 proved, 10 contradictory assumptions or empty init, 12 invariant or
    /// inductive step failed, 13 step property failed, 15 unknown, 150 error).
    pub fn exit_code(&self) -> i32 {
        match self {
            ProveOutcome::Proved => 0,
            ProveOutcome::Failed { failures } => {
                if failures.iter().any(|f| {
                    matches!(f.kind, ObligationKind::Vacuity | ObligationKind::InitNonEmpty)
                }) {
                    10
                } else if failures.iter().all(|f| {
                    matches!(f.kind, ObligationKind::StepProperty | ObligationKind::InitProperty)
                }) {
                    13
                } else {
                    12
                }
            }
            ProveOutcome::Unknown { .. } => 15,
            ProveOutcome::Error { .. } => 150,
        }
    }
}

/// Full report of [`prove`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveReport {
    pub obligations: usize,
    pub proved: usize,
    pub failed: usize,
    pub unknown: usize,
    /// All unknown obligations (preserved even when `outcome` is `Failed`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unknowns: Vec<UnknownObligation>,
    /// Map fields automatically proved total on their key types and added to `TypeOK`.
    pub proved_total_maps: Vec<String>,
    /// For a model with `rankings` (F0017 §7): what they certify, and machine closure.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub liveness: Option<Box<LivenessReport>>,
    pub elapsed: Duration,
    pub outcome: ProveOutcome,
}

/// What ends the label of an obligation about a state the constraints exclude.
const EXCLUDED_INITIAL: &str = " at an initial state the constraints exclude";
const EXCLUDED_SUCCESSOR: &str = " at a successor the constraints exclude";

enum VcResult {
    Proved(ProofSource),
    Failed(Failure),
    Unknown(UnknownObligation),
    Error(String),
}

impl VcResult {
    /// The verdict this result reports as an obligation's live progress.
    fn progress_outcome(&self) -> ObligationOutcome {
        match self {
            VcResult::Proved(source) => ObligationOutcome::Proved(*source),
            VcResult::Failed(_) => ObligationOutcome::Failed,
            VcResult::Unknown(u) => ObligationOutcome::Unknown { reason: u.reason.clone() },
            VcResult::Error(message) => ObligationOutcome::Error { message: message.clone() },
        }
    }
}

struct VcTask {
    kind: ObligationKind,
    label: String,
    action: Option<ActionId>,
    target: String,
    /// Optional stronger queries (e.g. type checking the operands of a sequence update)
    /// tried in order first; if any is `Unsat`, `body` is guaranteed `Unsat`.
    fast_bodies: Vec<String>,
    /// A stronger query with fewer hypotheses, tried for one restart slice.
    /// Only `Unsat` proves the obligation. Any other answer needs the full query.
    relaxed: Option<String>,
    /// Assertions and declarations specific to this obligation (after `preamble` + assumptions).
    body: String,
    /// Whether `s_cur` is declared (pre-state) and `s_next` is declared (post-state).
    has_pre: bool,
    has_post: bool,
    step_args: Vec<(String, spock_ir::Ty, String)>,
    /// True when this obligation is an evaluation check inside an unordered short-circuiting
    /// quantifier/choose. A `Sat` counterexample degrades to `Unknown` ("evaluation order").
    uncertain_order: bool,
}

impl VcTask {
    fn traversal_exit(&self) -> bool {
        self.kind == ObligationKind::WellDefined
            && !self.has_post
            && self.target == crate::encode::TRAVERSAL_EXIT
    }
}

/// Proves the safety invariants, step properties, and initial properties of `program`'s model
/// by induction using an external SMT solver.
pub fn prove(program: &Program, options: &ProveOptions) -> ProveReport {
    prove_with_progress(program, options, &Silent)
}

/// [`prove`], reporting live progress to `observer`: phases, the obligation plan once it is
/// built, and each obligation's start and outcome (see [`crate::ProveEvent`]). The report is the
/// one [`prove`] returns, and every event is delivered before this returns.
pub fn prove_with_progress(
    program: &Program,
    options: &ProveOptions,
    observer: &dyn ProveObserver,
) -> ProveReport {
    crate::stack::on_big_stack(|| {
        let program = &*crate::commit::erase_committed_ops(program);
        let try_epr = !options.dump_smt
            && !program.has_ops()
            && (!options.check_vacuity || crate::epr::init_trivially_nonempty(program));
        let flat = spock_ir::sroa::flatten_opaque_fields(program);
        let active = flat.as_ref().map_or(program, |f| &f.program);
        let mut report = prove_here(active, try_epr, options, &ProveProgress::new(observer));
        if let Some(f) = &flat
            && let ProveOutcome::Failed { failures } = &mut report.outcome
        {
            for failure in failures {
                if let Some(pre) = &mut failure.cti.pre {
                    pre.fields = f.unflatten.unflatten_fields(&pre.fields);
                }
                if let Some(post) = &mut failure.cti.post {
                    post.fields = f.unflatten.unflatten_fields(&post.fields);
                }
            }
        }
        report
    })
}

/// [`prove_with_progress`], on this thread's stack.
fn prove_here(
    program: &Program,
    try_epr: bool,
    options: &ProveOptions,
    progress: &ProveProgress,
) -> ProveReport {
    let started = Instant::now();

    // 0. Fast path: pure-Rust in-process EPR + CDCL + RUP prover (microseconds, zero external
    //    solver). Falls back seamlessly to SMT-LIB2 for out-of-fragment specs or CTI decoding.
    if !options.dump_smt {
        progress.phase(ProvePhase::Epr);
    }
    let coi_for_epr = if try_epr { spock_ir::coi::project_dead_fields(program) } else { None };
    let epr_program = coi_for_epr.as_ref().map_or(program, |c| &c.program);
    // A program that still has operations has commit obligations, which the encoder checks.
    if try_epr
        && let crate::epr::EprStatus::Proved { obligations, proved_total_maps } =
            crate::epr::try_prove(epr_program, options.check_vacuity)
    {
        progress.epr_proved(obligations);
        return ProveReport {
            obligations,
            proved: obligations,
            failed: 0,
            unknown: 0,
            unknowns: Vec::new(),
            proved_total_maps,
            liveness: None,
            elapsed: started.elapsed(),
            outcome: ProveOutcome::Proved,
        };
    }

    // 0.25. When COI projected dead fields (such as unused `#field` ghost fields), try proving
    //       the projected program directly so Z3/cvc5 never encodes dead ghost state. If the
    //       proof succeeds, COI bisimulation guarantees validity on the full program; on CTI or
    //       Unknown, fall through to the unprojected program so decoded traces show all fields.
    if let Some(coi) = &coi_for_epr {
        let silent = ProveProgress::new(&Silent);
        let projected_report = prove_smt_body(
            &coi.program,
            options,
            &silent,
            started,
            rayon::ThreadPoolBuilder::build,
        );
        if projected_report.outcome == ProveOutcome::Proved {
            return projected_report;
        }
    }

    prove_smt_body(program, options, progress, started, rayon::ThreadPoolBuilder::build)
}

type BuildPool =
    fn(rayon::ThreadPoolBuilder) -> Result<rayon::ThreadPool, rayon::ThreadPoolBuildError>;

fn prove_smt_body(
    program: &Program,
    options: &ProveOptions,
    progress: &ProveProgress,
    started: Instant,
    build_pool: BuildPool,
) -> ProveReport {
    progress.phase(ProvePhase::Encoding);
    let enc = match encode_for(program, options.solver) {
        Ok(enc) => enc,
        Err(err) => {
            return ProveReport {
                obligations: 0,
                proved: 0,
                failed: 0,
                unknown: 0,
                unknowns: Vec::new(),
                proved_total_maps: Vec::new(),
                liveness: None,
                elapsed: started.elapsed(),
                outcome: ProveOutcome::Error { message: err.message, span: err.span },
            };
        }
    };

    // 0.5. Verify every bound constant evaluates cleanly and stays inside its declared type
    //      (exit 150 on failure, matching `spock_engine`).
    if !enc.const_checks.is_empty() {
        progress.phase(ProvePhase::ConstantChecks);
        match Session::start(options.solver, options.timeout, options.dump_smt) {
            Ok(mut session) => match check_const_checks(&enc, options.solver, &mut session) {
                Ok(ConstCheckResult::AllOk) => {}
                Ok(ConstCheckResult::Failed { message, span }) => {
                    return ProveReport {
                        obligations: 0,
                        proved: 0,
                        failed: 0,
                        unknown: 0,
                        unknowns: Vec::new(),
                        proved_total_maps: Vec::new(),
                        liveness: None,
                        elapsed: started.elapsed(),
                        outcome: ProveOutcome::Error { message, span: Some(span) },
                    };
                }
                Ok(ConstCheckResult::Unknown { name, reason }) => {
                    let u = UnknownObligation {
                        kind: ObligationKind::WellDefined,
                        label: format!("constant `{name}` check"),
                        reason,
                        smt: None,
                    };
                    return ProveReport {
                        obligations: 1,
                        proved: 0,
                        failed: 0,
                        unknown: 1,
                        unknowns: vec![u.clone()],
                        proved_total_maps: Vec::new(),
                        liveness: None,
                        elapsed: started.elapsed(),
                        outcome: ProveOutcome::Unknown { unknowns: vec![u] },
                    };
                }
                Err(message) => {
                    return ProveReport {
                        obligations: 0,
                        proved: 0,
                        failed: 0,
                        unknown: 0,
                        unknowns: Vec::new(),
                        proved_total_maps: Vec::new(),
                        liveness: None,
                        elapsed: started.elapsed(),
                        outcome: ProveOutcome::Error { message, span: None },
                    };
                }
            },
            Err(message) => {
                return ProveReport {
                    obligations: 0,
                    proved: 0,
                    failed: 0,
                    unknown: 0,
                    unknowns: Vec::new(),
                    proved_total_maps: Vec::new(),
                    liveness: None,
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Error { message, span: None },
                };
            }
        }
    }

    // 1. Nonvacuity is a prerequisite, like the constant checks above.
    let assumptions = assumptions_smt(&enc);
    let mut failures = Vec::new();
    if options.check_vacuity {
        progress.phase(ProvePhase::Vacuity);
        if let Some(mut report) = nonvacuity::check(&enc, &assumptions, options, started) {
            // NV0 asks whether a witness exists. It cannot show that computing the
            // candidates and testing their constraints was well-defined. Keep the
            // failed NV0 and check initiation before reporting an empty initial set.
            if let ProveOutcome::Failed { failures: found } = &mut report.outcome
                && let [failure] = found.as_slice()
                && failure.kind == ObligationKind::InitNonEmpty
            {
                failures.append(found);
            } else {
                return report;
            }
        }
    }
    let scope = if failures.is_empty() { Scope::Full } else { Scope::Initiation };

    let vc_cache = (!options.dump_smt && !options.no_cache)
        .then(|| {
            progress.phase(ProvePhase::CacheLoad);
            VcCache::open_with(
                options.no_cache,
                options.cache_dir.as_deref(),
                options.solver,
                !enc.abstract_sorts.is_empty(),
                &enc.preamble,
                &assumptions,
            )
        })
        .flatten();

    // 2. Automatically prove total-map domain invariants for `State` map fields (soundness:
    //    only kept if Z3 proves both `Init => dom_f` and `TypeOK /\ dom_f /\ Next => dom_f'`).
    let (proved_dom_fns, proved_total_maps) =
        if scope == Scope::Initiation || enc.needs_traversal_exit() {
            // No domain facts from an empty init or an unchecked traversal.
            (Vec::new(), Vec::new())
        } else {
            if !enc.total_map_candidates.is_empty() {
                progress.phase(ProvePhase::TotalMaps);
            }
            match prove_total_maps(&enc, &assumptions, vc_cache.as_ref(), options) {
                Ok(res) => res,
                Err(message) => {
                    commit_cache(vc_cache.as_ref(), progress);
                    return ProveReport {
                        obligations: 0,
                        proved: 0,
                        failed: 0,
                        unknown: 0,
                        unknowns: Vec::new(),
                        proved_total_maps: Vec::new(),
                        liveness: None,
                        elapsed: started.elapsed(),
                        outcome: ProveOutcome::Error { message, span: None },
                    };
                }
            }
        };

    // 3. Build proof obligations (with static frame/identity pruning).
    progress.phase(ProvePhase::Planning);
    let Plan { mut tasks, statically_proved, required } =
        build_tasks(&enc, &proved_dom_fns, scope, options);
    // Keep auxiliary liveness queries in their original slots.
    if tasks[..required].iter().any(VcTask::traversal_exit) {
        tasks[..required].sort_by_key(|task| !task.traversal_exit());
    }
    let retained = failures.len();
    let total = retained + required + statically_proved;
    progress.planned(ObligationPlan { statically_proved, queued: retained + tasks.len() });

    // 4. Execute remaining obligations in parallel.
    let results = match solve_tasks(
        &enc,
        &assumptions,
        vc_cache.as_ref(),
        QueuedObligations { retained: &failures, tasks: &tasks },
        options,
        progress,
        build_pool,
    ) {
        Ok(results) => results,
        Err(message) => {
            return ProveReport {
                obligations: total,
                proved: statically_proved,
                failed: failures.len(),
                unknown: 0,
                unknowns: Vec::new(),
                proved_total_maps,
                liveness: None,
                elapsed: started.elapsed(),
                outcome: ProveOutcome::Error { message, span: None },
            };
        }
    };

    commit_cache(vc_cache.as_ref(), progress);

    let mut proved = statically_proved;
    let mut unknowns = Vec::new();
    let mut results = results;
    // The tasks after the required ones are asked and reported; no verdict counts them.
    let agree: Vec<Option<bool>> = results
        .drain(required..)
        .map(|res| match res {
            VcResult::Proved(_) => Some(true),
            VcResult::Failed(_) => Some(false),
            VcResult::Unknown(_) | VcResult::Error(_) => None,
        })
        .collect();
    for res in results {
        match res {
            VcResult::Proved(_) => proved += 1,
            VcResult::Failed(f) => failures.push(f),
            VcResult::Unknown(u) => unknowns.push(u),
            VcResult::Error(message) => {
                return ProveReport {
                    obligations: total,
                    proved,
                    failed: failures.len(),
                    unknown: unknowns.len(),
                    unknowns,
                    proved_total_maps,
                    liveness: None,
                    elapsed: started.elapsed(),
                    outcome: ProveOutcome::Error { message, span: None },
                };
            }
        }
    }

    let failed = failures.len();
    let unknown = unknowns.len();
    let outcome = if !failures.is_empty() {
        ProveOutcome::Failed { failures }
    } else if !unknowns.is_empty() {
        ProveOutcome::Unknown { unknowns: unknowns.clone() }
    } else {
        ProveOutcome::Proved
    };
    let liveness = match scope {
        Scope::Full => {
            LivenessReport::of(&enc, outcome == ProveOutcome::Proved, &agree).map(Box::new)
        }
        Scope::Initiation => None,
    };

    ProveReport {
        obligations: total,
        proved,
        failed,
        unknown,
        unknowns,
        proved_total_maps,
        liveness,
        elapsed: started.elapsed(),
        outcome,
    }
}

/// The plan's queued entries, in ID order.
struct QueuedObligations<'a> {
    retained: &'a [Failure],
    tasks: &'a [VcTask],
}

/// Reports retained failures, then runs the remaining obligations in parallel. Each worker
/// reuses a warm solver session (non-incremental `(reset)` per VC) and can answer unchanged
/// proved VCs from the BLAKE3 cache. Results cover just the new queries in task order.
/// `Err` means the worker pool could not start.
fn solve_tasks(
    enc: &Encoded<'_>,
    assumptions: &str,
    vc_cache: Option<&VcCache>,
    QueuedObligations { retained, tasks }: QueuedObligations<'_>,
    options: &ProveOptions,
    progress: &ProveProgress,
    build_pool: BuildPool,
) -> Result<Vec<VcResult>, String> {
    progress.phase(ProvePhase::Solving);
    // NV0 was decided during vacuity. Report it before pool creation can fail,
    // without another solver call or CTI.
    for (index, failure) in retained.iter().enumerate() {
        progress
            .start(ObligationId::new(index), failure.kind, &failure.label)
            .finish(ObligationOutcome::Failed);
    }
    let run_batch = |tasks: &[VcTask], offset: usize| -> Vec<VcResult> {
        let query_id = |index| ObligationId::new(retained.len() + offset + index);
        if options.dump_smt {
            tasks
                .par_iter()
                .enumerate()
                .map(|(index, task)| {
                    let scope = progress.start(query_id(index), task.kind, &task.label);
                    let res = run_task_fresh(enc, assumptions, task, options, &scope);
                    scope.finish(res.progress_outcome());
                    res
                })
                .collect()
        } else {
            tasks
                .par_iter()
                .enumerate()
                .map_init(
                    || Option::<Session>::None,
                    |slot, (index, task)| {
                        let scope = progress.start(query_id(index), task.kind, &task.label);
                        let res = run_task_pooled(
                            enc,
                            assumptions,
                            vc_cache,
                            slot,
                            task,
                            options,
                            &scope,
                        );
                        scope.finish(res.progress_outcome());
                        res
                    },
                )
                .collect()
        }
    };
    let run_all = || {
        // Without the exit proofs, the bounded successor is neither a
        // verified value nor evidence of a violation. Withhold all queries
        // that could depend on it, including reports of counterexamples.
        let n = tasks.iter().take_while(|task| task.traversal_exit()).count();
        if n == 0 {
            return run_batch(tasks, 0);
        }
        let mut results = run_batch(&tasks[..n], 0);
        if results.iter().all(|result| matches!(result, VcResult::Proved(_))) {
            results.extend(run_batch(&tasks[n..], n));
        } else {
            for (index, task) in tasks.iter().enumerate().skip(n) {
                let id = ObligationId::new(retained.len() + index);
                let res = VcResult::Unknown(UnknownObligation {
                    kind: task.kind,
                    label: task.label.clone(),
                    reason: "recursive traversal exit not established".to_owned(),
                    smt: None,
                });
                progress.start(id, task.kind, &task.label).finish(res.progress_outcome());
                results.push(res);
            }
        }
        results
    };
    if cfg!(target_family = "wasm") {
        return Ok(run_all());
    }
    // Every obligation is encoded and decoded on a worker, so the workers get the big stack
    // too (P1-AA); `num_threads(0)` is rayon's default count.
    let builder = rayon::ThreadPoolBuilder::new()
        .num_threads(options.workers)
        .stack_size(crate::stack::STACK_BYTES);
    let pool = build_pool(builder).map_err(|e| e.to_string())?;
    Ok(pool.install(run_all))
}

/// Persists this run's cache hits and newly proved VCs, if the cache is open.
fn commit_cache(vc_cache: Option<&VcCache>, progress: &ProveProgress) {
    if let Some(cache) = vc_cache {
        progress.phase(ProvePhase::CacheCommit);
        cache.commit();
    }
}

fn assumptions_smt(enc: &Encoded<'_>) -> String {
    let mut out = Source::default();
    for (_, a) in &enc.assumptions {
        writeln!(out, "(assert {a})");
    }
    out.into_string()
}

/// Proves which `State` map fields are inductively total on their key type.
fn prove_total_maps(
    enc: &Encoded<'_>,
    assumptions: &str,
    cache: Option<&VcCache>,
    options: &ProveOptions,
) -> Result<(Vec<String>, Vec<String>), String> {
    if enc.total_map_candidates.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut active: Vec<(usize, String, String)> = enc
        .total_map_candidates
        .iter()
        .map(|(fi, name, fn_name)| (*fi, fn_name.clone(), name.clone()))
        .collect();
    let state_def_id = enc.program.state.0 as usize;
    let num_fields = state_field_count(enc.program);
    let branch_writes: Vec<Option<u64>> = enc
        .next_branches
        .iter()
        .map(|b| written_fields(&b.next, state_def_id, num_fields))
        .collect();
    let state_ty = enc.state_ty.index();
    let typeok = |s: &str| {
        if enc.state_typeok { format!("(typeok_{state_ty} {s})") } else { "true".to_owned() }
    };

    // Quick fixpoint: keep only candidates preserved by both `init` and all `next` branches.
    // Lazily spawns one warm solver process with `(reset)` only on the first cache miss.
    let tot_timeout = if options.timeout.is_zero() {
        Duration::from_secs(2)
    } else {
        options.timeout.min(Duration::from_secs(2))
    };
    let mut session: Option<Session> = None;

    let mut check_unsat = |q: &str| -> Result<bool, String> {
        let key = cache.map(|c| c.key(q));
        if let (Some(c), Some(k)) = (cache, key)
            && c.is_proved(k)
        {
            return Ok(true);
        }
        if session.is_none() {
            session = Some(Session::start(options.solver, tot_timeout, options.dump_smt)?);
        }
        let s = session.as_mut().expect("session initialized");
        s.reset()?;
        let sat = s
            .send(&enc.preamble)
            .and_then(|()| s.send(assumptions))
            .and_then(|()| s.send(q))
            .and_then(|()| s.check_sat());
        let (sat, _) = attach_transcript_on_err(
            crosscheck_abstract_unsat(enc, s, assumptions, q, sat, false),
            s,
        )?;
        if sat == CheckSat::Unsat {
            if let (Some(c), Some(k)) = (cache, key) {
                c.record_proved(k);
            }
            Ok(true)
        } else {
            Ok(false)
        }
    };

    loop {
        let mut keep = Vec::with_capacity(active.len());
        let mut dropped = false;
        for (field_idx, fn_name, field_name) in &active {
            // 1. Check `Init => fn_name(s_next)` for every init branch.
            let mut ok = true;
            for b in &enc.init_branches {
                let mut q = Source::default();
                for sk in &b.skolems {
                    sk.declare(&mut q);
                }
                for ax in &b.axioms {
                    writeln!(q, "(assert {ax})");
                }
                writeln!(q, "(assert {})", b.guard);
                writeln!(q, "(declare-const s_next {})", enc.state_sort);
                writeln!(
                    q,
                    "(assert {})",
                    enc.branch_state_eq("s_next", &b.next, b.next_fields.as_deref())
                );
                writeln!(q, "(assert (not ({fn_name} s_next)))");
                if !check_unsat(&q)? {
                    ok = false;
                    break;
                }
            }
            if !ok {
                dropped = true;
                continue;
            }
            // 2. Check `TypeOK(s_cur) /\ all active(s_cur) /\ Next => fn_name(s_next)`,
            //    skipping branches that leave `field_idx` syntactically unchanged.
            for (b, writes) in enc.next_branches.iter().zip(&branch_writes) {
                if let Some(w) = writes
                    && *field_idx < 64
                    && (w & (1u64 << *field_idx)) == 0
                {
                    continue;
                }
                let mut q = Source::default();
                writeln!(q, "(declare-const s_cur {})", enc.state_sort);
                if enc.state_typeok {
                    writeln!(q, "(assert {})", typeok("s_cur"));
                }
                for (_, afn, _) in &active {
                    writeln!(q, "(assert ({afn} s_cur))");
                }
                for sk in &b.skolems {
                    sk.declare(&mut q);
                }
                for ax in &b.axioms {
                    writeln!(q, "(assert {ax})");
                }
                writeln!(q, "(assert {})", b.guard);
                writeln!(q, "(declare-const s_next {})", enc.state_sort);
                writeln!(
                    q,
                    "(assert {})",
                    enc.branch_state_eq("s_next", &b.next, b.next_fields.as_deref())
                );
                writeln!(q, "(assert (not ({fn_name} s_next)))");
                if !check_unsat(&q)? {
                    ok = false;
                    break;
                }
            }
            if ok {
                keep.push((*field_idx, fn_name.clone(), field_name.clone()));
            } else {
                dropped = true;
            }
        }
        active = keep;
        if !dropped || active.is_empty() {
            break;
        }
    }

    let fns = active.iter().map(|(_, f, _)| f.clone()).collect();
    let mut names = Vec::new();
    for (_, _, n) in active {
        if !names.contains(&n) {
            names.push(n);
        }
    }
    Ok((fns, names))
}

fn wd_fast_bodies(
    no_wd_prefix: Option<&str>,
    full_prefix: &str,
    goal: &str,
    simple_goal: Option<&str>,
) -> Vec<String> {
    let mut out = Vec::new();
    match (no_wd_prefix, simple_goal) {
        (Some(p), Some(s)) => {
            out.push(format!("{p}(assert (not {s}))\n"));
            out.push(format!("{p}(assert (not {goal}))\n"));
        }
        (Some(p), None) => {
            out.push(format!("{p}(assert (not {goal}))\n"));
        }
        (None, Some(s)) => {
            out.push(format!("{full_prefix}(assert (not {s}))\n"));
        }
        (None, None) => {}
    }
    out
}

/// Where a predicate is checked at a post-state: what its obligations' labels begin with and how
/// a counterexample decodes.
struct Site<'a> {
    /// The `init` branch or the action taken.
    subject: &'a str,
    action: ActionId,
    step_args: &'a [(String, spock_ir::Ty, String)],
    /// Whether `s_cur` is declared: a step, not an initial state.
    has_pre: bool,
}

/// A predicate's evaluation obligations: its `choose` witnesses and its partial operations.
struct Evaluation<'a> {
    choose: &'a [String],
    checks: &'a [EvalCheck],
}

impl Site<'_> {
    fn task(
        &self,
        kind: ObligationKind,
        label: String,
        target: &str,
        (fast_bodies, body): (Vec<String>, String),
    ) -> VcTask {
        VcTask {
            kind,
            label,
            action: Some(self.action),
            target: target.to_owned(),
            fast_bodies,
            relaxed: None,
            body,
            has_pre: self.has_pre,
            has_post: true,
            step_args: self.step_args.to_vec(),
            uncertain_order: false,
        }
    }

    /// Queues that the predicate `name` evaluates at this site. `prefix` is the hypotheses;
    /// `no_wd` is the same without `wd(Ind)(s_cur)`, tried first where it differs. Returns the
    /// number of checks `discharged` proves statically.
    fn well_defined(
        &self,
        name: &str,
        (no_wd, prefix): (Option<&str>, &str),
        evaluation: &Evaluation<'_>,
        discharged: &dyn Fn(&EvalCheck) -> bool,
        tasks: &mut Vec<VcTask>,
    ) -> usize {
        let subject = self.subject;
        if !evaluation.choose.is_empty() {
            let goal = crate::encode::smt_and(evaluation.choose);
            let fast_bodies = wd_fast_bodies(no_wd, prefix, &goal, None);
            let body = format!("{prefix}(assert (not {goal}))\n");
            let label = format!("{subject} / {name} satisfies choose witness");
            tasks.push(self.task(ObligationKind::WellDefined, label, name, (fast_bodies, body)));
        }
        let mut statically_proved = 0;
        for ev in evaluation.checks {
            if discharged(ev) {
                statically_proved += 1;
                continue;
            }
            let fast_bodies = wd_fast_bodies(no_wd, prefix, &ev.smt, ev.simple_smt.as_deref());
            let body = format!("{prefix}(assert (not {}))\n", ev.smt);
            let label = format!("{subject} / {name} evaluation well-defined: {}", ev.reason);
            let mut task = self.task(ObligationKind::WellDefined, label, name, (fast_bodies, body));
            task.uncertain_order = ev.uncertain_order;
            tasks.push(task);
        }
        statically_proved
    }
}

/// Declares `skolems` and asserts `axioms`, the definitions a predicate's formula rests on.
fn declare(out: &mut Source, skolems: &[Skolem], axioms: &[String]) {
    for sk in skolems {
        sk.declare(out);
    }
    for ax in axioms {
        writeln!(out, "(assert {ax})");
    }
}

/// The obligations of a model, in the order they are solved.
struct Plan {
    tasks: Vec<VcTask>,
    statically_proved: usize,
    /// The first `required` tasks are the proof's; the rest are reported alone.
    required: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope {
    Initiation,
    Full,
}

/// Try to simulate a step with its own arguments and the fields of a chosen record.
/// A universal hypothesis implies its instance. An instance of a positive
/// existential goal implies that goal. Thus only UNSAT transfers to the original VC.
fn record_step_instance(
    enc: &Encoded<'_>,
    b: &Branch,
    sp: &NamedPred,
    typed_pre: &str,
    branch: &str,
) -> Option<String> {
    use crate::decode::format_sexp;
    use Sexp::{Atom, List};
    use spock_ir::TypeDefKind;

    fn parse(s: &str) -> Option<Sexp> {
        let (term, rest) = parse_one(s).ok()?;
        // Quoted symbols and strings can lose spelling in the model parser.
        // Never rewrite a term unless it round-trips byte for byte.
        (rest.is_empty() && format_sexp(&term) == s).then_some(term)
    }

    // Descend only through positive positions. Never specialize a condition,
    // a let binding or the argument of a negation.
    fn specialize(term: &mut Sexp, terms: &[(String, Sexp)]) -> bool {
        let List(items) = term else { return false };
        match items.as_mut_slice() {
            [Atom(op), _, body] if op == "let" => specialize(body, terms),
            [Atom(op), args @ ..] if op == "or" || op == "and" => {
                let mut changed = false;
                for arg in args {
                    changed |= specialize(arg, terms);
                }
                changed
            }
            [Atom(op), List(vars), _] if op == "exists" => {
                let mut bindings = Vec::new();
                for var in vars.iter() {
                    let Some([name, Atom(sort)]) = var.as_list() else { return false };
                    let Some((_, arg)) = terms.iter().find(|(s, _)| s == sort) else {
                        return false;
                    };
                    bindings.push(List(vec![name.clone(), arg.clone()]));
                }
                *op = "let".into();
                *vars = bindings;
                true
            }
            _ => false,
        }
    }

    if enc.has_abstract_model()
        || !sp.smt.contains("(exists ")
        || !sp.skolems.is_empty()
        || !sp.axioms.is_empty()
    {
        return None;
    }
    // Sort matching is only a guess. All guards, including erased source
    // type bounds, remain in the instantiated goal.
    let mut terms = Vec::new();
    let mut record = None;
    for sk in b.skolems.iter().filter(|sk| sk.args.is_empty()) {
        let arg = Atom(sk.name.clone());
        terms.push((sk.ret.clone(), arg.clone()));
        if let Some(id) = sk.ret.strip_prefix("T_").and_then(|id| id.parse::<usize>().ok())
            && let TypeDefKind::Struct(fields) = &enc.program.types.get(id)?.kind
        {
            record = Some((sk.ret.as_str(), arg.clone()));
            for (i, field) in fields.iter().enumerate() {
                let proj = List(vec![Atom(format!("T_{id}_f{i}")), arg.clone()]);
                terms.push((enc.sort(field.ty), proj));
            }
        }
    }
    let (sort, arg) = record?;
    let mut goal = parse(&sp.smt)?;
    if !specialize(&mut goal, &terms) {
        return None;
    }

    let mut out = Source::from(format!("{typed_pre}{branch}"));
    // Give Z3 the concrete instance and goal before the remaining
    // quantified premises. Keep all of them in the same query.
    let mut other = Source::default();
    let mut instantiated = false;
    for ind in &enc.inductive {
        if !ind.skolems.is_empty() || !ind.axioms.is_empty() {
            return None;
        }
        if ind.smt.starts_with("(forall ")
            && let Some(List(expr)) = parse(&ind.smt)
            && let [Atom(op), List(vars), body] = expr.as_slice()
            && op == "forall"
            && let [var] = vars.as_slice()
            && let Some([Atom(name), Atom(ty)]) = var.as_list()
            && ty == sort
        {
            instantiated = true;
            writeln!(out, "(assert (let (({name} {})) {}))", format_sexp(&arg), format_sexp(body));
        } else {
            writeln!(other, "(assert {})", ind.smt);
        }
    }
    if !instantiated {
        return None;
    }
    writeln!(out, "(assert (not {}))", format_sexp(&goal));
    writeln!(out, "(assert (not (= s_cur s_next)))");
    out.push_str(&other);
    Some(out.into_string())
}

/// A map of bounded sets can force a separate finite-support equality for
/// every key in the post-state. Instead ask for a violating entry. Absent
/// keys impose no condition. Every present entry must satisfy both original
/// predicates, including keys outside the declared range.
fn set_map_type_goal(enc: &Encoded<'_>, field: usize) -> Option<String> {
    use spock_ir::{Type, TypeDefKind};

    let p = enc.program;
    let TypeDefKind::Struct(fields) = &p.types[p.state.index()].kind else { return None };
    let Type::Map(key, value) = p.tys[fields.get(field)?.ty.index()] else { return None };
    let Type::Range { lo, hi } = p.tys[key.index()] else { return None };
    let Type::Set(element) = p.tys[value.index()] else { return None };
    // Both TypeOK predicates exist. For larger key ranges the ordinary
    // encoding already quantifies over the keys.
    if !matches!(p.tys[element.index()], Type::Range { .. })
        || enc.const_ints.get(&hi)?.abs_diff(*enc.const_ints.get(&lo)?) >= 16
    {
        return None;
    }
    let cv = enc.canonical_tys[value.index()].0;
    let entry = format!("(select (T_{}_f{field} s_next) __k)", p.state.0);
    Some(format!(
        "(forall ((__k Int)) (=> ((_ is OptSome_{cv}) {entry}) \
         (and (typeok_{} __k) (typeok_{} (opt_val_{cv} {entry})))))",
        key.0, value.0
    ))
}

/// If P(s, x) implies P(s', x) for every x, then a universal invariant
/// is preserved. The converse need not hold: the step might need P(s, y)
/// for a different y. Only UNSAT on this stronger query can prove the step.
fn pointwise_preservation(ind: &NamedPred, post: &str) -> Option<String> {
    let pre = ind.smt.as_str();
    if !ind.skolems.is_empty() || !ind.axioms.is_empty() || !pre.contains("(exists ") {
        return None;
    }
    let (vars, _) = parse_one(pre.strip_prefix("(forall ")?).ok()?;
    let prefix = format!("(forall {} ", crate::decode::format_sexp(&vars));
    // Require identical, byte-exact binders and leave both guarded bodies intact.
    let before = pre.strip_prefix(&prefix)?.strip_suffix(')')?;
    let after = post.strip_prefix(&prefix)?.strip_suffix(')')?;
    Some(format!("{prefix}(=> {before} {after}))"))
}

fn build_tasks(
    enc: &Encoded<'_>,
    proved_dom_fns: &[String],
    scope: Scope,
    options: &ProveOptions,
) -> Plan {
    let mut tasks = Vec::new();
    let mut statically_proved = 0usize;
    let state_def_id = enc.program.state.0 as usize;
    let num_fields = state_field_count(enc.program);
    let state_ty = enc.state_ty.index();
    let typeok_call = |var: &str| format!("(typeok_{state_ty} {var})");
    let ind_reads: Vec<Option<u64>> =
        enc.inductive.iter().map(|ind| read_fields(ind, state_def_id, num_fields)).collect();
    let reads_of = |preds: &[NamedPred]| -> Vec<Option<u64>> {
        preds.iter().map(|pred| read_fields(pred, state_def_id, num_fields)).collect()
    };
    let constraint_reads = reads_of(&enc.constraints);
    let invariant_reads = reads_of(&enc.invariants);
    let proved_dom_set: rustc_hash::FxHashSet<&str> =
        proved_dom_fns.iter().map(String::as_str).collect();
    let ev_proved_total = |ev: &crate::encode::EvalCheck| {
        ev.map_dom_fn.as_deref().is_some_and(|d| proved_dom_set.contains(d))
    };

    // Pre-state assumptions for consecution and implication:
    // `TypeOK(s_cur) /\ doms(s_cur) /\ C(s_cur) /\ Ind(s_cur)`, `C` the state constraints: a
    // pre-state is a state of the model.
    // `pre_block_with_wd` additionally assumes `wd(C)(s_cur)` and `wd(Ind)(s_cur)` and is used only for the
    // inductive `wd(Ind)(s_next)` and separate `wd(Inv)(s_cur)` tasks so heavy short-circuit
    // quantifiers do not pollute unrelated `TypeOK`/invariant/refinement queries.
    let mut pre_block = Source::default();
    writeln!(pre_block, "(declare-const s_cur {})", enc.state_sort);
    if enc.state_typeok {
        writeln!(pre_block, "(assert {})", typeok_call("s_cur"));
    }
    for d in proved_dom_fns {
        writeln!(pre_block, "(assert ({d} s_cur))");
    }
    // A pre-state is a state of the engine, whose integers are 64-bit.
    for fact in enc.scalar_i64_facts("s_cur") {
        writeln!(pre_block, "(assert {fact})");
    }
    // The typed pre-state, before adding any conjuncts or constraints.
    let pre_core = pre_block.clone();
    // Field types often follow from just the typed state and the transition.
    // Try that before introducing the model's quantified predicates. Keep
    // abstract queries on their original finite cross-check path.
    let type_pre =
        enc.abstract_sorts.is_empty() && (!enc.inductive.is_empty() || !enc.constraints.is_empty());
    // Save the typed pre-state before adding constraints and induction hypotheses.
    // Bound this extra attempt. Session::reset restores the ordinary query timeout.
    let fast_limit =
        (options.solver == Solver::Z3 && !options.timeout.is_zero() && type_pre).then(|| {
            let ms = options.timeout.as_millis().clamp(1, 500);
            format!("(set-option :timeout {ms})\n")
        });
    let fast_pre = fast_limit.as_ref().map(|limit| format!("{limit}{pre_block}"));
    // `pre_block` without the constraints, for the `relaxed` queries.
    let mut pre_block_relaxed = pre_block.clone();
    let mut pre_wd_asserts = Source::default();
    for (i, ind) in enc.constraints.iter().chain(&enc.inductive).enumerate() {
        for sk in &ind.skolems {
            sk.declare(&mut pre_block);
        }
        for ax in &ind.axioms {
            writeln!(pre_block, "(assert {ax})");
        }
        if i >= enc.constraints.len() {
            for sk in &ind.skolems {
                sk.declare(&mut pre_block_relaxed);
            }
            for ax in &ind.axioms {
                writeln!(pre_block_relaxed, "(assert {ax})");
            }
            writeln!(pre_block_relaxed, "(assert {})", ind.smt);
        }
        for ev in &ind.eval_checks {
            if !ev.uncertain_order && !ev_proved_total(ev) {
                writeln!(pre_wd_asserts, "(assert {})", ev.smt);
            }
        }
        for ch in &ind.choose_defined {
            writeln!(pre_wd_asserts, "(assert {ch})");
        }
        writeln!(pre_block, "(assert {})", ind.smt);
    }
    let pre_block_with_wd = format!("{pre_block}{pre_wd_asserts}");

    // Rename `s_cur` -> `s_next` in state predicates when asserting the negated post-state goal.
    let at_next = |pred: &NamedPred| -> (
        Vec<Skolem>,
        Vec<String>,
        String,
        Vec<String>,
        Vec<crate::encode::EvalCheck>,
    ) {
        let rename = |s: &str| replace_ident(s, "s_cur", "s_next");
        let skolems = pred
            .skolems
            .iter()
            .map(|sk| Skolem { name: format!("{}_post", sk.name), ..sk.clone() })
            .collect::<Vec<_>>();
        let mut smt = rename(&pred.smt);
        let mut axioms: Vec<String> = pred.axioms.iter().map(|a| rename(a)).collect();
        let mut choose_defined: Vec<String> =
            pred.choose_defined.iter().map(|c| rename(c)).collect();
        let mut eval_checks = pred.eval_checks.clone();
        for ev in &mut eval_checks {
            ev.map_formulas(rename);
        }
        for sk in &pred.skolems {
            let new = format!("{}_post", sk.name);
            smt = replace_ident(&smt, &sk.name, &new);
            for ax in &mut axioms {
                *ax = replace_ident(ax, &sk.name, &new);
            }
            for ch in &mut choose_defined {
                *ch = replace_ident(ch, &sk.name, &new);
            }
            for ev in &mut eval_checks {
                ev.map_formulas(|s| replace_ident(s, &sk.name, &new));
            }
        }
        (skolems, axioms, smt, choose_defined, eval_checks)
    };

    // The constrained system (F0017 §5). An initial state is in the model when it satisfies the
    // state constraints `C`; a step is, when its post-state satisfies `C` and the step satisfies
    // the step constraints. `*_in` assumes that of `s_next`, and `*_out` its negation: a state
    // the constraints exclude, which `spock check` still checks and then drops.
    let constraints_post: Vec<_> = enc.constraints.iter().map(&at_next).collect();
    let mut post_decls = Source::default();
    for (skolems, axioms, ..) in &constraints_post {
        declare(&mut post_decls, skolems, axioms);
    }
    let mut step_decls = post_decls.clone();
    for sc in &enc.step_constraints {
        declare(&mut step_decls, &sc.skolems, &sc.axioms);
    }
    let init_in_model = crate::encode::smt_and(
        &constraints_post.iter().map(|(_, _, smt, ..)| smt.clone()).collect::<Vec<_>>(),
    );
    let step_in_model = crate::encode::smt_and(
        &std::iter::once(init_in_model.clone())
            .chain(enc.step_constraints.iter().map(|sc| sc.smt.clone()))
            .collect::<Vec<_>>(),
    );
    let assume = |decls: &Source, holds: bool, in_model: &str| {
        let fact = if holds { in_model.to_owned() } else { format!("(not {in_model})") };
        format!("{decls}(assert {fact})\n")
    };
    let has_constraints = !enc.constraints.is_empty();
    let has_step_bounds = has_constraints || !enc.step_constraints.is_empty();
    // The constraints are evaluated in order, and the first that is false ends the evaluation
    // (`Pipeline.Model.allOf`): each is owed to evaluate where those before it hold, and a step
    // constraint where the state constraints do. `before_constraint[k]` assumes the first `k`
    // state constraints of `s_next`, `before_step_constraint[j]` all of them and the first `j`
    // step constraints.
    let mut holding = Source::default();
    let mut before_constraint = Vec::with_capacity(constraints_post.len());
    for (skolems, axioms, smt, ..) in &constraints_post {
        before_constraint.push(holding.to_string());
        declare(&mut holding, skolems, axioms);
        writeln!(holding, "(assert {smt})");
    }
    let mut before_step_constraint = Vec::with_capacity(enc.step_constraints.len());
    for sc in &enc.step_constraints {
        before_step_constraint.push(holding.to_string());
        declare(&mut holding, &sc.skolems, &sc.axioms);
        writeln!(holding, "(assert {})", sc.smt);
    }
    let init_in = has_constraints.then(|| assume(&post_decls, true, &init_in_model));
    let init_out = has_constraints.then(|| assume(&post_decls, false, &init_in_model));
    let step_in = has_step_bounds.then(|| assume(&step_decls, true, &step_in_model));
    let step_out = has_step_bounds.then(|| assume(&step_decls, false, &step_in_model));
    let init_in = init_in.as_deref().unwrap_or_default();
    let step_in = step_in.as_deref().unwrap_or_default();

    // 1. Initiation: for each `init` branch, check choose witnesses, TypeOK, each inductive
    //    conjunct, and initial_props.
    for (bi, b) in enc.init_branches.iter().enumerate() {
        let branch_name = format!("{}#{}", enc.program.actions[b.action.index()].name, bi + 1);
        let init_prefix = branch_smt(enc, b, false);

        if !b.choose_defined.is_empty() || !b.eval_checks.is_empty() {
            let mut eval_prefix = Source::default();
            for sk in &b.skolems {
                sk.declare(&mut eval_prefix);
            }
            for ax in &b.axioms {
                writeln!(eval_prefix, "(assert {ax})");
            }
            if !b.choose_defined.is_empty() {
                let mut body = eval_prefix.clone();
                writeln!(body, "(assert (not {}))", crate::encode::smt_and(&b.choose_defined));
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} satisfies choose witness"),
                    action: Some(b.action),
                    target: "choose witness".to_owned(),
                    fast_bodies: Vec::new(),
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: false,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &b.eval_checks {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies =
                    wd_fast_bodies(None, &eval_prefix, &ev.smt, ev.simple_smt.as_deref());
                let mut body = eval_prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} evaluation well-defined: {}", ev.reason),
                    action: Some(b.action),
                    target: ev.reason.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: false,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
        }

        if enc.state_typeok {
            let mut body = Source::from(init_prefix.clone());
            writeln!(body, "(assert (not {}))", typeok_call("s_next"));
            tasks.push(VcTask {
                kind: ObligationKind::InitType,
                label: format!("{branch_name} satisfies State types"),
                action: Some(b.action),
                target: "State types".to_owned(),
                fast_bodies: Vec::new(),
                relaxed: None,
                body: body.into_string(),
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
        let site =
            Site { subject: &branch_name, action: b.action, step_args: &b.args, has_pre: false };
        // The constraints evaluate on every initial state, in the model or not.
        for ((c, (sk, ax, _, post_choose, post_evals)), before) in
            enc.constraints.iter().zip(&constraints_post).zip(&before_constraint)
        {
            let mut prefix = Source::from(format!("{init_prefix}{before}"));
            declare(&mut prefix, sk, ax);
            let evaluation = Evaluation { choose: post_choose, checks: post_evals };
            statically_proved += site.well_defined(
                &c.name,
                (None, prefix.as_str()),
                &evaluation,
                &ev_proved_total,
                &mut tasks,
            );
        }
        // An initial state the constraints exclude satisfies the declared invariants.
        if let Some(init_out) = &init_out {
            for inv in &enc.invariants {
                let (sk, ax, post_smt, post_choose, post_evals) = at_next(inv);
                let mut prefix = Source::from(format!("{init_prefix}{init_out}"));
                declare(&mut prefix, &sk, &ax);
                let evaluation = Evaluation { choose: &post_choose, checks: &post_evals };
                statically_proved += site.well_defined(
                    &inv.name,
                    (None, prefix.as_str()),
                    &evaluation,
                    &ev_proved_total,
                    &mut tasks,
                );
                let label = format!("{branch_name} establishes {}{EXCLUDED_INITIAL}", inv.name);
                let body = format!("{prefix}(assert (not {post_smt}))\n");
                tasks.push(site.task(
                    ObligationKind::InitInductive,
                    label,
                    &inv.name,
                    (Vec::new(), body),
                ));
            }
        }
        for ind in &enc.inductive {
            let (sk, ax, post_smt, post_choose, post_evals) = at_next(ind);
            let mut prefix = Source::from(format!("{init_prefix}{init_in}"));
            for s in &sk {
                s.declare(&mut prefix);
            }
            for a in ax {
                writeln!(prefix, "(assert {a})");
            }
            if !post_choose.is_empty() {
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", crate::encode::smt_and(&post_choose));
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} / {} satisfies choose witness", ind.name),
                    action: Some(b.action),
                    target: ind.name.clone(),
                    fast_bodies: Vec::new(),
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &post_evals {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(None, &prefix, &ev.smt, ev.simple_smt.as_deref());
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{branch_name} / {} evaluation well-defined: {}",
                        ind.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: ind.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            let mut body = prefix;
            writeln!(body, "(assert (not {post_smt}))");
            tasks.push(VcTask {
                kind: ObligationKind::InitInductive,
                label: format!("{branch_name} establishes {}", ind.name),
                action: Some(b.action),
                target: ind.name.clone(),
                fast_bodies: Vec::new(),
                relaxed: None,
                body: body.into_string(),
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
        for prop in &enc.initial_props {
            let (sk, ax, post_smt, post_choose, post_evals) = at_next(prop);
            let mut prefix = Source::from(init_prefix.clone());
            for s in &sk {
                s.declare(&mut prefix);
            }
            for a in ax {
                writeln!(prefix, "(assert {a})");
            }
            if !post_choose.is_empty() {
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", crate::encode::smt_and(&post_choose));
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{branch_name} / {} satisfies choose witness", prop.name),
                    action: Some(b.action),
                    target: prop.name.clone(),
                    fast_bodies: Vec::new(),
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &post_evals {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = wd_fast_bodies(None, &prefix, &ev.smt, ev.simple_smt.as_deref());
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{branch_name} / {} evaluation well-defined: {}",
                        prop.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: prop.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: false,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            if let Some(init_out) = &init_out {
                let label = format!("{branch_name} satisfies {}{EXCLUDED_INITIAL}", prop.name);
                let body = format!("{prefix}{init_out}(assert (not {post_smt}))\n");
                tasks.push(site.task(
                    ObligationKind::InitProperty,
                    label,
                    &prop.name,
                    (Vec::new(), body),
                ));
            }
            let mut body = prefix;
            body.push_str(init_in);
            writeln!(body, "(assert (not {post_smt}))");
            tasks.push(VcTask {
                kind: ObligationKind::InitProperty,
                label: format!("{branch_name} satisfies {}", prop.name),
                action: Some(b.action),
                target: prop.name.clone(),
                fast_bodies: Vec::new(),
                relaxed: None,
                body: body.into_string(),
                has_pre: false,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
    }

    if scope == Scope::Initiation {
        return Plan { required: tasks.len(), tasks, statically_proved };
    }

    // 2. Consecution: for each `next` branch, check choose witnesses, per-field TypeOK, each
    //    inductive conjunct, and step_properties, statically pruning obligations untouched by the
    //    branch's write set.
    let has_pre_wd = !pre_wd_asserts.is_empty();
    // An evaluation can follow from just the typed state and local hypotheses.
    // Drop the pre-state predicates from the stronger query only, leaving the
    // entire suffix (transition, definitions and any step restrictions) intact.
    // A SAT result here cannot refute a check that relies on those predicates.
    let eval_bodies = |no_wd: &str, full: &str, ev: &EvalCheck| {
        let mut bodies =
            wd_fast_bodies(has_pre_wd.then_some(no_wd), full, &ev.smt, ev.simple_smt.as_deref());
        if let Some(pre) = &fast_pre
            && let Some(step) = no_wd.strip_prefix(pre_block.as_str())
        {
            let goal = ev.simple_smt.as_ref().unwrap_or(&ev.smt);
            bodies.insert(0, format!("{pre}{step}(assert (not {goal}))\n"));
        }
        // A defined pre-state read establishes key presence. Dropping those
        // facts can leave Z3 searching for a quantified array model before
        // it sees an immediate contradiction. Try the complete evaluation
        // first, with the same short cap. Only UNSAT can discharge it here.
        if has_pre_wd
            && ev.reason == crate::encode::MAP_KEY_MISSING
            && let Some(limit) = &fast_limit
        {
            bodies.insert(0, format!("{limit}{full}(assert (not {}))\n", ev.smt));
        }
        bodies
    };
    for b in &enc.next_branches {
        let act_name = &enc.program.actions[b.action.index()].name;
        let writes = written_fields(&b.next, state_def_id, num_fields);
        let is_stutter = writes == Some(0);
        let branch_str = branch_smt(enc, b, true);
        let step_prefix = format!("{pre_block}{branch_str}");
        let relaxed_prefix = has_step_bounds.then(|| format!("{pre_block_relaxed}{branch_str}"));
        let step_prefix_with_wd = if has_pre_wd {
            format!("{pre_block_with_wd}{branch_str}")
        } else {
            step_prefix.clone()
        };

        if !b.choose_defined.is_empty() || !b.eval_checks.is_empty() {
            let mut eval_prefix_no_wd = pre_block.clone();
            let mut eval_prefix = Source::from(pre_block_with_wd.clone());
            for sk in &b.skolems {
                sk.declare(&mut eval_prefix_no_wd);
                sk.declare(&mut eval_prefix);
            }
            for ax in &b.axioms {
                writeln!(eval_prefix_no_wd, "(assert {ax})");
                writeln!(eval_prefix, "(assert {ax})");
            }
            if !b.choose_defined.is_empty() {
                let goal = crate::encode::smt_and(&b.choose_defined);
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(eval_prefix_no_wd.as_str()),
                    &eval_prefix,
                    &goal,
                    None,
                );
                let mut body = eval_prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} satisfies choose witness"),
                    action: Some(b.action),
                    target: "choose witness".to_owned(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: false,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &b.eval_checks {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                // Step queries consume the expanded successor under pre_block.
                // Proving exit only under wd(Ind) or wd(C) would leave other
                // admitted states free to produce a truncated counterexample.
                let (fast_bodies, mut body) = if ev.reason == crate::encode::TRAVERSAL_EXIT {
                    (Vec::new(), eval_prefix_no_wd.clone())
                } else {
                    (eval_bodies(&eval_prefix_no_wd, &eval_prefix, ev), eval_prefix.clone())
                };
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} evaluation well-defined: {}", ev.reason),
                    action: Some(b.action),
                    target: ev.reason.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: false,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
        }

        if enc.state_typeok {
            if !enc.state_field_typeoks.is_empty() {
                for &(fi, ref _fname, ref typeok_fn) in &enc.state_field_typeoks {
                    if is_stutter || writes.is_some_and(|w| (w & (1u64 << fi)) == 0) {
                        statically_proved += 1;
                        continue;
                    }
                    let goal =
                        format!("(assert (not ({typeok_fn} (T_{state_def_id}_f{fi} s_next))))\n");
                    tasks.push(VcTask {
                        kind: ObligationKind::StepType,
                        label: format!("{act_name} preserves State types"),
                        action: Some(b.action),
                        target: "State types".to_owned(),
                        fast_bodies: sequence_type_goal(enc, b, fi)
                            .or_else(|| set_map_type_goal(enc, fi))
                            .map(|goal| format!("{step_prefix}(assert (not {goal}))\n"))
                            .into_iter()
                            .collect(),
                        relaxed: type_pre.then(|| format!("{pre_core}{branch_str}{goal}")),
                        body: format!("{step_prefix}{goal}"),
                        has_pre: true,
                        has_post: true,
                        step_args: b.args.clone(),
                        uncertain_order: false,
                    });
                }
            } else if is_stutter {
                statically_proved += 1;
            } else {
                let mut body = Source::from(step_prefix.clone());
                writeln!(body, "(assert (not {}))", typeok_call("s_next"));
                tasks.push(VcTask {
                    kind: ObligationKind::StepType,
                    label: format!("{act_name} preserves State types"),
                    action: Some(b.action),
                    target: "State types".to_owned(),
                    fast_bodies: Vec::new(),
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
        }
        // Whether the branch leaves every field a predicate reads as it was, so that what holds
        // of the predicate at `s_cur` holds of it at `s_next`.
        let untouched = |reads: &Option<u64>| {
            is_stutter || matches!((writes, *reads), (Some(w), Some(r)) if (w & r) == 0)
        };
        let site = Site { subject: act_name, action: b.action, step_args: &b.args, has_pre: true };
        // The constraints evaluate on every successor, in the model or not.
        for (((c, reads), (sk, ax, _, post_choose, post_evals)), before) in enc
            .constraints
            .iter()
            .zip(&constraint_reads)
            .zip(&constraints_post)
            .zip(&before_constraint)
        {
            if untouched(reads) {
                statically_proved += post_evals.len() + usize::from(!post_choose.is_empty());
                continue;
            }
            let mut prefix = Source::from(format!("{step_prefix}{before}"));
            let mut wd_prefix = Source::from(format!("{step_prefix_with_wd}{before}"));
            declare(&mut prefix, sk, ax);
            declare(&mut wd_prefix, sk, ax);
            let evaluation = Evaluation { choose: post_choose, checks: post_evals };
            statically_proved += site.well_defined(
                &c.name,
                (has_pre_wd.then_some(prefix.as_str()), wd_prefix.as_str()),
                &evaluation,
                &ev_proved_total,
                &mut tasks,
            );
        }
        // A successor the constraints exclude satisfies the declared invariants (obligation 4).
        if let Some(step_out) = &step_out {
            for (inv, reads) in enc.invariants.iter().zip(&invariant_reads) {
                if untouched(reads) {
                    statically_proved += 1;
                    continue;
                }
                let (sk, ax, post_smt, post_choose, post_evals) = at_next(inv);
                let mut prefix = Source::from(format!("{step_prefix}{step_out}"));
                let mut wd_prefix = Source::from(format!("{step_prefix_with_wd}{step_out}"));
                declare(&mut prefix, &sk, &ax);
                declare(&mut wd_prefix, &sk, &ax);
                let evaluation = Evaluation { choose: &post_choose, checks: &post_evals };
                statically_proved += site.well_defined(
                    &inv.name,
                    (has_pre_wd.then_some(prefix.as_str()), wd_prefix.as_str()),
                    &evaluation,
                    &ev_proved_total,
                    &mut tasks,
                );
                let label = format!("{act_name} establishes {}{EXCLUDED_SUCCESSOR}", inv.name);
                let body = format!("{prefix}(assert (not {post_smt}))\n");
                tasks.push(site.task(
                    ObligationKind::StepInductive,
                    label,
                    &inv.name,
                    (Vec::new(), body),
                ));
            }
        }
        for (ind, reads) in enc.inductive.iter().zip(&ind_reads) {
            if untouched(reads) {
                statically_proved += 1;
                continue;
            }
            let (sk, ax, post_smt, post_choose, post_evals) = at_next(ind);
            let mut prefix = Source::from(format!("{step_prefix}{step_in}"));
            let mut wd_prefix = Source::from(format!("{step_prefix_with_wd}{step_in}"));
            // For alternating quantifiers, unrelated invariants can make
            // instantiation expensive. Try preservation from this conjunct
            // alone before the full query. Only UNSAT can discharge the goal.
            let mut relaxed = relaxed_prefix.clone().map(Source::from).or_else(|| {
                if enc.inductive.len() < 2
                    || !enc.abstract_sorts.is_empty()
                    || !ind.smt.contains("(forall ")
                    || !ind.smt.contains("(exists ")
                {
                    return None;
                }
                let mut isolated = pre_core.clone();
                declare(&mut isolated, &ind.skolems, &ind.axioms);
                writeln!(isolated, "(assert {})", ind.smt);
                isolated.push_str(&branch_str);
                Some(isolated)
            });
            for s in &sk {
                s.declare(&mut prefix);
                s.declare(&mut wd_prefix);
                if let Some(relaxed) = &mut relaxed {
                    s.declare(relaxed);
                }
            }
            for a in ax {
                writeln!(prefix, "(assert {a})");
                writeln!(wd_prefix, "(assert {a})");
                if let Some(relaxed) = &mut relaxed {
                    writeln!(relaxed, "(assert {a})");
                }
            }
            let relaxed = relaxed.map(|r| format!("{r}(assert (not {post_smt}))\n"));
            if !post_choose.is_empty() {
                let goal = crate::encode::smt_and(&post_choose);
                let fast_bodies =
                    wd_fast_bodies(has_pre_wd.then_some(prefix.as_str()), &wd_prefix, &goal, None);
                let mut body = wd_prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} / {} satisfies choose witness", ind.name),
                    action: Some(b.action),
                    target: ind.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &post_evals {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let mut fast_bodies = eval_bodies(&prefix, &wd_prefix, ev);
                // A negated existential (e.g. a disabled action) may imply
                // definedness by itself. Try the stronger, simplified check
                // for an arbitrary successor, omitting all step hypotheses.
                // No local choices need declaring. As with other fast bodies
                // only UNSAT proves anything, and SAT falls through.
                if sk.is_empty()
                    && !enc.has_abstract_model()
                    && ev.smt.contains("(not (exists ")
                    && let Some(simple) = ev.simple_smt.as_deref()
                {
                    fast_bodies.insert(
                        0,
                        format!(
                            "(declare-const s_next {})\n(assert (not {simple}))\n",
                            enc.state_sort
                        ),
                    );
                }
                let mut body = wd_prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{act_name} / {} evaluation well-defined: {}",
                        ind.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: ind.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
            let mut body = prefix;
            writeln!(body, "(assert (not {post_smt}))");
            tasks.push(VcTask {
                kind: ObligationKind::StepInductive,
                label: format!("{act_name} preserves {}", ind.name),
                action: Some(b.action),
                target: ind.name.clone(),
                fast_bodies: sequence_guard_query(enc, b, &post_smt, &sk)
                    .or_else(|| {
                        let pre = fast_pre.as_deref()?;
                        if enc.has_abstract_model() {
                            return None;
                        }
                        let goal = pointwise_preservation(ind, &post_smt)?;
                        Some(format!("{pre}{branch_str}(assert (not {goal}))\n"))
                    })
                    .into_iter()
                    .collect(),
                relaxed,
                body: body.into_string(),
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
        for sp in &enc.step_properties {
            if is_stutter {
                statically_proved += 1;
                continue;
            }
            let mut body = Source::from(step_prefix.clone());
            let mut relaxed = relaxed_prefix.clone().map(Source::from);
            for prefix in iter::once(&mut body).chain(&mut relaxed) {
                for sk in &sp.skolems {
                    sk.declare(prefix);
                }
                for a in &sp.axioms {
                    writeln!(prefix, "(assert {a})");
                }
                // Stuttering steps (`s_cur == s_next`) satisfy every step property `[][P]_vars`.
                writeln!(prefix, "(assert (not (= s_cur s_next)))");
            }
            // The property also holds of a step the constraints exclude (`SimOut`, for a
            // refinement's step simulation).
            if let Some(step_out) = &step_out {
                let label = format!("{act_name} satisfies {}{EXCLUDED_SUCCESSOR}", sp.name);
                let body = format!("{body}{step_out}(assert (not {}))\n", sp.smt);
                tasks.push(site.task(
                    ObligationKind::StepProperty,
                    label,
                    &sp.name,
                    (Vec::new(), body),
                ));
            }
            let relaxed = relaxed
                .map(|r| format!("{r}(assert (not {}))\n", sp.smt))
                .or_else(|| record_step_instance(enc, b, sp, &pre_core, &branch_str));
            body.push_str(step_in);
            writeln!(body, "(assert (not {}))", sp.smt);
            tasks.push(VcTask {
                kind: ObligationKind::StepProperty,
                label: format!("{act_name} satisfies {}", sp.name),
                action: Some(b.action),
                target: sp.name.clone(),
                fast_bodies: Vec::new(),
                relaxed,
                body: body.into_string(),
                has_pre: true,
                has_post: true,
                step_args: b.args.clone(),
                uncertain_order: false,
            });
        }
    }

    // 3. Implication: `Ind(s_cur) => Inv(s_cur)` for every invariant not already identical to Ind.
    let ind_from_invariants = enc.program.model.inductive.is_empty();
    for inv in &enc.invariants {
        if (ind_from_invariants
            && enc
                .program
                .model
                .invariants
                .iter()
                .any(|&fid| enc.program.fns[fid.index()].name == inv.name))
            || (inv.skolems.is_empty()
                && inv.axioms.is_empty()
                && enc.inductive.iter().any(|ind| {
                    ind.skolems.is_empty() && ind.axioms.is_empty() && ind.smt == inv.smt
                }))
        {
            statically_proved += 1;
            continue;
        }
        let mut body = pre_block.clone();
        for sk in &inv.skolems {
            sk.declare(&mut body);
        }
        for a in &inv.axioms {
            writeln!(body, "(assert {a})");
        }
        writeln!(body, "(assert (not {}))", inv.smt);
        tasks.push(VcTask {
            kind: ObligationKind::SafetyInvariant,
            label: format!("inductive implies {}", inv.name),
            action: None,
            target: inv.name.clone(),
            fast_bodies: Vec::new(),
            relaxed: None,
            body: body.into_string(),
            has_pre: true,
            has_post: false,
            step_args: Vec::new(),
            uncertain_order: false,
        });
    }

    // 4. Non-inductive predicate evaluation well-definedness:
    //    - `enc.inductive` well-definedness is proved inductively at initiation & consecution
    //      above (and assumed in `pre_block`, matching `spock check` where a state that errors
    //      evaluating an invariant cannot satisfy it).
    //    - Separate `invariants` are checked under `Ind(s_cur) /\ wd(Ind)(s_cur)` here.
    //    - `step_properties` are checked under each `next` branch.
    //    - `constraints` are checked at initiation and on every successor above, and assumed in
    //      `pre_block` like `enc.inductive`; `step_constraints` are checked under each branch,
    //      where the state constraints and the step constraints before them hold.
    for (idx, inv) in enc.invariants.iter().enumerate() {
        let already_in_inductive =
            enc.program.model.invariants.get(idx).is_some_and(|fid| {
                ind_from_invariants || enc.program.model.inductive.contains(fid)
            });
        if (inv.eval_checks.is_empty() && inv.choose_defined.is_empty()) || already_in_inductive {
            continue;
        }
        let mut prefix_no_wd = pre_block.clone();
        let mut prefix = Source::from(pre_block_with_wd.clone());
        for sk in &inv.skolems {
            sk.declare(&mut prefix_no_wd);
            sk.declare(&mut prefix);
        }
        for a in &inv.axioms {
            writeln!(prefix_no_wd, "(assert {a})");
            writeln!(prefix, "(assert {a})");
        }
        if !inv.choose_defined.is_empty() {
            let goal = crate::encode::smt_and(&inv.choose_defined);
            let fast_bodies =
                wd_fast_bodies(has_pre_wd.then_some(prefix_no_wd.as_str()), &prefix, &goal, None);
            let mut body = prefix.clone();
            writeln!(body, "(assert (not {goal}))");
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{} satisfies choose witness", inv.name),
                action: None,
                target: inv.name.clone(),
                fast_bodies,
                relaxed: None,
                body: body.into_string(),
                has_pre: true,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: false,
            });
        }
        for ev in &inv.eval_checks {
            if ev_proved_total(ev) {
                statically_proved += 1;
                continue;
            }
            let fast_bodies = eval_bodies(&prefix_no_wd, &prefix, ev);
            let mut body = prefix.clone();
            writeln!(body, "(assert (not {}))", ev.smt);
            tasks.push(VcTask {
                kind: ObligationKind::WellDefined,
                label: format!("{} evaluation well-defined: {}", inv.name, ev.reason),
                action: None,
                target: inv.name.clone(),
                fast_bodies,
                relaxed: None,
                body: body.into_string(),
                has_pre: true,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: ev.uncertain_order,
            });
        }
    }
    for sp in &enc.step_properties {
        if sp.eval_checks.is_empty() && sp.choose_defined.is_empty() {
            continue;
        }
        for b in &enc.next_branches {
            let act_name = &enc.program.actions[b.action.index()].name;
            let branch_str = branch_smt(enc, b, true);
            let mut prefix_no_wd = Source::from(format!("{pre_block}{branch_str}"));
            let mut prefix = Source::from(format!("{pre_block_with_wd}{branch_str}"));
            for sk in &sp.skolems {
                sk.declare(&mut prefix_no_wd);
                sk.declare(&mut prefix);
            }
            for a in &sp.axioms {
                writeln!(prefix_no_wd, "(assert {a})");
                writeln!(prefix, "(assert {a})");
            }
            writeln!(prefix_no_wd, "(assert (not (= s_cur s_next)))");
            writeln!(prefix, "(assert (not (= s_cur s_next)))");
            if !sp.choose_defined.is_empty() {
                let goal = crate::encode::smt_and(&sp.choose_defined);
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix,
                    &goal,
                    None,
                );
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} / {} satisfies choose witness", sp.name),
                    action: Some(b.action),
                    target: sp.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &sp.eval_checks {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = eval_bodies(&prefix_no_wd, &prefix, ev);
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{act_name} / {} evaluation well-defined: {}",
                        sp.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: sp.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
        }
    }
    for (sc, before) in enc.step_constraints.iter().zip(&before_step_constraint) {
        if sc.eval_checks.is_empty() && sc.choose_defined.is_empty() {
            continue;
        }
        for b in &enc.next_branches {
            let act_name = &enc.program.actions[b.action.index()].name;
            let branch_str = branch_smt(enc, b, true);
            let mut prefix_no_wd = Source::from(format!("{pre_block}{branch_str}{before}"));
            let mut prefix = Source::from(format!("{pre_block_with_wd}{branch_str}{before}"));
            for sk in &sc.skolems {
                sk.declare(&mut prefix_no_wd);
                sk.declare(&mut prefix);
            }
            for a in &sc.axioms {
                writeln!(prefix_no_wd, "(assert {a})");
                writeln!(prefix, "(assert {a})");
            }
            if !sc.choose_defined.is_empty() {
                let goal = crate::encode::smt_and(&sc.choose_defined);
                let fast_bodies = wd_fast_bodies(
                    has_pre_wd.then_some(prefix_no_wd.as_str()),
                    &prefix,
                    &goal,
                    None,
                );
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {goal}))");
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!("{act_name} / {} satisfies choose witness", sc.name),
                    action: Some(b.action),
                    target: sc.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: false,
                });
            }
            for ev in &sc.eval_checks {
                if ev_proved_total(ev) {
                    statically_proved += 1;
                    continue;
                }
                let fast_bodies = eval_bodies(&prefix_no_wd, &prefix, ev);
                let mut body = prefix.clone();
                writeln!(body, "(assert (not {}))", ev.smt);
                tasks.push(VcTask {
                    kind: ObligationKind::WellDefined,
                    label: format!(
                        "{act_name} / {} evaluation well-defined: {}",
                        sc.name, ev.reason
                    ),
                    action: Some(b.action),
                    target: sc.name.clone(),
                    fast_bodies,
                    relaxed: None,
                    body: body.into_string(),
                    has_pre: true,
                    has_post: true,
                    step_args: b.args.clone(),
                    uncertain_order: ev.uncertain_order,
                });
            }
        }
    }

    // 5. The obligations of `rankings` (F0017 §7).
    let live = liveness::Hypotheses {
        enc,
        pre: pre_block.as_str(),
        pre_wd: &pre_block_with_wd,
        has_pre_wd,
        step_in,
        discharged: &ev_proved_total,
    };
    statically_proved += live.required(&mut tasks);
    let required = tasks.len();
    live.agree(&mut tasks);

    Plan { tasks, statically_proved, required }
}

/// A sufficient type check for sequence constructors. A slice of a typed
/// sequence is typed, as is a choice between two typed sequences. The converse
/// need not hold (e.g. a slice can drop an out-of-range element). Only unsat
/// can discharge the original goal, which we keep for every other answer.
fn sequence_type_goal(enc: &Encoded<'_>, branch: &Branch, field: usize) -> Option<String> {
    let ty = enc.program.state_fields().get(field)?.ty;
    let spock_ir::Type::Seq(elem) = enc.program.tys[ty.index()] else { return None };
    let term = branch.next_fields.as_ref()?.get(field)?;

    // Keep the exact source slices, including quoting and escaping of literals.
    fn args<'a>(term: &'a str, op: &str) -> Option<Vec<&'a str>> {
        let (head, mut rest) = term.strip_prefix('(')?.strip_suffix(')')?.split_once(' ')?;
        if head != op {
            return None;
        }
        let mut args = Vec::new();
        while !rest.is_empty() {
            let (_, tail) = parse_one(rest).ok()?;
            args.push(rest.get(..rest.len() - tail.len())?);
            rest = tail.trim_start();
        }
        Some(args)
    }

    // Action-local lets are guarded equalities. Follow one level of
    // unconditional equality so a local denoting an append is checked
    // compositionally too. Never look inside a disjunction or implication.
    let guards = args(&branch.guard, "and").unwrap_or_else(|| vec![branch.guard.as_str()]);
    let mut pending = vec![(term.as_str(), true)];
    let mut goals = Vec::new();
    while let Some((s, follow)) = pending.pop() {
        if follow
            && !s.starts_with('(')
            && let Some(rhs) = guards.iter().find_map(|guard| {
                let eq = args(guard, "=")?;
                let [lhs, rhs] = eq.as_slice() else { return None };
                (*lhs == s).then_some(*rhs)
            })
        {
            pending.push((rhs, false));
        } else if let Some([value]) = args(s, "seq.unit").as_deref() {
            goals.push(format!("(typeok_{} {value})", elem.0));
        } else if let Some([source, _, _]) = args(s, "seq.extract").as_deref() {
            pending.push((*source, follow));
        } else if let Some(parts) = args(s, "seq.++")
            && parts.len() >= 2
        {
            pending.extend(parts.into_iter().map(|part| (part, follow)));
        } else if let Some([_, yes, no]) = args(s, "ite").as_deref() {
            pending.extend([(*yes, follow), (*no, follow)]);
        } else if s == term {
            return None;
        } else {
            goals.push(format!("(typeok_{} {s})", ty.0));
        }
    }
    goals.sort_unstable();
    goals.dedup();
    Some(crate::encode::smt_and(&goals))
}

fn state_field_count(program: &Program) -> usize {
    match &program.types[program.state.index()].kind {
        spock_ir::TypeDefKind::Struct(fields) => fields.len(),
        _ => 0,
    }
}

/// Returns the exact bitmask of `State` fields modified by `next_expr` (relative to `s_cur`),
/// or `None` if the write set cannot be determined statically (conservative: all fields).
fn written_fields(next_expr: &str, state_def_id: usize, num_fields: usize) -> Option<u64> {
    if num_fields > 64 {
        return None;
    }
    let (sexp, rest) = parse_one(next_expr).ok()?;
    if !rest.trim().is_empty() {
        return None;
    }
    if sexp.as_atom() == Some("s_cur") {
        return Some(0);
    }
    let items = sexp.as_list()?;
    let ctor = format!("mk_T_{state_def_id}");
    if items.first().and_then(Sexp::as_atom) != Some(ctor.as_str()) || items.len() != num_fields + 1
    {
        return None;
    }
    let mut mask = 0u64;
    for (i, arg) in items[1..].iter().enumerate() {
        let accessor = format!("T_{state_def_id}_f{i}");
        let unchanged = matches!(
            arg.as_list(),
            Some([Sexp::Atom(f), Sexp::Atom(s)]) if f == &accessor && s == "s_cur"
        );
        if !unchanged {
            mask |= 1u64 << i;
        }
    }
    Some(mask)
}

/// Returns the exact bitmask of `State` fields read by `pred` (over `s_cur`), or `None` if
/// `pred` uses `s_cur` directly (e.g. passed to a helper function) or introduces skolems.
fn read_fields(pred: &NamedPred, state_def_id: usize, num_fields: usize) -> Option<u64> {
    if num_fields > 64 || !pred.skolems.is_empty() {
        return None;
    }
    let prefix = format!("T_{state_def_id}_f");
    let mut mask = 0u64;
    for expr in std::iter::once(&pred.smt)
        .chain(pred.axioms.iter())
        .chain(pred.choose_defined.iter())
        .chain(pred.eval_checks.iter().map(|ev| &ev.smt))
    {
        let (sexp, rest) = parse_one(expr).ok()?;
        if !rest.trim().is_empty() {
            return None;
        }
        if !collect_reads(&sexp, &prefix, num_fields, &mut mask) {
            return None;
        }
    }
    Some(mask)
}

fn collect_reads(sexp: &Sexp, prefix: &str, num_fields: usize, mask: &mut u64) -> bool {
    match sexp {
        Sexp::Atom(s) => s != "s_cur",
        Sexp::List(items) => {
            if let [Sexp::Atom(f), Sexp::Atom(arg)] = items.as_slice()
                && arg == "s_cur"
                && let Some(idx_str) = f.strip_prefix(prefix)
                && let Ok(idx) = idx_str.parse::<usize>()
                && idx < num_fields
            {
                *mask |= 1u64 << idx;
                return true;
            }
            items.iter().all(|child| collect_reads(child, prefix, num_fields, mask))
        }
    }
}

/// A step can check a property of a candidate sequence before storing
/// it. Try proving the postcondition from that guard and the exact state
/// update alone. Dropping the computation of the candidate leaves it
/// arbitrary. Only UNSAT transfers, via the usual fast-body path.
fn sequence_guard_query(
    enc: &Encoded<'_>,
    b: &Branch,
    goal: &str,
    post: &[Skolem],
) -> Option<String> {
    let guard = b.sequence_guard.as_ref()?;
    if enc.has_abstract_model() || !goal.starts_with("(let ") {
        return None;
    }
    let mut out = Source::default();
    writeln!(out, "(declare-const s_cur {})", enc.state_sort);
    for sk in b.skolems.iter().chain(post) {
        sk.declare(&mut out);
    }
    writeln!(out, "(assert {guard})");
    writeln!(out, "(declare-const s_next {})", enc.state_sort);
    writeln!(out, "(assert {})", enc.branch_state_eq("s_next", &b.next, b.next_fields.as_deref()));
    writeln!(out, "(assert (not {goal}))");
    Some(out.into_string())
}

fn branch_smt(enc: &Encoded<'_>, b: &Branch, _has_pre: bool) -> String {
    let mut out = Source::default();
    for sk in &b.skolems {
        sk.declare(&mut out);
    }
    for ax in &b.axioms {
        writeln!(out, "(assert {ax})");
    }
    if b.guard != "true" {
        writeln!(out, "(assert {})", b.guard);
    }
    writeln!(out, "(declare-const s_next {})", enc.state_sort);
    writeln!(out, "(assert {})", enc.branch_state_eq("s_next", &b.next, b.next_fields.as_deref()));
    out.into_string()
}

// The encoder writes Seq sorts and seq.* applications even when no
// membership expression qualifies for the optional native-search rewrite.
// Include the definitions and the actual assumptions of this query.
fn uses_sequences(preamble: &str, assumptions: &str, body: &str) -> bool {
    [preamble, assumptions, body].iter().any(|s| s.contains("(Seq ") || s.contains("seq."))
}

fn try_witness_early(enc: &Encoded<'_>, assumptions: &str, task: &VcTask) -> bool {
    !task.traversal_exit() && !uses_sequences(&enc.preamble, assumptions, &task.body)
}

/// For small integer relations the full array search can run through
/// every restart before a sparse state witnesses a violation. Try that
/// state first, keeping all original assertions. A sample cannot prove
/// anything or populate the proof cache. Keep sequence search on its
/// normal path so its model checks still apply.
fn sparse_counterexample(
    enc: &Encoded<'_>,
    assumptions: &str,
    task: &VcTask,
    options: &ProveOptions,
    scope: &ObligationScope,
) -> Option<VcResult> {
    if !task.has_pre
        || options.solver != Solver::Z3
        || enc.has_abstract_model()
        || !try_witness_early(enc, assumptions, task)
    {
        return None;
    }
    let extra = sparse_relations(enc, task)?;
    let mut trial = Session::start(options.solver, options.timeout, options.dump_smt).ok()?;
    let limit = sample_timeout(options);
    trial.send(&format!("(set-option :timeout {})\n", limit.as_millis())).ok()?;
    trial.send(&enc.preamble).ok()?;
    trial.send(assumptions).ok()?;
    trial.send(&task.body).ok()?;
    trial.send(&extra).ok()?;
    let answer = trial.check_sat();
    if !matches!(answer, Ok(CheckSat::Sat)) {
        return None;
    }
    let checked = crosscheck_abstract_unsat(enc, &mut trial, assumptions, &task.body, answer, true);
    Some(finish_task(enc, &mut trial, task, checked, scope))
}

fn sample_timeout(options: &ProveOptions) -> Duration {
    if options.timeout.is_zero() {
        Duration::from_secs(1)
    } else {
        options.timeout.clamp(Duration::from_millis(1), Duration::from_secs(1))
    }
}

fn run_task_fresh(
    enc: &Encoded<'_>,
    assumptions: &str,
    task: &VcTask,
    options: &ProveOptions,
    scope: &ObligationScope,
) -> VcResult {
    if let Some(result) = sparse_counterexample(enc, assumptions, task, options, scope) {
        return result;
    }
    let mut session = match Session::start(options.solver, options.timeout, options.dump_smt) {
        Ok(s) => s,
        Err(e) => return VcResult::Error(e),
    };
    for fast_body in &task.fast_bodies {
        let sat = session
            .send(&enc.preamble)
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(fast_body))
            .and_then(|()| session.check_sat());
        if let Ok((CheckSat::Unsat, _)) =
            crosscheck_abstract_unsat(enc, &mut session, assumptions, fast_body, sat, false)
        {
            return VcResult::Proved(ProofSource::Solver);
        }
        if session.reset().is_err() {
            session = match Session::start(options.solver, options.timeout, options.dump_smt) {
                Ok(s) => s,
                Err(e) => return VcResult::Error(e),
            };
        }
    }
    let (sat, body) = check_restarting(enc, &mut session, assumptions, task, options);
    let sat = crosscheck_abstract_unsat(
        enc,
        &mut session,
        assumptions,
        body,
        sat,
        task.has_pre || task.has_post,
    );
    finish_task(enc, &mut session, task, sat, scope)
}

fn run_task_pooled(
    enc: &Encoded<'_>,
    assumptions: &str,
    cache: Option<&VcCache>,
    slot: &mut Option<Session>,
    task: &VcTask,
    options: &ProveOptions,
    scope: &ObligationScope,
) -> VcResult {
    let fast_keys: Vec<_> =
        cache.map(|c| task.fast_bodies.iter().map(|fb| c.key(fb)).collect()).unwrap_or_default();
    let body_key = cache.map(|c| c.key(&task.body));
    if let Some(c) = cache
        && (fast_keys.iter().any(|&k| c.is_proved(k)) || body_key.is_some_and(|k| c.is_proved(k)))
    {
        return VcResult::Proved(ProofSource::Cache);
    }
    if let Some(result) = sparse_counterexample(enc, assumptions, task, options, scope) {
        return result;
    }
    // Reuse one warm solver process per worker thread, resetting via `(reset)` before each VC
    // rather than `(push 1)`/`(pop 1)` so Z3 runs full non-incremental tactics and avoids its
    // incremental `(push 1)` soundness bug.
    if slot.is_none() {
        match Session::start(options.solver, options.timeout, false) {
            Ok(s) => *slot = Some(s),
            Err(e) => return VcResult::Error(e),
        }
    }
    let session = slot.as_mut().expect("session initialized");
    for (i, fast_body) in task.fast_bodies.iter().enumerate() {
        let fast_query = session
            .reset()
            .and_then(|()| session.send(&enc.preamble))
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(fast_body))
            .and_then(|()| session.check_sat());
        if let Ok((CheckSat::Unsat, _)) =
            crosscheck_abstract_unsat(enc, session, assumptions, fast_body, fast_query, false)
        {
            if let (Some(c), Some(&k)) = (cache, fast_keys.get(i)) {
                c.record_proved(k);
            }
            return VcResult::Proved(ProofSource::Solver);
        }
    }
    let (query, body) = check_restarting(enc, session, assumptions, task, options);
    let query = crosscheck_abstract_unsat(
        enc,
        session,
        assumptions,
        body,
        query,
        task.has_pre || task.has_post,
    );
    let res = finish_task(enc, session, task, query, scope);
    if matches!(res, VcResult::Proved(_))
        && let (Some(c), Some(k)) = (cache, body_key)
    {
        c.record_proved(k);
    }
    // Drop the worker on solver error so the next task on this thread gets a fresh process.
    if matches!(res, VcResult::Error(_)) {
        *slot = None;
    }
    res
}

/// The slices an obligation's query first runs for, each under its own solver seed, the first
/// under the solver's default. z3's time on one query is heavy-tailed in the seed: a refinement
/// VC of ewd998 at N = 6 took from 0.2 s to over 15 s across ten seeds (F0017 M1c), so a short
/// run under another seed usually answers before a long run under the first.
const RESTART_SLICES: [Duration; 3] =
    [Duration::from_secs(1), Duration::from_secs(1), Duration::from_secs(2)];

/// Answers an obligation's query, and names the body the answer is of. The runs, in order: the
/// task's `relaxed` body for the first slice, where `unsat` is the answer; `body` under other
/// seeds ([`RESTART_SLICES`]), where `sat` or `unsat` is; `body` for the whole timeout under the
/// default seed, the query as it was always put. So the earlier runs change an answer only from
/// `unknown` to one they decide. Slices over a quarter of the timeout are not run, nor any
/// under a solver other than z3. An undecided integer sequence search can also
/// try the equivalent native encoding once, for at most one second.
/// After an unknown on the first complete query, a restricted pre-state
/// can supply a counterexample before spending the remaining slices.
fn check_restarting<'t>(
    enc: &Encoded<'_>,
    session: &mut Session,
    assumptions: &str,
    task: &'t VcTask,
    options: &ProveOptions,
) -> (Result<CheckSat, String>, &'t str) {
    let put = |session: &mut Session, setup: &str, body: &str, preamble: &str| {
        session
            .reset()
            .and_then(|()| session.send(setup))
            .and_then(|()| session.send(preamble))
            .and_then(|()| session.send(assumptions))
            .and_then(|()| session.send(body))
            .and_then(|()| session.check_sat())
    };
    let slice = |seed: usize, slice: Duration| {
        format!(
            "(set-option :timeout {})\n(set-option :smt.random_seed {seed})\n\
             (set-option :sat.random_seed {seed})\n",
            slice.as_millis()
        )
    };
    let slices = RESTART_SLICES
        .iter()
        .filter(|s| options.solver == Solver::Z3 && s.saturating_mul(4) <= options.timeout);
    if let (Some(relaxed), Some(&first)) = (&task.relaxed, slices.clone().next())
        && let Ok(CheckSat::Unsat) = put(session, &slice(0, first), relaxed, &enc.preamble)
    {
        return (Ok(CheckSat::Unsat), relaxed);
    }
    // Quantified indexing and native sequence membership are equivalent, but
    // Z3 can decide different queries in the two theories. Retry just the first
    // undecided full obligation, leaving the ordinary restarts in place.
    let search = enc.search_preamble.as_deref().filter(|_| {
        options.solver == Solver::Z3
            && enc.abstract_sorts.is_empty()
            && task.body.contains("(spock_has_int ")
    });
    let budget = sample_timeout(options);
    let mut disputed = false;
    let mut checked = |session: &mut Session, setup: &str, body: &str, preamble: &str| {
        let result = put(session, setup, body, preamble);
        if matches!(result, Ok(CheckSat::Sat)) {
            let answer = confirm_sat(session, preamble, assumptions, body);
            if answer == CheckSat::Sat {
                return Ok(answer);
            }
            // A model may give a sequence whose actual length contradicts
            // the guard. Try a fixed initial value as a concrete pre-state
            // once. This only adds an equality to the full step query.
            let first_rejection = !disputed;
            disputed = true;
            if first_rejection
                && task.kind == ObligationKind::StepInductive
                && task.has_pre
                && !enc.has_abstract_model()
                && let Some(init) = enc.init_branches.iter().find(|b| b.skolems.is_empty())
                && let Ok(mut trial) =
                    Session::start(options.solver, options.timeout, options.dump_smt)
            {
                let query = format!("{}(assert (= s_cur {}))\n", task.body, init.next);
                let pre = search.unwrap_or(preamble);
                if let Ok(CheckSat::Sat) = put(&mut trial, &slice(0, budget), &query, pre)
                    && confirm_sat(&mut trial, pre, assumptions, &query) == CheckSat::Sat
                {
                    *session = trial;
                    return Ok(CheckSat::Sat);
                }
            }
            return Ok(answer);
        }
        // A conflicting answer after a rejected witness cannot establish a proof.
        if disputed && matches!(result, Ok(CheckSat::Unsat)) {
            return Ok(CheckSat::Unknown("conflicting sequence search answers".into()));
        }
        result
    };
    let mut native = search;
    let mut full = |session: &mut Session, setup: &str| {
        let result = checked(session, setup, &task.body, &enc.preamble);
        if matches!(result, Ok(CheckSat::Unknown(_)))
            && let Some(alt) = native.take()
        {
            // A quantified goal can stay unevaluated even in a SAT model.
            // Try a fresh witness in a separate session. Only validated SAT
            // transfers. Keep the ordinary native retry on any other result.
            if !enc.has_abstract_model()
                && let Some(queries) = indexed_violation(task)
                && let Ok(mut trial) =
                    Session::start(options.solver, options.timeout, options.dump_smt)
            {
                for query in queries {
                    match checked(&mut trial, &slice(0, budget), &query, alt) {
                        Ok(CheckSat::Sat) => {
                            *session = trial;
                            return Ok(CheckSat::Sat);
                        }
                        Ok(CheckSat::Unknown(_)) => {}
                        Ok(CheckSat::Unsat) | Err(_) => break,
                    }
                }
            }
            return checked(session, &slice(0, budget), &task.body, alt);
        }
        result
    };
    // Give the complete obligation one slice before trying a restricted
    // counterexample. Only SAT transfers. Each trial uses a separate session
    // so an inconclusive sample cannot affect the remaining full queries.
    let witness = || {
        if !task.has_pre || options.solver != Solver::Z3 || enc.has_abstract_model() {
            return None;
        }
        let restrict = |extra: String| format!("{}{extra}", task.body);
        let mut samples = Vec::new();
        if task.kind == ObligationKind::StepInductive {
            if let Some((short, idle)) = short_queue_witnesses(enc, &task.body) {
                samples.extend([Some(short), idle]);
            }
            if let Some((query, pins)) = uniform_record_witness(enc, &task.body) {
                let fixed = (!pins.is_empty()).then(|| format!("{query}{pins}"));
                samples.extend([Some(query), fixed]);
            }
        }
        if matches!(
            task.kind,
            ObligationKind::StepInductive | ObligationKind::StepType | ObligationKind::WellDefined
        ) {
            samples.push(uniform_queue_maps(enc, task.kind).map(restrict));
        }
        if task.kind == ObligationKind::StepInductive {
            samples.push(empty_inner_maps(enc).map(restrict));
            samples.push(single_pair_state(enc).map(restrict));
        }
        if !try_witness_early(enc, assumptions, task) {
            samples.push(sparse_relations(enc, task).map(restrict));
        }
        for query in samples.into_iter().flatten() {
            if let Ok(mut trial) = Session::start(options.solver, options.timeout, options.dump_smt)
                && let Ok(CheckSat::Sat) = put(&mut trial, &slice(0, budget), &query, &enc.preamble)
                && confirm_sat(&mut trial, &enc.preamble, assumptions, &query) == CheckSat::Sat
            {
                return Some(trial);
            }
        }
        None
    };

    let mut sampled = false;
    for (seed, &s) in slices.enumerate() {
        match full(session, &slice(seed, s)) {
            Ok(CheckSat::Unknown(_)) => {}
            answer => return (answer, &task.body),
        }
        if seed == 0 && try_witness_early(enc, assumptions, task) {
            sampled = true;
            if let Some(trial) = witness() {
                *session = trial;
                return (Ok(CheckSat::Sat), &task.body);
            }
        }
    }
    let started = Instant::now();
    let result = full(session, "");
    // Short budgets skip the restart slices. When Z3 gives up on quantifiers
    // early, use the remaining time for the first alternate seed on the full
    // evaluation query. Keep the original unknown unless we find a witness.
    if !sampled
        && task.kind == ObligationKind::WellDefined
        && try_witness_early(enc, assumptions, task)
        && options.solver == Solver::Z3
        && !enc.has_abstract_model()
        && matches!(&result, Ok(CheckSat::Unknown(reason)) if reason.contains("incomplete quantifiers"))
        && let Ok(mut trial) = Session::start(options.solver, options.timeout, options.dump_smt)
        && let Some(left) = options.timeout.checked_sub(started.elapsed())
        && left.as_millis() > 0
        && let Ok(CheckSat::Sat) =
            put(&mut trial, &slice(1, left.min(budget)), &task.body, &enc.preamble)
    {
        *session = trial;
        return (Ok(CheckSat::Sat), &task.body);
    }
    // Short budgets have no slices. Keep the late trial for them, traversal
    // exits and sequence searches that go through the native retry.
    if !sampled
        && matches!(result, Ok(CheckSat::Unknown(_)))
        && let Some(trial) = witness()
    {
        *session = trial;
        return (Ok(CheckSat::Sat), &task.body);
    }
    // A failed induction step may need only a short input. Keep the full
    // obligation and try a bounded pre-state separately. Only a model of
    // that stronger query transfers. Never use its UNSAT to prove a step.
    if matches!(result, Ok(CheckSat::Unknown(_)))
        && task.kind == ObligationKind::StepInductive
        && task.has_pre
        && !enc.has_abstract_model()
        && let Some(alt) = search
        && let Some(extra) = short_search_inputs(enc)
        && let Ok(mut trial) = Session::start(options.solver, options.timeout, options.dump_smt)
    {
        let query = format!("{}{extra}", task.body);
        if let Ok(CheckSat::Sat) = put(&mut trial, &slice(0, budget), &query, alt)
            && confirm_sat(&mut trial, alt, assumptions, &query) == CheckSat::Sat
        {
            *session = trial;
            return (Ok(CheckSat::Sat), &task.body);
        }
    }
    // Only a validated SAT can transfer from the restricted query.
    if matches!(result, Ok(CheckSat::Unknown(_)))
        && let Some(alt) = search
        && let Some(queries) = sequence_product_samples(enc, task)
    {
        for body in queries {
            if let Ok(mut trial) = Session::start(options.solver, options.timeout, options.dump_smt)
                && let Ok(CheckSat::Sat) = put(&mut trial, &slice(0, budget), &body, alt)
                && confirm_sat(&mut trial, alt, assumptions, &body) == CheckSat::Sat
            {
                *session = trial;
                return (Ok(CheckSat::Sat), &task.body);
            }
        }
    }
    (result, &task.body)
}

/// A Z3 sequence model can violate a premise or the negated goal.
/// Check the exact query that produced it, including any restrictions.
fn confirm_sat(session: &mut Session, preamble: &str, assumptions: &str, body: &str) -> CheckSat {
    if session.solver() == Solver::Z3
        && uses_sequences(preamble, assumptions, body)
        && !model_confirms(session, preamble, assumptions, body)
    {
        CheckSat::Unknown("sequence search witness did not validate".into())
    } else {
        CheckSat::Sat
    }
}

fn checked_sat(
    session: &mut Session,
    preamble: &str,
    assumptions: &str,
    body: &str,
) -> Result<CheckSat, String> {
    match session.check_sat()? {
        CheckSat::Sat => Ok(confirm_sat(session, preamble, assumptions, body)),
        answer => Ok(answer),
    }
}

fn model_confirms(session: &mut Session, preamble: &str, assumptions: &str, body: &str) -> bool {
    // The emitter writes one assertion per line, interspersed with declarations.
    // Keep the original spelling of quoted terms. Reject ambiguous boundaries
    // rather than silently omitting a constraint from the model check.
    let mut claim = String::from("(and");
    for line in [preamble, assumptions, body].into_iter().flat_map(str::lines) {
        let line = line.trim();
        if !line.contains("assert") {
            continue;
        }
        let Ok((Sexp::List(command), rest)) = crate::sexp::parse_one(line) else {
            return false;
        };
        if !rest.is_empty() {
            return false;
        }
        let Some(name) = command.first().and_then(Sexp::as_atom) else { return false };
        if !name.starts_with("assert") {
            continue;
        }
        if command.len() != 2 {
            return false;
        }
        let Some(term) = line.strip_prefix("(assert ").and_then(|s| s.strip_suffix(')')) else {
            return false;
        };
        claim.push(' ');
        claim.push_str(term);
    }
    claim.push(')');
    let Ok(value) = session.model_value(claim) else { return false };
    if value == "true" {
        return true;
    }
    // Z3 may reduce the whole conjunction to a closed formula with
    // quantifiers (e.g. a map type check over a finite datatype). Require
    // that value to hold independently. In particular, do not assert the
    // original query or any model equalities that could be inconsistent.
    // Keep compressed powers on the literal-true path. Replaying a
    // solver-specific repetition may expand an unbounded sequence.
    if value.contains("(seq.power ") || (!value.contains("(forall ") && !value.contains("(exists "))
    {
        return false;
    }
    let Ok(mut check) = session.validation_session() else { return false };
    for line in preamble.lines().map(str::trim) {
        if (line.starts_with("(declare-datatypes ") || line.starts_with("(declare-sort "))
            && (!matches!(parse_one(line), Ok((_, ""))) || check.send(line).is_err())
        {
            return false;
        }
    }
    matches!(
        check.send(&format!("(assert (not {value}))\n")).and_then(|()| check.check_sat()),
        Ok(CheckSat::Unsat)
    )
}

/// A counterexample to a universal can name the violating integer. Keep
/// every guard in the body. Only descend through positive positions in
/// the goal, so falsifying the instance implies falsifying the goal.
fn indexed_violation(task: &VcTask) -> Option<[String; 2]> {
    use crate::decode::format_sexp;
    use Sexp::{Atom, List};

    const INDEX: &str = "spock_counterexample_index";
    fn instantiate(term: &mut Sexp) -> bool {
        let List(parts) = term else { return false };
        match parts.as_mut_slice() {
            [Atom(op), args @ ..] if op == "and" || op == "or" => args.iter_mut().any(instantiate),
            [Atom(op), List(vars), _] if op == "forall" => {
                let [List(var)] = vars.as_mut_slice() else { return false };
                let [Atom(_), Atom(sort)] = var.as_mut_slice() else { return false };
                if sort != "Int" {
                    return false;
                }
                *op = "let".into();
                *sort = INDEX.into();
                true
            }
            _ => false,
        }
    }

    if task.kind != ObligationKind::StepInductive || task.body.contains(INDEX) {
        return None;
    }
    let (prefix, last) = task.body.strip_suffix('\n')?.rsplit_once('\n')?;
    let goal = last.strip_prefix("(assert (not ")?.strip_suffix("))")?;
    if !goal.contains("(forall ") {
        return None;
    }
    // Quoted symbols can lose their spelling in the response parser.
    let (mut term, rest) = parse_one(goal).ok()?;
    if !rest.is_empty() || format_sexp(&term) != goal || !instantiate(&mut term) {
        return None;
    }
    let query =
        format!("{prefix}\n(declare-const {INDEX} Int)\n(assert (not {}))\n", format_sexp(&term));
    // If Z3 cannot validate the unconstrained index, try the first
    // position of a sequence. The domain guard still decides whether
    // zero is eligible. This restriction cannot discharge the goal.
    let first = format!("{query}(assert (= {INDEX} 0))\n");
    Some([query, first])
}

/// The final assertion of an action evaluation check is the negated
/// definedness goal. Sample the largest signed length so even a small
/// factor can overflow. This is never a proof bound. The decoder can
/// omit a pre-state if Z3 represents a huge sequence with seq.power.
fn sequence_product_samples(
    enc: &Encoded<'_>,
    task: &VcTask,
) -> Option<impl Iterator<Item = String>> {
    use spock_ir::{ExprKind, Type, TypeDefKind};

    if task.kind != ObligationKind::WellDefined
        || task.target != crate::encode::INT_OVERFLOW
        || !task.has_pre
        || task.has_post
        || enc.has_abstract_model()
    {
        return None;
    }
    let goal = task.body.lines().next_back()?.strip_prefix("(assert ")?.strip_suffix(')')?;
    if !goal.contains("(* ")
        || !goal.contains("(seq.len ")
        || goal.contains("(forall ")
        || goal.contains("(exists ")
    {
        return None;
    }
    let (_, rest) = parse_one(goal).ok()?;
    if !rest.is_empty() {
        return None;
    }
    let p = enc.program;
    let TypeDefKind::Struct(fields) = &p.types[p.state.index()].kind else { return None };
    let mut sample = Vec::new();
    let mut sequences = Vec::new();
    for (i, field) in fields.iter().enumerate() {
        if let Type::Seq(elem) = p.tys[field.ty.index()]
            && matches!(p.tys[elem.index()], Type::Int)
        {
            let term = format!("(T_{}_f{i} s_cur)", p.state.0);
            let len = format!("(seq.len {term})");
            if goal.contains(&len) {
                sample.push(format!("(= {len} {})", i64::MAX));
                sequences.push(term);
            }
        }
    }
    if sequences.is_empty() {
        return None;
    }

    // Membership of a literal in a compressed repetition can stay
    // unevaluated. Give the solver a chance to exhibit every queried
    // literal directly, leaving their positions and all other entries free.
    let mut keys = std::collections::BTreeSet::new();
    for function in &p.fns {
        function.body.visit(&mut |expr| {
            if let ExprKind::Call(_, args) = &expr.kind
                && matches!(p.tys[expr.ty.index()], Type::Bool)
                && args.iter().any(|a| matches!(p.tys[a.ty.index()], Type::Seq(elem) if matches!(p.tys[elem.index()], Type::Int)))
            {
                for arg in args {
                    if let ExprKind::Int(n) = arg.kind && keys.len() < 8 {
                        keys.insert(n);
                    }
                }
            }
        });
    }
    // A concrete occurrence can help evaluate searches on a compressed
    // sequence. Try placing one literal at index zero, then leave every
    // position free. The original length sample already implies nonempty.
    let mut heads = Vec::new();
    for term in sequences {
        if let Some(&key) = keys.first() {
            heads.push(format!("(= (seq.nth {term} 0) {})", crate::encode::smt_int(key)));
        }
        for &key in &keys {
            sample.push(format!("(spock_has_int {term} {})", crate::encode::smt_int(key)));
        }
    }
    let query = format!("{}(assert {})\n", task.body, crate::encode::smt_and(&sample));
    let fixed = (!heads.is_empty())
        .then(|| format!("{query}(assert {})\n", crate::encode::smt_and(&heads)));
    Some(fixed.into_iter().chain(iter::once(query)))
}

/// Try tables of integer-indexed maps with every outer key present and
/// every inner map empty. Any conflicting domain facts still apply.
fn empty_inner_maps(enc: &Encoded<'_>) -> Option<String> {
    use spock_ir::{Type, TypeDefKind};

    let p = enc.program;
    let TypeDefKind::Struct(fields) = &p.types[p.state.index()].kind else { return None };
    let mut out = Source::default();
    let mut domains = Vec::new();
    for (i, f) in fields.iter().enumerate() {
        let Type::Map(key, row) = p.tys[f.ty.index()] else { continue };
        let Type::Def(id) = p.tys[key.index()] else { continue };
        let Type::Map(index, value) = p.tys[row.index()] else { continue };
        if !matches!(p.types[id.index()].kind, TypeDefKind::Atoms(_))
            || !matches!(p.tys[index.index()], Type::Int | Type::Nat)
        {
            continue;
        }
        let cv = enc.canonical_tys[value.index()].0;
        let cr = enc.canonical_tys[row.index()].0;
        let empty = format!("((as const {}) OptNone_{cv})", enc.sort(row));
        let table = format!("((as const {}) (OptSome_{cr} {empty}))", enc.sort(f.ty));
        writeln!(out, "(assert (= (T_{}_f{i} s_cur) {table}))", p.state.0);
        domains.push(key);
    }
    if domains.is_empty() {
        return None;
    }
    // For binary relations on these same domains try the full relation.
    // This keeps a second family of array lookups constant in the sample.
    for (i, f) in fields.iter().enumerate() {
        if let Type::Map(pair, value) = p.tys[f.ty.index()]
            && matches!(p.tys[value.index()], Type::Bool)
            && let Type::Tuple(keys) = &p.tys[pair.index()]
            && let [left, right] = keys.as_slice()
            && left == right
            && domains.contains(left)
        {
            let cv = enc.canonical_tys[value.index()].0;
            let full = format!("((as const {}) (OptSome_{cv} true))", enc.sort(f.ty));
            writeln!(out, "(assert (= (T_{}_f{i} s_cur) {full}))", p.state.0);
        }
    }
    Some(out.into_string())
}

fn short_search_inputs(enc: &Encoded<'_>) -> Option<String> {
    use spock_ir::{Type, TypeDefKind};

    let p = enc.program;
    let TypeDefKind::Struct(fields) = &p.types[p.state.index()].kind else { return None };
    let mut out = Source::default();
    for (i, field) in fields.iter().enumerate() {
        if let Type::Seq(elem) = p.tys[field.ty.index()]
            && matches!(p.tys[elem.index()], Type::Int)
        {
            writeln!(out, "(assert (<= (seq.len (T_{}_f{i} s_cur)) 3))", p.state.0);
        }
    }
    let extra = out.into_string();
    (!extra.is_empty()).then_some(extra)
}

/// A restriction for counterexample search only. A small map of queues
/// often witnesses a failed induction step even when quantified sequence
/// constraints prevent Z3 from constructing an arbitrary array model.
fn short_queue_witnesses(enc: &Encoded<'_>, body: &str) -> Option<(String, Option<String>)> {
    use spock_ir::{Type, TypeDefKind};

    let p = enc.program;
    let TypeDefKind::Struct(fields) = &p.types[p.state.index()].kind else { return None };
    let mut out = Source::default();
    let mut members = Vec::with_capacity(fields.len());
    let mut has_queues = false;
    let mut idle = Source::default();
    for (i, field) in fields.iter().enumerate() {
        if let Type::Map(key, value) = p.tys[field.ty.index()]
            && let Type::Seq(item) = p.tys[value.index()]
            && let Type::Def(kid) = p.tys[key.index()]
            && let TypeDefKind::Atoms(atoms) = &p.types[kid.index()].kind
            && atoms.len() <= 8
        {
            let cv = enc.canonical_tys[value.index()].0;
            let mut map = format!("((as const {}) OptNone_{cv})", enc.sort(field.ty));
            if atoms.len() > 1 {
                writeln!(idle, "(assert (not short_b_{i}_0))");
            }
            for a in 0..atoms.len() {
                let cell = format!("short_v_{i}_{a}");
                has_queues = true;
                writeln!(out, "(declare-const {cell} {})", enc.sort(item));
                writeln!(out, "(declare-const short_b_{i}_{a} Bool)");
                let term = format!(
                    "(ite short_b_{i}_{a} (seq.unit {cell}) (as seq.empty {}))",
                    enc.sort(value)
                );
                map = format!("(store {map} T_{}_a{a} (OptSome_{cv} {term}))", kid.0);
            }
            members.push(map);
        } else {
            writeln!(out, "(declare-const short_f{i} {})", enc.sort(field.ty));
            members.push(format!("short_f{i}"));
        }
    }
    if !has_queues {
        return None;
    }
    let state = format!("(mk_T_{} {})", p.state.0, members.join(" "));
    let short = format!("{body}{out}(assert (= s_cur {state}))\n");
    // Removing the last message can make two queues idle at once. Try
    // a pre-state with one already empty, exposing its stores before
    // quantifier instantiation. Only replace the declaration. Keys may
    // be distinguished, so the original trial above stays unrestricted
    // with respect to which queues are empty.
    let with_idle = if idle.is_empty() {
        None
    } else {
        body.strip_prefix(&format!("(declare-const s_cur {})\n", enc.state_sort)).map(|rest| {
            format!("{out}(define-fun s_cur () {} {state})\n{rest}{idle}", enc.state_sort)
        })
    };
    Some((short, with_idle))
}

/// Restrict a counterexample search to sets of records that agree on
/// their payload. Give a record with an atom key one entry per key and
/// other records a singleton. For records stored in atom-keyed maps,
/// try a shared record at every key and leave separate record sets
/// empty. The second result optionally pins atom payloads for one more
/// SAT-only trial. No cardinality bound transfers to a proof.
fn uniform_record_witness(enc: &Encoded<'_>, body: &str) -> Option<(String, String)> {
    use spock_ir::{Type, TypeDefKind};

    let p = enc.program;
    let TypeDefKind::Struct(fields) = &p.types[p.state.index()].kind else { return None };
    let mut out = Source::default();
    let mut members = Vec::with_capacity(fields.len());
    let mut pins = Source::default();
    let record_maps = fields.iter().any(|field| {
        let Type::Map(key, val) = p.tys[field.ty.index()] else { return false };
        let (Type::Def(k), Type::Def(v)) = (&p.tys[key.index()], &p.tys[val.index()]) else {
            return false;
        };
        matches!(p.types[k.index()].kind, TypeDefKind::Atoms(_))
            && matches!(p.types[v.index()].kind, TypeDefKind::Struct(_))
    });
    let mut keyed = false;
    for (i, field) in fields.iter().enumerate() {
        if let Type::Set(elem) = p.tys[field.ty.index()]
            && let Type::Def(id) = p.tys[elem.index()]
            && let TypeDefKind::Struct(parts) = &p.types[id.index()].kind
            && !parts.is_empty()
        {
            let mut set = format!("((as const {}) false)", enc.sort(field.ty));
            if record_maps {
                members.push(set);
                continue;
            }
            let (prefixes, payload) = if let Some((first, rest)) = parts.split_first()
                && let Type::Def(key) = p.tys[first.ty.index()]
                && let TypeDefKind::Atoms(atoms) = &p.types[key.index()].kind
                && !rest.is_empty()
                && atoms.len() <= 8
            {
                keyed = true;
                let keys =
                    (0..atoms.len()).map(|a| format!(" T_{}_a{a}", key.0)).collect::<Vec<_>>();
                (keys, rest)
            } else {
                (vec![String::new()], parts.as_slice())
            };
            let mut args = Vec::new();
            for (j, part) in payload.iter().enumerate() {
                let value = format!("same_{i}_{j}");
                writeln!(out, "(declare-const {value} {})", enc.sort(part.ty));
                // Collapse the payload choices without fixing keys or action arguments.
                // The source may distinguish atoms, so keep the unpinned trial too.
                if let Type::Def(t) = p.tys[part.ty.index()]
                    && let TypeDefKind::Atoms(atoms) = &p.types[t.index()].kind
                    && atoms.len() > 1
                {
                    writeln!(pins, "(assert (= {value} T_{}_a0))", t.0);
                }
                args.push(value);
            }
            let args = args.join(" ");
            for prefix in prefixes {
                set = format!("(store {set} (mk_T_{}{prefix} {args}) true)", id.0);
            }
            members.push(set);
        } else if let Type::Map(key, value) = p.tys[field.ty.index()]
            && let Type::Def(k) = p.tys[key.index()]
            && matches!(p.types[k.index()].kind, TypeDefKind::Atoms(_))
        {
            let cv = enc.canonical_tys[value.index()].0;
            writeln!(out, "(declare-const cell_{i} {})", enc.sort(value));
            members.push(format!("((as const {}) (OptSome_{cv} cell_{i}))", enc.sort(field.ty)));
        } else {
            writeln!(out, "(declare-const full_{i} {})", enc.sort(field.ty));
            members.push(format!("full_{i}"));
        }
    }
    if !keyed && !record_maps {
        return None;
    }
    // Define the sampled state up front so quantifiers see concrete
    // stores immediately. Replace only the declaration, never an assertion.
    let rest = body.strip_prefix(&format!("(declare-const s_cur {})\n", enc.state_sort))?;
    writeln!(
        out,
        "(define-fun s_cur () {} (mk_T_{} {}))",
        enc.state_sort,
        p.state.0,
        members.join(" ")
    );
    out.push_str(rest);
    Some((out.into_string(), pins.into_string()))
}

/// Pick a small queue length appearing in a source predicate. It is
/// just a candidate counterexample size, never an assumed upper bound.
fn queue_sample_size(p: &spock_ir::Program, ty: spock_ir::Ty) -> Option<usize> {
    use spock_ir::{BinOp, Builtin, ExprKind};

    let mut size = None;
    for id in p.model.inductive.iter().chain(&p.model.invariants) {
        p.fns[id.index()].body.visit(&mut |expr| {
            if size.is_none()
                && let ExprKind::Binary(BinOp::Le, left, right) = &expr.kind
                && let ExprKind::Builtin(Builtin::Len, args) = &left.kind
                && let [seq] = args.as_slice()
                && seq.ty == ty
                && let ExprKind::Int(n @ 1..=8) = right.kind
            {
                size = usize::try_from(n).ok();
            }
        });
        if size.is_some() {
            break;
        }
    }
    size
}

/// Sample empty direct sequences and share one symbolic value across
/// present keys in small maps. Only top-level Boolean maps can have
/// holes. For a small length check, try a matrix of queues filled
/// with one repeated symbolic message.
fn uniform_queue_maps(enc: &Encoded<'_>, kind: ObligationKind) -> Option<String> {
    use spock_ir::{Ty, Type, TypeDefKind};

    let p = enc.program;
    let TypeDefKind::Struct(fields) = &p.types[p.state.index()].kind else { return None };
    let fill =
        |map_ty: Ty, value: &str, field: Option<usize>, out: &mut Source| -> Option<String> {
            let Type::Map(key, ty) = p.tys[map_ty.index()] else { return None };
            let keys: Vec<_> = match &p.tys[key.index()] {
                Type::Range { lo, hi } => {
                    let (&start, &end) = (enc.const_ints.get(lo)?, enc.const_ints.get(hi)?);
                    if end.saturating_sub(start) >= 8 {
                        return None;
                    }
                    (start..=end).map(crate::encode::smt_int).collect()
                }
                Type::Def(id)
                    if let TypeDefKind::Atoms(keys) = &p.types[id.index()].kind
                        && keys.len() <= 8 =>
                {
                    (0..keys.len()).map(|a| format!("T_{}_a{a}", id.0)).collect()
                }
                _ => return None,
            };
            let cv = enc.canonical_tys[ty.index()].0;
            let mut map = format!("((as const {}) OptNone_{cv})", enc.sort(map_ty));
            for (j, k) in keys.into_iter().enumerate() {
                let mut entry = format!("(OptSome_{cv} {value})");
                // Even an in-range key can be absent. The full obligation still
                // enforces every proved domain fact for total maps.
                if let Some(i) = field
                    && matches!(p.tys[ty.index()], Type::Bool)
                {
                    writeln!(out, "(declare-const present_{i}_{j} Bool)");
                    entry = format!("(ite present_{i}_{j} {entry} OptNone_{cv})");
                }
                map = format!("(store {map} {k} {entry})");
            }
            Some(map)
        };
    let mut out = Source::default();
    let mut rows = Vec::with_capacity(fields.len());
    let mut has_queues = false;
    for (i, field) in fields.iter().enumerate() {
        if matches!(p.tys[field.ty.index()], Type::Seq(_)) {
            rows.push(format!("(as seq.empty {})", enc.sort(field.ty)));
            has_queues = true;
            continue;
        }
        let var = format!("uni_{i}");
        // A record can hold the tables indexed by a queue reader. Sample each
        // table independently and leave its non-map siblings symbolic.
        if let Type::Def(id) = p.tys[field.ty.index()]
            && let TypeDefKind::Struct(parts) = &p.types[id.index()].kind
            && parts.iter().any(|part| matches!(p.tys[part.ty.index()], Type::Map(..)))
        {
            let mut cols = Vec::with_capacity(parts.len());
            for (j, part) in parts.iter().enumerate() {
                let name = format!("{var}_{j}");
                if let Type::Map(_, ty) = p.tys[part.ty.index()]
                    && let Some(map) = fill(part.ty, &name, None, &mut out)
                {
                    writeln!(out, "(declare-const {name} {})", enc.sort(ty));
                    cols.push(map);
                } else {
                    writeln!(out, "(declare-const {name} {})", enc.sort(part.ty));
                    cols.push(name);
                }
            }
            rows.push(format!("(mk_T_{} {})", id.0, cols.join(" ")));
            continue;
        }
        if let Type::Map(_, inner) = p.tys[field.ty.index()] {
            let (ty, leaf, cell) = if let Type::Map(_, val) = p.tys[inner.index()] {
                if kind == ObligationKind::StepInductive
                    && let Type::Seq(elem) = p.tys[val.index()]
                    && let Some(n) = queue_sample_size(p, val)
                {
                    let unit = format!("(seq.unit {var})");
                    let queue =
                        if n == 1 { unit } else { format!("(seq.++ {})", vec![unit; n].join(" ")) };
                    (elem, val, fill(inner, &queue, None, &mut out))
                } else {
                    (val, val, fill(inner, &var, None, &mut out))
                }
            } else {
                (inner, inner, Some(var.clone()))
            };
            if let Some(map) = cell.and_then(|value| fill(field.ty, &value, Some(i), &mut out)) {
                writeln!(out, "(declare-const {var} {})", enc.sort(ty));
                rows.push(map);
                has_queues |= matches!(p.tys[leaf.index()], Type::Seq(_));
                continue;
            }
        }
        writeln!(out, "(declare-const {var} {})", enc.sort(field.ty));
        rows.push(var);
    }
    if !has_queues {
        return None;
    }
    writeln!(out, "(assert (= s_cur (mk_T_{} {})))", p.state.0, rows.join(" "));
    Some(out.into_string())
}

/// Try a single pair in a set of sets over atoms. Maps on the same
/// domain have a shared value and one possible exception at an endpoint.
/// The endpoints and map values are all solver choices.
fn single_pair_state(enc: &Encoded<'_>) -> Option<String> {
    use spock_ir::{Type, TypeDefKind};

    let p = enc.program;
    let TypeDefKind::Struct(fields) = &p.types[p.state.index()].kind else { return None };
    for (i, f) in fields.iter().enumerate() {
        let Type::Set(inner) = p.tys[f.ty.index()] else { continue };
        let Type::Set(atom) = p.tys[inner.index()] else { continue };
        let Type::Def(id) = p.tys[atom.index()] else { continue };
        if !matches!(p.types[id.index()].kind, TypeDefKind::Atoms(_)) {
            continue;
        }
        let mut out = Source::default();
        let ty = enc.sort(atom);
        writeln!(out, "(declare-const pair_a {ty})");
        writeln!(out, "(declare-const pair_b {ty})");
        let pair = format!(
            "(store (store ((as const {}) false) pair_a true) pair_b true)",
            enc.sort(inner)
        );
        let value = format!("(store ((as const {}) false) {pair} true)", enc.sort(f.ty));
        writeln!(out, "(assert (= (T_{}_f{i} s_cur) {value}))", p.state.0);
        for (j, field) in fields.iter().enumerate() {
            let Type::Map(key, val) = p.tys[field.ty.index()] else { continue };
            if key != atom {
                continue;
            }
            let cv = enc.canonical_tys[val.index()].0;
            writeln!(out, "(declare-const pair_default_{j} {})", enc.sort(val));
            writeln!(out, "(declare-const pair_value_{j} {})", enc.sort(val));
            let map =
                format!("((as const {}) (OptSome_{cv} pair_default_{j}))", enc.sort(field.ty));
            writeln!(
                out,
                "(assert (= (T_{}_f{j} s_cur) (store {map} pair_a (OptSome_{cv} pair_value_{j}))))",
                p.state.0
            );
        }
        return Some(out.into_string());
    }
    None
}

/// Sample integers as neighboring keys. For records with a leading
/// integer, use that key for the first field and leave the payload free.
fn relation_member(
    enc: &Encoded<'_>,
    out: &mut Source,
    elem: spock_ir::Ty,
    other: i64,
    name: &str,
) -> Option<String> {
    use spock_ir::{Type, TypeDefKind};

    let key = crate::encode::smt_int(other);
    let p = enc.program;
    match p.tys[elem.index()] {
        Type::Int => Some(key),
        Type::Def(id) => {
            let TypeDefKind::Struct(fields) = &p.types[id.index()].kind else { return None };
            let (first, rest) = fields.split_first()?;
            if !matches!(p.tys[first.ty.index()], Type::Int) {
                return None;
            }
            let mut args = vec![key];
            for (j, field) in rest.iter().enumerate() {
                let var = format!("{name}_field_{j}");
                writeln!(out, "(declare-const {var} {})", enc.sort(field.ty));
                args.push(var);
            }
            Some(format!("(mk_T_{} {})", id.0, args.join(" ")))
        }
        _ => None,
    }
}

/// Look for a small counterexample involving relations coded as
/// `Map<Int, Set<Int>>`. Sample a short literal interval for the keys.
/// Try the first integer argument at a pivot between two other keys.
/// Alternate the direction at the pivot across set-valued fields so
/// that one relation can connect it to a predecessor and another to a
/// successor. Edges in either direction are optional.
/// Other integer-keyed maps share a value throughout the interval.
/// Evaluation checks can also leave them empty to expose missing keys.
/// No proof depends on this sample covering the domain.
fn sparse_relations(enc: &Encoded<'_>, task: &VcTask) -> Option<String> {
    use spock_ir::{Builtin, ExprKind, Type, TypeDefKind};

    if task.uncertain_order
        || !matches!(
            task.kind,
            ObligationKind::StepInductive
                | ObligationKind::WellDefined
                | ObligationKind::StepProperty
        )
    {
        return None;
    }
    let p = enc.program;
    let TypeDefKind::Struct(fields) = &p.types[p.state.index()].kind else { return None };
    let keys = p.consts.iter().find_map(|c| {
        let ExprKind::Builtin(op @ (Builtin::RangeSet | Builtin::RangeSetExcl), args) =
            &c.value.as_ref()?.kind
        else {
            return None;
        };
        let [a, b] = args.as_slice() else { return None };
        let (ExprKind::Int(start), ExprKind::Int(end)) = (&a.kind, &b.kind) else { return None };
        let last = end.checked_sub(i64::from(*op == Builtin::RangeSetExcl))?;
        (*start < last && last.abs_diff(*start) < 8).then_some(*start..=last)
    })?;
    let mut out = Source::default();
    let mut found = false;
    let mut args = Vec::with_capacity(fields.len());
    let pivot = *keys.start();
    let second = keys.clone().nth(1)?;
    let last = *keys.end();
    let mut neighbors = [second, last].into_iter().cycle();
    // Try a single nonempty record set at the pivot. Integer relations
    // remain independent so a step can still traverse multiple edges.
    writeln!(out, "(declare-const active_record_map Int)");
    if let Some((_, _, term)) =
        task.step_args.iter().find(|(_, ty, _)| matches!(p.tys[ty.index()], Type::Int))
    {
        writeln!(out, "(assert (= {term} {}))", crate::encode::smt_int(pivot));
    }
    for (i, field) in fields.iter().enumerate() {
        let val = match p.tys[field.ty.index()] {
            Type::Map(key, val) if matches!(p.tys[key.index()], Type::Int) => val,
            _ => {
                let var = format!("other_{i}");
                writeln!(out, "(declare-const {var} {})", enc.sort(field.ty));
                args.push(var);
                continue;
            }
        };
        let cv = enc.canonical_tys[val.index()].0;
        let mut map = format!("((as const {}) OptNone_{cv})", enc.sort(field.ty));
        if let Type::Set(elem) = p.tys[val.index()] {
            found |= matches!(p.tys[elem.index()], Type::Int);
            let neighbor = neighbors.next()?;
            for (row, k) in keys.clone().enumerate() {
                let mut set = format!("((as const {}) false)", enc.sort(val));
                if k == pivot || k == second || k == last {
                    let other = if k == pivot { neighbor } else { pivot };
                    let bit = format!("edge_{i}_{row}");
                    if let Some(member) = relation_member(enc, &mut out, elem, other, &bit) {
                        writeln!(out, "(declare-const {bit} Bool)");
                        if k == pivot && !matches!(p.tys[elem.index()], Type::Int) {
                            writeln!(out, "(assert (=> {bit} (= active_record_map {i})))");
                        }
                        set = format!("(store {set} {member} {bit})");
                    }
                }
                map = format!("(store {map} {} (OptSome_{cv} {set}))", crate::encode::smt_int(k));
            }
        } else {
            let empty = map.clone();
            writeln!(out, "(declare-const shared_{i} {})", enc.sort(val));
            for k in keys.clone() {
                map = format!(
                    "(store {map} {} (OptSome_{cv} shared_{i}))",
                    crate::encode::smt_int(k)
                );
            }
            if task.kind == ObligationKind::WellDefined {
                writeln!(out, "(declare-const present_{i} Bool)");
                map = format!("(ite present_{i} {map} {empty})");
            }
        }
        args.push(map);
    }
    if !found {
        return None;
    }
    writeln!(out, "(assert (= s_cur (mk_T_{} {})))", p.state.0, args.join(" "));
    Some(out.into_string())
}

const MAX_ABSTRACT_CROSSCHECK_CARD: usize = 8;
const UNBOUNDED_SMALL_CHECK_CARD: usize = 4;

/// Handles abstract-sort queries in two ways:
/// - On `Sat` (when `minimize_sat` is true): finds the smallest finite cardinality `1..=8`
///   satisfying the query so CTI decoding has an exact, explicit universe (P2-H).
/// - On `Unsat`: defense-in-depth against solver wrong-`unsat` bugs on `declare-sort` +
///   arrays, re-checking finite cardinalities up to the sound Herbrand bound `B` (capped at 8).
///   Degrades to `Unknown` whenever any cardinality is `Unknown`, `B > 8`, or `B` is unbounded.
fn crosscheck_abstract_unsat(
    enc: &Encoded<'_>,
    session: &mut Session,
    assumptions: &str,
    body: &str,
    sat: Result<CheckSat, String>,
    minimize_sat: bool,
) -> Result<(CheckSat, Option<usize>), String> {
    if enc.abstract_sorts.is_empty() {
        return sat.map(|s| (s, None));
    }
    // Each finite instance and the restored query produce a new model.
    // Validate against the preamble that actually introduced its constants.
    let recheck = |session: &mut Session, preamble: &str| -> Result<CheckSat, String> {
        session.reset()?;
        session.send(preamble)?;
        session.send(assumptions)?;
        session.send(body)?;
        checked_sat(session, preamble, assumptions, body)
    };
    if matches!(sat, Ok(CheckSat::Sat)) {
        let original = confirm_sat(session, &enc.preamble, assumptions, body);
        if !minimize_sat || original != CheckSat::Sat {
            return Ok((original, None));
        }
        for card in 1..=MAX_ABSTRACT_CROSSCHECK_CARD {
            let inst_preamble = enc.instantiate_abstract(&enc.preamble, card);
            if matches!(recheck(session, &inst_preamble), Ok(CheckSat::Sat)) {
                return Ok((CheckSat::Sat, Some(card)));
            }
        }
        let restored = match recheck(session, &enc.preamble)? {
            CheckSat::Unsat => CheckSat::Unknown("conflicting abstract solver answers".into()),
            answer => answer,
        };
        return Ok((restored, None));
    }
    if !matches!(sat, Ok(CheckSat::Unsat)) {
        return sat.map(|s| (s, None));
    }
    let bound = enc.abstract_crosscheck_bound(&format!("{}\n{assumptions}\n{body}", enc.preamble));
    let limit = match bound {
        Some(b) => b.min(MAX_ABSTRACT_CROSSCHECK_CARD),
        None => UNBOUNDED_SMALL_CHECK_CARD,
    };
    let mut saw_unknown: Option<String> = None;
    for card in 1..=limit {
        let inst_preamble = enc.instantiate_abstract(&enc.preamble, card);
        let check = recheck(session, &inst_preamble);
        match check {
            Ok(CheckSat::Sat) => return Ok((CheckSat::Sat, Some(card))),
            Ok(CheckSat::Unsat) => {}
            Ok(CheckSat::Unknown(r)) => {
                if saw_unknown.is_none() {
                    saw_unknown = Some(format!("abstract cross-check (size {card}): {r}"));
                }
            }
            Err(e) => return Err(e),
        }
    }
    if let Some(reason) = saw_unknown {
        return Ok((CheckSat::Unknown(reason), None));
    }
    match bound {
        Some(b) if b > MAX_ABSTRACT_CROSSCHECK_CARD => Ok((
            CheckSat::Unknown(format!(
                "solver unsat on abstract sort exceeds finite cross-check bound ({b} > {MAX_ABSTRACT_CROSSCHECK_CARD})"
            )),
            None,
        )),
        None => Ok((
            CheckSat::Unknown(
                "solver unsat on abstract sort has no finite cross-check bound".to_owned(),
            ),
            None,
        )),
        Some(_) => sat.map(|s| (s, None)),
    }
}

pub(crate) enum ConstCheckResult {
    AllOk,
    Failed { message: String, span: Span },
    Unknown { name: String, reason: String },
}

/// Checks every well-definedness and type-range obligation in `enc.const_checks`.
/// Each constant is checked in declaration order against the preamble prefix ending right after
/// its own definition so no later constant can mask an earlier failure.
pub(crate) fn check_const_checks(
    enc: &Encoded<'_>,
    _solver: Solver,
    session: &mut Session,
) -> Result<ConstCheckResult, String> {
    let run = |session: &mut Session, preamble: &str, body: &str| -> Result<CheckSat, String> {
        session.reset()?;
        session.send(preamble)?;
        session.send(body)?;
        let sat = checked_sat(session, preamble, "", body)?;
        if !matches!(sat, CheckSat::Unsat) || enc.abstract_sorts.is_empty() {
            return Ok(sat);
        }
        let bound = enc.abstract_crosscheck_bound(&format!("{preamble}\n{body}"));
        let limit = match bound {
            Some(b) => b.min(MAX_ABSTRACT_CROSSCHECK_CARD),
            None => UNBOUNDED_SMALL_CHECK_CARD,
        };
        let mut saw_unknown: Option<String> = None;
        for card in 1..=limit {
            let inst = enc.instantiate_abstract(preamble, card);
            session.reset()?;
            session.send(&inst)?;
            session.send(body)?;
            match checked_sat(session, &inst, "", body)? {
                CheckSat::Sat => return Ok(CheckSat::Sat),
                CheckSat::Unsat => {}
                CheckSat::Unknown(r) => {
                    if saw_unknown.is_none() {
                        saw_unknown = Some(format!("abstract cross-check (size {card}): {r}"));
                    }
                }
            }
        }
        if let Some(reason) = saw_unknown {
            return Ok(CheckSat::Unknown(reason));
        }
        match bound {
            Some(b) if b > MAX_ABSTRACT_CROSSCHECK_CARD => Ok(CheckSat::Unknown(format!(
                "Z3 unsat on abstract sort exceeds finite cross-check bound ({b} > {MAX_ABSTRACT_CROSSCHECK_CARD})"
            ))),
            None => Ok(CheckSat::Unknown(
                "Z3 unsat on abstract sort has no finite cross-check bound".to_owned(),
            )),
            Some(_) => Ok(CheckSat::Unsat),
        }
    };

    for ct in &enc.const_checks {
        let prefix = &enc.preamble[..ct.preamble_end];
        let body = format!("(assert (not {}))\n", ct.smt);
        match run(session, prefix, &body)? {
            CheckSat::Unsat => {}
            CheckSat::Sat => {
                if enc.has_abstract_model() && !enc.assumptions.is_empty() {
                    let mut with_assumptions = Source::from(enc.preamble.clone());
                    for (_, a) in &enc.assumptions {
                        writeln!(with_assumptions, "(assert {a})");
                    }
                    match run(session, &with_assumptions, &body)? {
                        CheckSat::Unsat => continue,
                        CheckSat::Sat => {
                            if ct.uncertain_order {
                                return Ok(ConstCheckResult::Unknown {
                                    name: ct.name.clone(),
                                    reason: format!("evaluation order: {}", ct.message),
                                });
                            }
                            return Ok(ConstCheckResult::Failed {
                                message: ct.message.clone(),
                                span: ct.span,
                            });
                        }
                        CheckSat::Unknown(reason) => {
                            return Ok(ConstCheckResult::Unknown { name: ct.name.clone(), reason });
                        }
                    }
                }
                if ct.uncertain_order {
                    return Ok(ConstCheckResult::Unknown {
                        name: ct.name.clone(),
                        reason: format!("evaluation order: {}", ct.message),
                    });
                }
                return Ok(ConstCheckResult::Failed { message: ct.message.clone(), span: ct.span });
            }
            CheckSat::Unknown(reason) => {
                return Ok(ConstCheckResult::Unknown { name: ct.name.clone(), reason });
            }
        }
    }
    Ok(ConstCheckResult::AllOk)
}

fn finish_task(
    enc: &Encoded<'_>,
    session: &mut Session,
    task: &VcTask,
    sat: Result<(CheckSat, Option<usize>), String>,
    scope: &ObligationScope,
) -> VcResult {
    match sat {
        Ok((CheckSat::Unsat, _)) => VcResult::Proved(ProofSource::Solver),
        Ok((CheckSat::Sat, abstract_card)) => {
            if task.traversal_exit() {
                return VcResult::Unknown(UnknownObligation {
                    kind: task.kind,
                    label: task.label.clone(),
                    reason: task.target.clone(),
                    smt: session.transcript().map(str::to_owned),
                });
            }
            if task.uncertain_order {
                return VcResult::Unknown(UnknownObligation {
                    kind: task.kind,
                    label: task.label.clone(),
                    reason: format!("evaluation order: {}", task.target),
                    smt: session.transcript().map(str::to_owned),
                });
            }
            if task.has_pre || task.has_post {
                scope.decoding_cti();
            }
            let pre = if task.has_pre {
                decode_state_with_card(enc, session, "s_cur", None, &[], abstract_card).ok()
            } else {
                None
            };
            let post = if task.has_post {
                decode_state_with_card(
                    enc,
                    session,
                    "s_next",
                    task.action,
                    &task.step_args,
                    abstract_card,
                )
                .ok()
            } else {
                None
            };
            VcResult::Failed(Failure {
                kind: task.kind,
                label: task.label.clone(),
                action: task.action,
                target: task.target.clone(),
                cti: Cti { pre, post },
                smt: session.transcript().map(str::to_owned),
            })
        }
        Ok((CheckSat::Unknown(reason), _)) => VcResult::Unknown(UnknownObligation {
            kind: task.kind,
            label: task.label.clone(),
            reason,
            smt: session.transcript().map(str::to_owned),
        }),
        Err(e) => {
            let msg = match session.transcript() {
                Some(t) => format!("{e}\n--- smt-lib2 ---\n{t}"),
                None => e,
            };
            VcResult::Error(msg)
        }
    }
}

fn attach_transcript_on_err<T>(res: Result<T, String>, session: &Session) -> Result<T, String> {
    res.map_err(|e| match session.transcript() {
        Some(t) => format!("{e}\n--- smt-lib2 ---\n{t}"),
        None => e,
    })
}

/// Replaces whole-identifier occurrences of `from` with `to` in an SMT-LIB2 string,
/// skipping string literals (`"..."` with `""` escapes), quoted symbols (`|...|`), and
/// line comments (`;...\n`).
pub(crate) fn replace_ident(input: &str, from: &str, to: &str) -> String {
    let bytes = input.as_bytes();
    let fbytes = from.as_bytes();
    let mut out = Source::from(String::with_capacity(input.len()));
    let mut i = 0;
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    while i < bytes.len() {
        if bytes[i] == b'"' {
            // SMT-LIB2 string literal: `""` is an escaped quote inside the literal.
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'"' {
                    i += 1;
                    if i < bytes.len() && bytes[i] == b'"' {
                        i += 1;
                        continue;
                    }
                    break;
                }
                i += 1;
            }
            out.push_str(&input[start..i]);
            continue;
        }
        if bytes[i] == b'|' {
            // SMT-LIB2 quoted symbol: verbatim until matching `|`.
            let start = i;
            i += 1;
            while i < bytes.len() {
                let b = bytes[i];
                i += 1;
                if b == b'|' {
                    break;
                }
            }
            out.push_str(&input[start..i]);
            continue;
        }
        if bytes[i] == b';' {
            // SMT-LIB2 line comment.
            let start = i;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            out.push_str(&input[start..i]);
            continue;
        }
        if bytes[i..].starts_with(fbytes) {
            let before_ok = i == 0 || !is_id(bytes[i - 1]);
            let after_i = i + fbytes.len();
            let after_ok = after_i == bytes.len() || !is_id(bytes[after_i]);
            if before_ok && after_ok {
                out.push_str(to);
                i = after_i;
                continue;
            }
        }
        // Preserve multi-byte UTF-8 characters safely.
        let Some(ch) = input[i..].chars().next() else { break };
        out.push(ch);
        i += ch.len_utf8();
    }
    out.into_string()
}

#[cfg(test)]
mod tests {
    #[cfg(not(target_family = "wasm"))]
    mod witness_tests;

    use super::*;
    use crate::ProveEvent;

    #[test]
    fn proves_quantified_post_evaluation_in_paxos() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/paxos.spock");
        let source = std::fs::read_to_string(path).expect("read Paxos");
        let program = spock_types::load_all(path, &source, Some("three_acceptors")).expect("Paxos");
        let options = ProveOptions {
            timeout: Duration::from_millis(1600),
            workers: 3,
            no_cache: true,
            ..ProveOptions::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        // The other proof obligations are independent and can be expensive.
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|t| t.kind == ObligationKind::WellDefined && t.has_pre && t.has_post);
        assert!(!tasks.is_empty());
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            assert!(
                matches!(result, VcResult::Proved(_)),
                "{}: {:?}",
                task.label,
                result.progress_outcome()
            );
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn empty_init_progress_survives_worker_pool_failure() {
        let source = include_str!("../../spock/tests/fixtures/init_nonempty/mixed.spock");
        let program =
            spock_types::load_all("test.spock", source, Some("short_circuit")).expect("valid spec");
        let options = ProveOptions { workers: 1, no_cache: true, ..ProveOptions::default() };
        let events = std::sync::Mutex::new(Vec::new());
        let observer = |event| events.lock().expect("recorder lock").push(event);
        let report = prove_smt_body(
            &program,
            &options,
            &ProveProgress::new(&observer),
            Instant::now(),
            |builder| {
                builder.spawn_handler(|_| Err(std::io::Error::other("worker refused"))).build()
            },
        );
        assert!(
            matches!(&report.outcome, ProveOutcome::Error { message, .. }
            if message.contains("worker refused")),
            "{report:#?}"
        );
        assert_eq!(report.failed, 1);
        let events = events.into_inner().expect("recorder lock");
        let planned =
            events.iter().skip_while(|e| matches!(e, ProveEvent::Phase(_))).collect::<Vec<_>>();
        let [
            ProveEvent::Planned(plan),
            ProveEvent::Phase(ProvePhase::Solving),
            ProveEvent::ObligationStarted { id, kind: ObligationKind::InitNonEmpty, label },
            ProveEvent::ObligationFinished {
                id: end,
                kind: ObligationKind::InitNonEmpty,
                label: end_label,
                outcome: ObligationOutcome::Failed,
                finished: 1,
            },
        ] = planned.as_slice()
        else {
            panic!("only NV0 should run before the pool fails: {events:#?}");
        };
        assert_eq!(plan.obligations(), report.obligations);
        assert!(plan.queued > 1);
        assert_eq!(id.index(), 0);
        assert_eq!(id, end);
        assert_eq!(label, end_label);
    }

    #[test]
    fn preserves_paxos_state_types_with_quantified_invariants() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/paxos.spock");
        let source = std::fs::read_to_string(path).expect("read Paxos");
        let program = spock_types::load_all(path, &source, Some("three_acceptors")).expect("Paxos");
        let options = ProveOptions {
            timeout: Duration::from_secs(4),
            workers: 3,
            no_cache: true,
            ..ProveOptions::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        // The other proof obligations are independent and can be expensive.
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|t| t.kind == ObligationKind::StepType);
        assert!(!tasks.is_empty());
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            assert!(
                matches!(result, VcResult::Proved(_)),
                "{}: {:?}",
                task.label,
                result.progress_outcome()
            );
        }
    }

    #[test]
    fn proves_range_binder_reads_after_a_graph_send() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/yo_yo.spock");
        let source = std::fs::read_to_string(path).expect("read Yo-Yo");
        let program = spock_types::load_all(path, &source, Some("five_nodes")).expect("Yo-Yo");
        let options = ProveOptions {
            timeout: Duration::from_millis(1600),
            workers: 3,
            no_cache: true,
            ..ProveOptions::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        // The other proof obligations are independent and can be expensive.
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|t| {
            t.kind == ObligationKind::WellDefined
                && t.has_post
                && t.action.is_some_and(|a| program.actions[a.index()].name == "State::down_source")
        });
        assert!(!tasks.is_empty());
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            assert!(
                matches!(result, VcResult::Proved(_)),
                "{}: {:?}",
                task.label,
                result.progress_outcome()
            );
        }
    }

    #[test]
    fn solver_errors_finish_their_obligation_and_later_obligations_still_run() {
        let source = r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { require self.x < 5; Self { x: self.x + 1 } }
    fn bounded(self) -> Bool { self.x >= 0 && self.x <= 5 }
}
model m { init = State::init; next = State::step; deadlock = false; invariants = [State::bounded]; }
"#;
        let program = spock_types::load_all("test.spock", source, Some("m")).expect("valid spec");
        let options = ProveOptions { workers: 1, no_cache: true, ..ProveOptions::default() };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let Plan { mut tasks, .. } = build_tasks(&enc, &[], Scope::Full, &options);
        assert!(!tasks.is_empty());
        // A query naming an undeclared constant: z3 answers it with an error, not a verdict.
        tasks.insert(
            0,
            VcTask {
                kind: ObligationKind::SafetyInvariant,
                label: "broken query".to_owned(),
                action: None,
                target: "broken".to_owned(),
                fast_bodies: Vec::new(),
                relaxed: None,
                body: "(assert undeclared_constant)\n".to_owned(),
                has_pre: false,
                has_post: false,
                step_args: Vec::new(),
                uncertain_order: false,
            },
        );

        let events = std::sync::Mutex::new(Vec::new());
        let observer = |event| events.lock().expect("recorder lock").push(event);
        let progress = ProveProgress::new(&observer);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &progress,
            rayon::ThreadPoolBuilder::build,
        )
        .expect("a pool");
        let events = events.into_inner().expect("recorder lock");

        assert!(matches!(&results[0], VcResult::Error(m) if m.contains("undeclared_constant")));
        assert!(results[1..].iter().all(|r| matches!(r, VcResult::Proved(ProofSource::Solver))));
        assert_eq!(events.first(), Some(&ProveEvent::Phase(ProvePhase::Solving)));
        let finished = events
            .iter()
            .filter_map(|event| match event {
                ProveEvent::ObligationFinished { id, outcome, finished, .. } => {
                    Some((id.index(), outcome.clone(), *finished))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(finished.len(), tasks.len());
        for (position, (index, outcome, count)) in finished.iter().enumerate() {
            assert_eq!(*count, position + 1);
            assert_eq!(*outcome, results[*index].progress_outcome());
        }
        let broken = finished.iter().find(|(index, ..)| *index == 0).expect("broken finished");
        assert!(
            matches!(&broken.1, ObligationOutcome::Error { message } if message.contains("undeclared_constant")),
            "{events:#?}"
        );
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn preserves_quantified_message_invariant_across_acceptor_steps() {
        for model in ["three_acceptors", "three_ballots"] {
            check_acceptor_steps(model);
        }
    }

    #[cfg(not(target_family = "wasm"))]
    fn check_acceptor_steps(model: &str) {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/paxos.spock");
        let source = std::fs::read_to_string(path).expect("read Paxos");
        let program = spock_types::load_all(path, &source, Some(model)).expect("Paxos");
        let options = ProveOptions {
            timeout: Duration::from_secs(4),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        // The acceptor steps update ballots or votes without changing the proposals.
        tasks.retain(|task| {
            matches!(
                task.label.as_str(),
                "State::phase1b preserves State::inv3#2" | "State::phase2b preserves State::inv3#2"
            )
        });
        assert_eq!(tasks.len(), 2);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            assert!(
                matches!(result, VcResult::Proved(_)),
                "{model} {}: {:?}",
                task.label,
                result.progress_outcome()
            );
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn proposal_creation_can_violate_the_inductive_invariant() {
        for model in ["three_acceptors", "three_ballots"] {
            check_proposal_creation(model);
        }
    }

    #[cfg(not(target_family = "wasm"))]
    fn check_proposal_creation(model: &str) {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/paxos.spock");
        let source = std::fs::read_to_string(path).expect("read Paxos");
        let program = spock_types::load_all(path, &source, Some(model)).expect("Paxos");
        let options = ProveOptions {
            timeout: Duration::from_millis(1500),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| task.label == "State::phase2a preserves State::inv3#2");
        assert_eq!(tasks.len(), 1);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            let VcResult::Failed(failure) = result else {
                panic!("{model} {}: {:?}", task.label, result.progress_outcome());
            };
            assert_eq!(failure.kind, ObligationKind::StepInductive);
            assert!(failure.cti.pre.is_some() && failure.cti.post.is_some(), "{failure:#?}");
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn queue_map_updates_can_violate_type_preservation() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/disruptor_spmc.spock");
        let source = std::fs::read_to_string(path).expect("read Disruptor");
        let program = spock_types::load_all(path, &source, Some("spmc")).expect("Disruptor");
        let options = ProveOptions {
            timeout: Duration::from_millis(1500),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| task.label == "State::begin_read preserves State types");
        assert_eq!(tasks.len(), 1);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            let VcResult::Failed(failure) = result else {
                panic!("{}: {:?}", task.label, result.progress_outcome());
            };
            assert_eq!(failure.kind, ObligationKind::StepType);
            assert!(failure.cti.pre.is_some() && failure.cti.post.is_some(), "{failure:#?}");
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn broadcast_steps_preserve_receiver_set_types() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/bcast_byz.spock");
        let source = std::fs::read_to_string(path).expect("read Byzantine broadcast");
        let program =
            spock_types::load_all(path, &source, Some("no_bcast")).expect("Byzantine broadcast");
        let options = ProveOptions {
            timeout: Duration::from_secs(4),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| task.kind == ObligationKind::StepType);
        assert!(!tasks.is_empty());
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            assert!(
                matches!(result, VcResult::Proved(_)),
                "{}: {:?}",
                task.label,
                result.progress_outcome()
            );
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn spanning_tree_step_can_violate_conditional_safety() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/span_tree_test.spock");
        let source = std::fs::read_to_string(path).expect("read spanning tree");
        let program =
            spock_types::load_all(path, &source, Some("four_nodes")).expect("spanning tree");
        let options = ProveOptions {
            timeout: Duration::from_millis(1500),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| task.label == "State::next preserves State::safety");
        assert_eq!(tasks.len(), 1);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            let VcResult::Failed(failure) = result else {
                panic!("{}: {:?}", task.label, result.progress_outcome());
            };
            assert_eq!(failure.kind, ObligationKind::StepInductive);
            assert!(failure.cti.pre.is_some() && failure.cti.post.is_some(), "{failure:#?}");
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn relation_maps_expose_a_missing_phase_key() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/yo_yo.spock");
        let source = std::fs::read_to_string(path).expect("read Yo-Yo");
        let program = spock_types::load_all(path, &source, Some("five_nodes")).expect("Yo-Yo");
        let options = ProveOptions {
            timeout: Duration::from_millis(1200),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| {
            task.label == "State::down_other evaluation well-defined: the key isn't in the map"
        });
        assert!(!tasks.is_empty());
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        assert!(
            results.iter().any(|r| matches!(r, VcResult::Failed(f)
                if f.kind == ObligationKind::WellDefined && f.cti.pre.is_some())),
            "expected a missing phase key, got {:?}",
            results.iter().map(|r| r.progress_outcome()).collect::<Vec<_>>(),
        );
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn receiving_a_request_can_overfill_the_reverse_queue() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/lamport_mutex.spock");
        let source = std::fs::read_to_string(path).expect("read Lamport mutex");
        let program =
            spock_types::load_all(path, &source, Some("three_procs")).expect("Lamport mutex");
        let options = ProveOptions {
            timeout: Duration::from_millis(1500),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| {
            task.label.starts_with("State::receive ")
                && task.kind == ObligationKind::StepInductive
                && task.target == "State::bounded_network"
        });
        assert_eq!(tasks.len(), 2);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            let VcResult::Failed(failure) = result else {
                panic!("{}: {:?}", task.label, result.progress_outcome());
            };
            assert_eq!(failure.kind, ObligationKind::StepInductive);
            assert!(failure.cti.pre.is_some() && failure.cti.post.is_some(), "{failure:#?}");
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn relation_records_can_conflict_and_leave_an_empty_minimum() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/yo_yo.spock");
        let source = std::fs::read_to_string(path).expect("read Yo-Yo");
        let program = spock_types::load_all(path, &source, Some("five_nodes")).expect("Yo-Yo");
        let options = ProveOptions {
            timeout: Duration::from_millis(1200),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| {
            matches!(
                task.label.as_str(),
                "State::down_source preserves State::type_ok"
                    | "State::down_other preserves State::type_ok"
                    | "State::up_other preserves State::neighbor_inv"
                    | "State::up_other evaluation well-defined: min of an empty set"
                    | "State::up_source preserves State::neighbor_inv"
            )
        });
        assert_eq!(tasks.len(), 5);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            let VcResult::Failed(failure) = result else {
                panic!("{}: {:?}", task.label, result.progress_outcome());
            };
            assert_eq!(failure.kind, task.kind);
            assert!(
                failure.cti.pre.is_some() && (!task.has_post || failure.cti.post.is_some()),
                "{failure:#?}"
            );
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn moving_beyond_a_riders_floor_breaks_the_direction_invariant() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/elevator.spock");
        let source = std::fs::read_to_string(path).expect("read Elevator");
        let program = spock_types::load_all(path, &source, Some("safety_large")).expect("Elevator");
        let options = ProveOptions {
            timeout: Duration::from_millis(900),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| {
            task.label == "State::move_elevator preserves State::safety_invariant#2"
        });
        assert_eq!(tasks.len(), 1);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            let VcResult::Failed(failure) = result else {
                panic!("{}: {:?}", task.label, result.progress_outcome());
            };
            assert_eq!(failure.kind, ObligationKind::StepInductive);
            assert!(failure.cti.pre.is_some() && failure.cti.post.is_some(), "{failure:#?}");
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn guarded_sequence_assignments_preserve_the_checked_predicate() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/ddmin.spock");
        let source = std::fs::read_to_string(path).expect("read DDMin");
        let program = spock_types::load_all(path, &source, Some("ddmin_monotone")).expect("DDMin");
        let options = ProveOptions {
            timeout: Duration::from_millis(1250),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| {
            task.label.ends_with("_hit preserves ConcreteState::sound#2")
                && task.kind == ObligationKind::StepInductive
        });
        assert_eq!(tasks.len(), 2);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            assert!(
                matches!(result, VcResult::Proved(_)),
                "{}: {:?}",
                task.label,
                result.progress_outcome()
            );
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn empty_snapshot_history_exposes_a_failed_safety_step() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/stale_shrink.spock");
        let source = std::fs::read_to_string(path).expect("read Stale Shrink");
        let program = spock_types::load_all(path, &source, Some("patient")).expect("Stale Shrink");
        let options = ProveOptions {
            timeout: Duration::from_millis(900),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| task.label == "State::recheck preserves State::safety");
        assert_eq!(tasks.len(), 1);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            let VcResult::Failed(failure) = result else {
                panic!("{}: {:?}", task.label, result.progress_outcome());
            };
            assert_eq!(failure.kind, ObligationKind::StepInductive);
            assert!(failure.cti.pre.is_some() && failure.cti.post.is_some(), "{failure:#?}");
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn nested_maps_expose_an_invalid_slot_at_end_read() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/disruptor_spmc.spock");
        let source = std::fs::read_to_string(path).expect("read Disruptor");
        let program = spock_types::load_all(path, &source, Some("spmc")).expect("Disruptor");
        let options = ProveOptions {
            timeout: Duration::from_millis(1200),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| {
            task.label == "State::end_read evaluation well-defined: the key isn't in the map"
        });
        assert!(!tasks.is_empty());
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        assert!(
            results.iter().all(|r| matches!(r, VcResult::Proved(_) | VcResult::Failed(_)))
                && results.iter().any(|r| matches!(r, VcResult::Failed(f)
                if f.kind == ObligationKind::WellDefined && f.cti.pre.is_some())),
            "expected a missing slot with no unresolved reads, got {:?}",
            results.iter().map(|r| r.progress_outcome()).collect::<Vec<_>>(),
        );
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn a_record_vote_simulates_the_projected_step() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/paxos.spock");
        let source = std::fs::read_to_string(path).expect("read Paxos");
        for model in ["three_acceptors", "three_ballots"] {
            let program = spock_types::load_all(path, &source, Some(model)).expect("Paxos");
            let options = ProveOptions {
                timeout: Duration::from_secs(4),
                no_cache: true,
                workers: 2,
                ..Default::default()
            };
            let enc = encode_for(&program, options.solver).expect("encodes");
            let assumptions = assumptions_smt(&enc);
            let (domains, _) =
                prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
            let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
            tasks.retain(|task| {
                task.label == "State::phase2b satisfies refines voting::main via State::as_voting"
            });
            assert_eq!(tasks.len(), 1);
            let results = solve_tasks(
                &enc,
                &assumptions,
                None,
                QueuedObligations { retained: &[], tasks: &tasks },
                &options,
                &ProveProgress::new(&Silent),
                rayon::ThreadPoolBuilder::build,
            )
            .expect("solver pool");
            for (task, result) in tasks.iter().zip(results) {
                assert!(
                    matches!(result, VcResult::Proved(_)),
                    "{}: {:?}",
                    task.label,
                    result.progress_outcome()
                );
            }
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn queue_read_can_fail_even_at_an_in_range_key() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/disruptor_mpmc.spock");
        let source = std::fs::read_to_string(path).expect("read Disruptor");
        let program = spock_types::load_all(path, &source, Some("mpmc")).expect("Disruptor");
        let options = ProveOptions {
            timeout: Duration::from_millis(1200),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| {
            task.label == "State::begin_read evaluation well-defined: the key isn't in the map"
        });
        assert_eq!(tasks.len(), 3);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        assert!(
            results.iter().all(|r| matches!(r, VcResult::Failed(f)
                if f.kind == ObligationKind::WellDefined && f.cti.pre.is_some())),
            "expected three failed reads, got {:?}",
            results.iter().map(|r| r.progress_outcome()).collect::<Vec<_>>(),
        );
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn discarding_one_element_does_not_establish_minimality() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/ddmin.spock");
        let source = std::fs::read_to_string(path).expect("read ddmin");
        let program = spock_types::load_all(path, &source, Some("ddmin_monotone")).expect("ddmin");
        let options = ProveOptions {
            timeout: Duration::from_millis(4000),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| {
            task.label == "ConcreteState::complement_miss preserves ConcreteState::one_minimal"
        });
        assert_eq!(tasks.len(), 1);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for (task, result) in tasks.iter().zip(results) {
            let VcResult::Failed(failure) = result else {
                panic!("{}: {:?}", task.label, result.progress_outcome());
            };
            assert_eq!(failure.kind, ObligationKind::StepInductive);
            assert!(failure.cti.pre.is_some() && failure.cti.post.is_some(), "{failure:#?}");
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn replication_can_break_safety_with_empty_logs() {
        let path =
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/checkpoint_coordination.spock");
        let source = std::fs::read_to_string(path).expect("read Checkpoint Coordination");
        for model in ["three", "failure"] {
            let program =
                spock_types::load_all(path, &source, Some(model)).expect("Checkpoint Coordination");
            let options = ProveOptions {
                timeout: Duration::from_millis(1500),
                no_cache: true,
                workers: 2,
                ..Default::default()
            };
            let enc = encode_for(&program, options.solver).expect("encodes");
            let assumptions = assumptions_smt(&enc);
            let (domains, _) =
                prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
            let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
            tasks.retain(|task| {
                task.label == "State::send_replicated_request preserves State::safety_invariant"
            });
            assert_eq!(tasks.len(), 1);
            let results = solve_tasks(
                &enc,
                &assumptions,
                None,
                QueuedObligations { retained: &[], tasks: &tasks },
                &options,
                &ProveProgress::new(&Silent),
                rayon::ThreadPoolBuilder::build,
            )
            .expect("solver pool");
            for (task, result) in tasks.iter().zip(results) {
                let VcResult::Failed(failure) = result else {
                    panic!("{}: {:?}", task.label, result.progress_outcome());
                };
                assert_eq!(failure.kind, ObligationKind::StepInductive);
                assert!(failure.cti.pre.is_some() && failure.cti.post.is_some(), "{failure:#?}");
            }
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn testing_adjacent_pairs_preserves_checked_arithmetic() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/span_tree_test.spock");
        let source = std::fs::read_to_string(path).expect("read SpanTreeTest");
        let program =
            spock_types::load_all(path, &source, Some("four_nodes")).expect("SpanTreeTest");
        let options = ProveOptions {
            timeout: Duration::from_millis(1800),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| {
            task.label == "State::next / State::safety evaluation well-defined: integer overflow"
        });
        assert_eq!(tasks.len(), 6);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        assert_eq!(results.iter().filter(|r| matches!(r, VcResult::Failed(_))).count(), 2);
        assert_eq!(
            results.iter().filter(|r| matches!(r, VcResult::Proved(_))).count(),
            4,
            "expected the other four checks to prove, got {:?}",
            results.iter().map(|r| r.progress_outcome()).collect::<Vec<_>>()
        );
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn consuming_a_singleton_can_break_agreement_with_an_idle_peer() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs/tcp.spock");
        let source = std::fs::read_to_string(path).expect("read TCP");
        let program = spock_types::load_all(path, &source, Some("two_peers")).expect("TCP");
        let options = ProveOptions {
            timeout: Duration::from_millis(500),
            no_cache: true,
            workers: 2,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| task.label == "State::closing preserves State::inv");
        assert_eq!(tasks.len(), 1);
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        for result in results {
            let VcResult::Failed(f) = result else {
                panic!("expected a closing counterexample, got {:?}", result.progress_outcome());
            };
            assert_eq!(f.kind, ObligationKind::StepInductive);
            assert!(f.cti.pre.is_some() && f.cti.post.is_some(), "{f:?}");
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn compressed_sequence_search_exposes_granularity_overflow() {
        let results = ddmin_overflows(
            include_str!("../../../specs/ddmin.spock"),
            "ddmin_dual_minimal",
            &["ConcreteState::complement_miss"],
            Duration::from_millis(500),
        );
        // Both endpoint products and doubling the granularity can
        // overflow. Each requires a sequence too large to decode.
        let failures = results.iter().filter(|r| matches!(r, VcResult::Failed(_))).count();
        assert_eq!(
            failures,
            3,
            "{:?}",
            results.iter().map(|r| r.progress_outcome()).collect::<Vec<_>>()
        );
        for result in results {
            if let VcResult::Failed(f) = result {
                assert!(f.cti.pre.is_none(), "impossible short overflow: {:?}", f.cti.pre);
            }
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn completing_a_search_can_leave_a_removable_entry() {
        let source = include_str!("../../../specs/ddmin.spock");
        let program =
            spock_types::load_all("ddmin.spock", source, Some("ddmin_stateful")).expect("DDMin");
        let options = ProveOptions {
            timeout: Duration::from_secs(1),
            no_cache: true,
            workers: 1,
            ..Default::default()
        };
        let enc = encode_for(&program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| {
            task.label == "ConcreteState::complement_miss preserves ConcreteState::one_minimal"
        });
        let results = solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool");
        assert!(
            matches!(results.as_slice(), [VcResult::Failed(f)]
                if f.kind == ObligationKind::StepInductive && f.cti.pre.is_some() && f.cti.post.is_some()),
            "expected a decoded counterexample, got {:?}",
            results.iter().map(|r| r.progress_outcome()).collect::<Vec<_>>()
        );
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn large_sequence_products_can_overflow_during_subset_selection() {
        check_large_products(
            "ddmin_dual_minimal",
            &[
                ("ConcreteState::subset_hit", 2),
                ("ConcreteState::subset_miss", 2),
                ("ConcreteState::complement_hit", 2),
            ],
        );
        check_large_products("ddmin_stateful", &[("ConcreteState::complement_miss", 3)]);
        check_large_products("ddmin_monotone", &[("ConcreteState::subset_hit", 2)]);
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn sequence_overflow_witnesses_are_checked_without_a_length_sample() {
        // Concatenating an empty sequence preserves the length but the
        // product no longer takes its length directly from a state field.
        let source = include_str!("../../../specs/ddmin.spock").replacen(
            "let l = self.best.len();",
            "let l = (self.best ++ []).len();",
            1,
        );
        let results = ddmin_overflows(
            &source,
            "ddmin_monotone",
            &["ConcreteState::subset_hit"],
            Duration::from_millis(1250),
        );
        assert_no_short_overflows(results);
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn sequence_validation_rejects_impossible_abstract_overflows() {
        let source = format!(
            "type Unused;\n{}",
            include_str!("../../../specs/ddmin.spock").replacen(
                "let l = self.best.len();",
                "let l = (self.best ++ []).len();",
                1,
            )
        );
        let program =
            spock_types::load_abstract("ddmin.spock", &source, Some("ddmin_monotone")).unwrap();
        let enc = encode_for(&program, Solver::Z3).unwrap();
        assert!(!enc.abstract_sorts.is_empty() && enc.search_preamble.is_some());
        let results = program_overflows(
            &program,
            &["ConcreteState::subset_hit"],
            Duration::from_millis(1250),
        );
        assert_no_short_overflows(results);
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn sequence_validation_includes_constants_in_the_preamble() {
        let source = format!("type Unused;\n{}", include_str!("../../../specs/ddmin.spock"));
        let program =
            spock_types::load_abstract("ddmin.spock", &source, Some("ddmin_monotone")).unwrap();
        let enc = encode_for(&program, Solver::Z3).unwrap();
        // Simulate a solver model inconsistent with a definition, while
        // satisfying both the assumptions and the negated goal.
        let wrong = enc.preamble.replace("(assert (= c_0 32))", "(assert (= c_0 31))");
        assert_ne!(wrong, enc.preamble);
        let mut session = Session::start(Solver::Z3, Duration::from_secs(3), false).unwrap();
        session.send(&wrong).unwrap();
        let sat = session.check_sat();
        assert!(matches!(sat, Ok(CheckSat::Sat)));
        assert!(model_confirms(&mut session, &wrong, "(assert true)", "(assert true)"));
        assert!(!model_confirms(&mut session, &enc.preamble, "(assert true)", "(assert true)"));
        let (answer, _) = crosscheck_abstract_unsat(
            &enc,
            &mut session,
            "(assert true)\n",
            "(assert true)\n",
            sat,
            false,
        )
        .unwrap();
        assert!(matches!(answer, CheckSat::Unknown(_)), "{answer:?}");
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn sequence_validation_requires_one_assertion_per_line() {
        let mut session = Session::start(Solver::Z3, Duration::from_secs(3), false).unwrap();
        assert_eq!(session.check_sat().unwrap(), CheckSat::Sat);
        for bad in
            ["  (assert false)  ", "(assert true true)", "(assert true) (assert true)", "(assert)"]
        {
            assert!(!model_confirms(&mut session, "", bad, "(assert true)"), "{bad}");
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn sequence_validation_covers_search_inside_recursive_folds() {
        let source = r#"
fn has(xs: Seq<Int>, x: Int) -> Bool { exists i in 0..xs.len() { xs[i] == x } }
fn combine(x: Int, acc: Int) -> Int { if has([x], 1) { 1 } else { acc } }
fn fold(xs: Seq<Int>, i: Int) -> Int {
    if i == xs.len() { 0 } else { combine(xs[i], fold(xs, i + 1)) }
}
struct State { xs: Seq<Int> }
impl State {
    action init() -> State { State { xs: [1] } }
    action next(self) -> State { self }
    fn ok(self) -> Bool { fold(self.xs, 0) < 1 }
    fn empty(self) -> Bool { self.xs.len() == 0 }
}
model m { init = State::init; next = State::next; invariants = [State::ok, State::empty];
    inductive = [State::ok, State::empty]; deadlock = false; }
"#;
        let program = spock_types::load_all("fold.spock", source, Some("m")).unwrap();
        let options = ProveOptions {
            no_cache: true,
            timeout: Duration::from_millis(1250),
            ..Default::default()
        };
        let enc = encode_for(&program, Solver::Z3).unwrap();
        assert!(enc.search_preamble.is_some());
        assert!(
            enc.preamble
                .lines()
                .any(|l| l.starts_with("(define-fun-rec ") && l.contains("(spock_has_int "))
        );
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).unwrap();
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        let task = tasks
            .iter()
            .find(|t| t.kind == ObligationKind::InitInductive && t.target == "State::ok")
            .unwrap();
        assert!(!task.body.contains("(spock_has_int "));
        assert!(
            !try_witness_early(&enc, &assumptions, task),
            "unchecked witness for {}",
            task.body
        );

        let mut session = Session::start(Solver::Z3, options.timeout, false).unwrap();
        // Z3 5.5 can report SAT but leave the recursive application
        // unevaluated. Accept SAT only if the model confirms that goal.
        session.send(&enc.preamble).unwrap();
        session.send(&assumptions).unwrap();
        session.send(&task.body).unwrap();
        assert_eq!(session.check_sat().unwrap(), CheckSat::Sat);
        let confirmed = model_confirms(&mut session, &enc.preamble, &assumptions, &task.body);
        let (answer, _) = check_restarting(&enc, &mut session, &assumptions, task, &options);
        assert_eq!(
            answer.unwrap(),
            if confirmed {
                CheckSat::Sat
            } else {
                CheckSat::Unknown("sequence search witness did not validate".into())
            }
        );

        let task = tasks
            .iter_mut()
            .find(|t| t.kind == ObligationKind::InitInductive && t.target == "State::empty")
            .unwrap();
        let (answer, _) = check_restarting(&enc, &mut session, &assumptions, task, &options);
        assert_eq!(answer.unwrap(), CheckSat::Sat, "[1] violates empty");
        // Z3 accepts both commands, but the validator must refuse this
        // noncanonical line even though the call is indirect.
        task.body.push_str("(assert true) (assert true)\n");
        let (answer, _) = check_restarting(&enc, &mut session, &assumptions, task, &options);
        assert!(matches!(answer, Ok(CheckSat::Unknown(_))), "{answer:?}");
    }

    #[cfg(not(target_family = "wasm"))]
    fn assert_no_short_overflows(results: Vec<VcResult>) {
        let mut unproved = 0;
        for result in results {
            match result {
                VcResult::Proved(_) => continue,
                VcResult::Error(e) => panic!("{e}"),
                VcResult::Unknown(_) => {}
                VcResult::Failed(f) => {
                    // idx < n <= max(2, len). Neither product can overflow
                    // for a short sequence, even with the extra increment.
                    assert!(f.cti.pre.is_none(), "invalid overflow witness: {:?}", f.cti.pre);
                }
            }
            unproved += 1;
        }
        // Both products can overflow. A rejected witness cannot prove either.
        assert!(unproved >= 2);
    }

    #[cfg(not(target_family = "wasm"))]
    fn ddmin_overflows(
        source: &str,
        model: &str,
        actions: &[&str],
        timeout: Duration,
    ) -> Vec<VcResult> {
        let program = spock_types::load_all("ddmin.spock", source, Some(model)).expect("DDMin");
        program_overflows(&program, actions, timeout)
    }

    #[cfg(not(target_family = "wasm"))]
    fn program_overflows(program: &Program, actions: &[&str], timeout: Duration) -> Vec<VcResult> {
        let options = ProveOptions { timeout, no_cache: true, workers: 2, ..Default::default() };
        let enc = encode_for(program, options.solver).expect("encodes");
        let assumptions = assumptions_smt(&enc);
        let (domains, _) = prove_total_maps(&enc, &assumptions, None, &options).expect("domains");
        let Plan { mut tasks, .. } = build_tasks(&enc, &domains, Scope::Full, &options);
        tasks.retain(|task| {
            actions.iter().any(|action| {
                task.label == format!("{action} evaluation well-defined: integer overflow")
            })
        });
        assert!(!tasks.is_empty());
        solve_tasks(
            &enc,
            &assumptions,
            None,
            QueuedObligations { retained: &[], tasks: &tasks },
            &options,
            &ProveProgress::new(&Silent),
            rayon::ThreadPoolBuilder::build,
        )
        .expect("solver pool")
    }

    #[cfg(not(target_family = "wasm"))]
    fn check_large_products(model: &str, expected: &[(&str, usize)]) {
        let actions: Vec<_> = expected.iter().map(|&(action, _)| action).collect();
        let results = ddmin_overflows(
            include_str!("../../../specs/ddmin.spock"),
            model,
            &actions,
            Duration::from_millis(1250),
        );
        for &(action, count) in expected {
            let failures: Vec<_> = results
                .iter()
                .filter_map(|r| match r {
                    VcResult::Failed(f) if f.label.starts_with(action) => Some(f),
                    _ => None,
                })
                .collect();
            assert_eq!(
                failures.len(),
                count,
                "expected {count} products to overflow for {action}, got {:?}",
                results.iter().map(|r| r.progress_outcome()).collect::<Vec<_>>()
            );
            // The products require billions of elements. A short decoded
            // vector would be a spurious witness.
            assert!(failures.iter().all(|f| f.cti.pre.is_none()), "{failures:?}");
        }
    }

    #[test]
    fn written_fields_detects_stutter_partial_update_and_fallback() {
        assert_eq!(written_fields("s_cur", 2, 3), Some(0));
        assert_eq!(
            written_fields("(mk_T_2 (T_2_f0 s_cur) (+ (T_2_f1 s_cur) 1) (T_2_f2 s_cur))", 2, 3),
            Some(0b010)
        );
        assert_eq!(
            written_fields("(mk_T_2 (T_2_f0 s_cur) (T_2_f1 s_cur) (T_2_f2 s_cur))", 2, 3),
            Some(0)
        );
        // Arbitrary non-constructor expression falls back conservatively to None (all written).
        assert_eq!(written_fields("(helper s_cur)", 2, 3), None);
    }

    #[test]
    fn read_fields_tracks_field_accesses_and_falls_back_on_raw_state_or_skolems() {
        let pred = NamedPred {
            name: "p".into(),
            smt: "(and (= (T_2_f0 s_cur) 1) (> (T_2_f2 s_cur) 0))".into(),
            skolems: Vec::new(),
            axioms: Vec::new(),
            choose_defined: Vec::new(),
            eval_checks: Vec::new(),
        };
        assert_eq!(read_fields(&pred, 2, 3), Some(0b101));

        // Passing `s_cur` directly to a helper function falls back conservatively.
        let raw = NamedPred {
            name: "p".into(),
            smt: "(fn_7 s_cur)".into(),
            skolems: Vec::new(),
            axioms: Vec::new(),
            choose_defined: Vec::new(),
            eval_checks: Vec::new(),
        };
        assert_eq!(read_fields(&raw, 2, 3), None);

        // Skolemized predicates (`choose`, `.min()`) fall back conservatively.
        let sk = NamedPred {
            name: "p".into(),
            smt: "(= (T_2_f0 s_cur) choose_1)".into(),
            skolems: vec![Skolem::constant("choose_1".into(), "Int".into())],
            axioms: Vec::new(),
            choose_defined: Vec::new(),
            eval_checks: Vec::new(),
        };
        assert_eq!(read_fields(&sk, 2, 3), None);
    }
}
