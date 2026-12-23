# Checked state constraints

Experimental and unsigned. The v1.0 claim refuses every model that sets
`constraints`. This directory gives those models a kernel-checked meaning,
`SafeC`, and `../contract-design/SourceConstraints.lean` binds it to the slot
the v1.0 statement reserves. No driver imports any of it.

This is a new semantic revision. The signed v1.0 profile does not cover it, and
it needs its own human review before anything relies on it.

## What a claim says

`SourceDraft.ClaimC graph model scope constraints pending outcome` names the
constraint occurrences, derived from the source. Dropping or changing them
gives a different claim, which is false. `Full` means that nothing but the
constraints left the model. `Projected` lists what else did, such as fairness,
properties or `expect`, and says nothing about them. `expect` is never
evidence. The premise is a decoded graph. Neither parsing nor type checking of
the source is part of the claim.

`SafeC` with constraints asks for all of these:

* Some initial state is admitted.
* Every excluded initial state, and every excluded successor of an admitted
  state, still satisfies the invariants. A constraint cannot hide a failure.
* Every admitted reachable state is clean. Its deadlock check uses the raw
  successors. A state whose successors are all excluded is no deadlock, and a
  state without successors is one.
* A constraint that faults, or that no evaluator can read, admits nothing and
  excludes nothing, so there is no verdict.

Theorems in `ConstraintSafe.lean` and `SourceConstraints.lean`:

| Theorem | Says |
|---|---|
| `unconstrained`, `reduction` | Without constraints `SafeC ↔ F0.Canonical.Safe` |
| `claim_plain` | `ClaimC` with an empty slot is the v1.0 `Claim` |
| `filtered_nil`, `nil_filtered` | The nonempty rule with nothing to filter agrees too |
| `reserved` | `SafeC` is the draft's reserved `SafeC` where the frozen semantics answers at every raw reachable state. No model in the cohort meets that premise |
| `hidden_start`, `hidden_successor`, `no_start`, `unclean`, `failing` | Each failure above rules out `SafeC` |
| `exclusive` | No model has both verdicts |

## The v1.1 evaluator

No constrained corpus model can be read by the v1.0 evaluators alone.
`ConstraintEval.lean` adds the constructs they need. It is asked only at a
state where the frozen and canonical evaluators both give a gap, so a v1.0
answer always stands (`diagnostic_canonical`). Initialization falls back the
same way, once for the model.

Differences from the engine, each on the side of no verdict:

* **Excluded state that breaks an invariant.** The engine reports a violation.
  Here there is neither verdict, because no admitted trace reaches the state.
  This withholds a real counterexample. The search prints it.
* **Faults.** The signed `bindersWith` computes all binder domains before any
  body, so it can fault where the engine stops first. A fault rules out safety
  and is never reported as a violation.
* **Ambiguous names.** The engine picks a constructor by the expected type and
  the frozen `resolveName` takes the first of that name. A model that repeats a
  constructor, domain element, function or constant name is refused, by the same
  `Canonical.names` check that the v1.0.1 reader makes.
* **Types.** `Eval.bounded` lists the types with rules. The engine converts to
  `Nat` when it stores an element, and this evaluator does not, so a type that
  mentions `Nat` at any depth is a gap here, even for an empty collection. This
  holds for the state a constraint reads and for what an action returns. A
  constrained model with such a constant is refused. The v1.0 evaluators have
  their own `Nat` rules, and their answers stand.
* **Floats** are kept only as integers of magnitude up to 2^24. Others are gaps.
* `step_constraints` and an empty list of constraints are refused.

The stock engine refuses ghost fields and struct patterns in `let`. The two
`escrow_ghost` results therefore have no engine reference.

## Limits

* **Not compared across the corpus.** Nobody has run this evaluator against the
  canonical one on the unconstrained corpus models. The evidence for it is the
  controls, small fixtures checked against the engine, and the engine's state
  counts. Three reviews found false `Safe` results from its rules: value order,
  ambiguous constructors, and `Nat` in empty collections. The kernel and the
  audit had accepted claims of the first two kinds. The kernel checks a proof
  against these definitions. It cannot tell whether they match the engine.
* **State count.** A closure costs seconds of kernel time per group. Of the 35
  models v1.0 refused for their constraints, seven could be `Full`. Three of
  them, `sailfish` (109,604 states in the engine), `lamport_mutex` (724,274)
  and `boulanger` (7,866,982), are out of reach this way and also use
  constructs the evaluator lacks. They need an inductive proof.

## Checking

An untrusted search writes the states and hints. Lean then proves the initial
states, each group of 16 states and the final claim in separate processes. The
last one repeats the statement and the source graph, and audits both roots for
standard axioms, legacy constants and imports, and any dependency on a search.
`ConstraintControls.lean` holds the negative controls for the `.spock` files
here.

```
just all OUT LEAN DUMP   # pins, build, controls, corpus, ledger comparison
```

`OUT` must not exist. `CONSTRAINT_WORKERS` sets the parallel proofs (default 4).
A proof can need up to 11 GB.

## Results

`constraints.tsv` has a row for each of the 37 corpus models that set
`constraints`, with the reason where there is no verdict. Eleven have one, four
of them `Full`. The target was five. The engine column is its count of distinct
states.

| Model | Scope | Outcome | States | Engine |
|---|---|---|---|---|
| `escrow_ghost::conserved_escrow` | Full | Safe | 15 | refuses ghost fields |
| `protocol_frames::bounded_telemetry` | Full | Safe | 8 | 8 |
| `find_highest::mc` | Full | Safe | 742 | 742 |
| `fifo::three_messages` | Full | Safe | 3,864 | 3,864 |
| `replicated_log`: `exec_fair`, `stuttering`, `insufficiently_fair_a`, `insufficiently_fair_c`, `effectively_false_a` | Projected | Safe | 1,363 each | 1,363 each |
| `escrow_ghost::leaked_fee` | Projected | Violation | trace of 3 | refuses ghost fields |
| `protocol_frames::unchecked_drift` | Projected | Violation | trace of 3 | same invariant |

The five `replicated_log` models share one state machine and differ in the
fairness and properties that the projection omits. They are five claims and one
state space. The engine reports a failed temporal property for `stuttering`,
`insufficiently_fair_a` and `insufficiently_fair_c`. `Safe` here says nothing
about that.
