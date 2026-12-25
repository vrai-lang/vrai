# Symbolic proofs from the source alone

`propose.py` takes a source and the name of a model, and tries to prove the model for all of its states. No hint, table, option or
name is an input. Everything here is untrusted: a result counts only when `../prove.py` or `../../v11_rank/rank.py` has the
kernel check it and the audits pass.

This says nothing yet about how many models it covers. That is for a holdout that this lane has not seen.

## First look: 1 of 12

The conversion panel is 12 requests that finite checking already verifies, chosen by a fixed rule and not by this lane. At
`936d9b3ae`, policy `ed37591285515696`, before any rule here was made with the panel in view, **1 of 12 was proved Full**
([hosted run](https://github.com/vrai-lang/vrai/actions/runs/51756816767)). This is the only clean measurement on the panel. Since
then its failures have been read and rules were added because of them, so it is a development set. A later score on it is no
evidence of generality and has to stand next to this one.

| Request | Result | Why it stayed open |
|---|---|---|
| `history_idioms::revise_ready_step` | Full | |
| `lost_update::one_proc` | open | no bound for an integer: a step from an unreachable state overflows |
| `increment_locked::two_threads` | open | the same |
| `pcr_stages::five` | open | the same |
| `pcr_product::five` | open | the same |
| `two_phase::three_rms` | open | 120 CPU s used up. Its constructors have named arguments, which the clauses could not say |
| `ddmin::ddmin_dual_minimal` | open | one call of the writer reached its 60 CPU s |
| `token_bucket_rational::bounded_bucket` | open | a part of the state has more than 128 values and no term |
| `seat_reservations::first_booking_wins` | open | the state after a booking does not fit the skeleton |
| `keyed_log::tail` | open | the v1.1 loader: unresolved model entry |
| `init_order::m` | open | the v1.1 loader: unresolved model entry |
| `token_ring::lossy` | open | the v1.1 loader: unsupported declaration |

### After two rules made with those failures in view: 3 of 12, next to the first look of 1 of 12

At `419562e7a`, policy `f28a1b87135e5e89` ([hosted run](https://github.com/vrai-lang/vrai/actions/runs/51764303524)). The panel
was a development set by then, so this is no evidence of generality.

| Rule | Moved to Full | Did not move, and what fails next |
|---|---|---|
| Bounds for integers | `lost_update` | `increment_locked`: needs an equality that holds only at one control point, which is no bound. `pcr_stages`: the checker has no rule for `any k in 1..=EXPR` when the state decides EXPR. `pcr_product`: a step can still overflow when the 128 clauses are used up |
| Named arguments of constructors | `two_phase` | |

The other six are open for the reasons above.

## What it does

1. **Read** (`Request.lean`). What the claim can cover, the shape of the state, and a bounded sample of states that runs reach.
2. **Split** (`policy.splits`). One or two ways to split the state, chosen by its shape.
3. **Strengthen.** The declared invariants alone. If they are not inductive, more candidates:
   - what `init` requires of its choices, said of the state (`guards.py`)
   - the predicates that the source has
   - bounds for integers, from the numbers of the source (`bounds.py`, below)
   - linear laws of the sample (`laws.py`), and pairs of literals that exclude each other (`pairs.py`)
   - clauses from the counterexamples to induction, by the loop of [`../synthesis`](../synthesis/README.md)

   A candidate that a step does not keep is dropped.
4. **Cover.** Step properties, refinements and rankings. The claim is the one that leaves out least.
5. **Prove.** The kernel checks the certificate, and the audits decide.

## The rule for bounds

An `Int` is a checked 64-bit integer, so a step from a state that no run reaches can overflow, and a proof needs a bound. Take the
integers of the state whose type gives no bound: each field, each entry of a map for all of its keys, and the sums of two or three
fields. Take the numbers of the source: those that `init`, `next` and the invariants reach, the sizes of the finite types that are
keys, the values at the starts, and the neighbours of all these, because a guard may be strict. For each integer, alone and while
a listed control field has a certain value, offer the number that is the closest on each side and that no state of the sample
contradicts. If a step loses a bound, the next number is offered, and after a few of them none.

No bound is assumed. It is an invariant like any other, and overflow stays a possible outcome in the claim. Three controls hold it to
that: an integer that grows without end stays open, one that overflows after three steps is refuted, and the kernel refuses the
certificate of the guarded model for the one without its guard.

## Rules it keeps

- **One policy.** Every number is in `policy.py`, the same for each request. `DIGEST` binds all files that decide a proposal, and
  each receipt has it. A result counts for one digest.
- **The sample only suggests.** It guesses candidates and discards those that are false. No proof mentions it, and no candidate
  lists states or excludes a point. It does not come from the finite search of the CLI.
- **The sample is counted, not timed.** Steps through `init` and states have limits, so each machine gets the same sample. If the
  clock still stops it, the receipt has `sample_cut=yes`.
- **No pinning.** An operator without a rule leaves the request open.
- **The repository is closed** while a proposal is made. A hook refuses to open any file in it.

The limits are CPU seconds and still depend on the machine: 120 to propose, 600 to replay and audit, and 8,000 MB for each process.

## Entry point for the CLI

```python
request = propose.Request(graph, model)            # the bytes of surface_ast_dump, and the name of the model
receipt = propose.attempt(request, paths, name)    # `name` is only a directory below paths["out"]
```

`propose.setting([build, out, lean, dump, native])` makes `paths`. `native` is what `just native` made, and `build` is a library of
`../build.py`. With `prove_it=False` it stops at the proposal, in `proposal.json`.

| `outcome` | Means |
|---|---|
| `safe` | The kernel checked a proof and the audits pass. `scope` is `full`, or `projected` with the settings that are left out |
| `violation` | The kernel replayed a run that breaks the model |
| `open` | Nothing is known. `kind` and `detail` say why, and `first_failed` and `last_failed` what the writer could not close |

A caller must read `scope` too: `safe` with a projected scope is no Full result. `sample_all` says whether the sample had every
state that a run reaches. `origins` says how many invariants of the proof the source declares, and how many came from the init
rule, the bounds rule, the sample or the search. `discovery_cpu_s`, `replay_cpu_s` and `audit_cpu_s` are apart.

## Commands

```
just native BUILD OUT LEAN
just propose BUILD OUT LEAN DUMP TOOLS PATH.spock::model ...
just controls BUILD OUT LEAN DUMP TOOLS
```

Hosted, from `..`: `just hosted <branch> "auto"` runs the controls, and `just hosted <branch> "auto:PATH.spock::model ..."` takes
requests, one job for each. PATH is from the root of the repository. An open request fails its job.

## Controls

`controls.py` checks that a proposal cannot read the repository; that names, places, layout and comments change nothing; that a
shortcut for one name would show; that a broken step property or refinement is left out of the claim; and that weak, foreign and
overclaimed proposals prove nothing. `kernel` hands the certificate of one model to the kernel for a broken one, without the writer.
`partial` proves models from a sample of 40 states that is known not to have all of them. `settles` proves the models of `development/` and finds the violations of its broken ones.
These were written for this lane, so that they settle is no evidence of coverage.
