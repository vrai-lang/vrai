# Experimental symbolic responses with a state constraint

`just filtered BUILD OUT LEAN DUMP WRITER PATH.spock::model ...` uses the same arguments as
`just auto`. The inputs to each check are the requested source with its imports and a model
selection. Use `just filter-controls BUILD OUT LEAN DUMP WRITER` to test the proof boundary.
Both run from `v11_progress`.

This is an unsigned experiment for the certification driver. It earns **no coverage**.
The usual temporal claim leaves constraints open. The separate
[`Filter.Claim`](../../statement_v11/FilterStatementV11.lean) binds the constrained safety scope and reads every
property and the fairness from the same source. The driver declines step properties,
refinements, step constraints and symmetry. There must be a single weak or strong fairness
clause. An open result says nothing about truth.

With projection consent the experimental command can report this proof as
`FilterStatementV11.Claim`. The `response` field accompanies a projected safety result.
Its scope still names the constraints and omits properties and fairness. The selector
never retries an open constrained request as an unconstrained progress proof.

## Why a response must happen

* A safety proof supplies the shape of reachable states, an admitted start and the safety
  of the model, including its raw boundary checks. For progress, drop any extra invariant
  predicates. This avoids assuming that a condition proved on one program table holds
  on another.
* At every reachable state the raw fair action must run without errors. Every change it
  offers must be a step of the model **and** pass the state constraints. This sufficient
  condition is conservative. It gives a fair extension from each reachable state by taking
  a change whenever possible and stuttering forever if the action becomes disabled.
* For `leads_to(p,q)`, while `p` holds without `q`, the action must offer a change, and
  **every** change of the model must establish `q`. A suffix that never reaches `q` would
  stutter forever with the action enabled. Both fairness strengths rule that out.
  For `eventually(q)` the trigger is true everywhere. This rule can miss requests
  that require several steps.
* A companion `always(p ==> always(q))` requires that `p` implies `q` and that every
  change preserves `p` once true. All atoms must be defined, including those outside
  the triggering region. The proof establishes truth and fair continuation. It makes
  no claim that each antecedent is reachable.

[FilterHint](../FilterHint.lean) searches for the certificates. [FilterCheck](../FilterCheck.lean)
checks the table choices, joins the results to the safety proof and proves the claim. The audit
requires the source readers, induction and progress rules and excludes state closures, search
and writer modules.

## Development evidence

Of the 22 rows marked `constraints` in `requests.tsv`, the experiment proved
`async_termination_detection::four` under its original state constraint. Spock checked both
properties on 4,097 states. The symbolic proof covers quiescence and eventual detection
without enumerating those states. There are no per-model proof parts.

Five rows stopped at the refinement check and thirteen at reading the fairness or properties.
`ewd687a::mc` lacks a symbolic representation of a field. For `replicated_log`,
`stuttering` lacks the required single clause and `insufficiently_fair_a` failed the
admission check. These are first obstacles only.

The signal fixtures are tests and are excluded from those results. One lights a signal
before moving through 12,000 stations. The failures distinguish an action blocked by
the filter, an action missing from the model, a lost latch, endless deferral and
an action that only stutters.
