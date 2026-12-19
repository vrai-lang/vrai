# Experimental G4 family agreement

[Scope decision](https://github.com/vrai-lang/vrai/issues/549) after G3 round 3.
Only every-N safety enters G4. The production checker remains authoritative.
This step changes no signed claim.

## What the installed proof checks

[Family.resolve](../../formal/experimental/f0029/FamilyResolution.lean)
proves that production `Surface.Check.resolveModel` returns the selected
name, span and exact ordered entries for a direct model among uniquely
named declarations with unique setting keys in that model. It generalizes
the single-model loop argument from `FragmentRequests`. Other models in
the same file are allowed.

[Family.agree](../../formal/experimental/f0029/FamilyReaders.lean) relates
a selected experimental frame to that resolver and to the production
[translation readers](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean).
The input is one plain file, one atom domain, no extra bindings and no
assumptions. `Ready` checks uniqueness, pure-file and effect resolution,
unit construction and absence of handlers. The driver discharges these
conditions with an arbitrary list of labels, before choosing a size.
The conclusion includes the following facts.

* The named model and entry file coincide. The production checker starts
  its normal `Check.run false` on the specified model. The equality for
  `checkModelInfo` retains failures of that continuation.
* The first entry declares exactly the requested carrier, domain span
  and ordered labels. Their length is positive, their names are distinct
  and each is fresh against the parametric declaration inventory.
* At that starting state and any state with that same model, `Tr.entriesIn`
  yields the same entries in unit zero. The model is stateful. The init
  and next settings and `Tr.refPath` results include the original spans.
  `Reads.behavior` identifies the two resolution and definition table
  lookups on success of `Tr.behaviorOf`.
* `Tr.setting` and `Tr.listOf` give the full invariant expressions in order.
  `Reads.occurrence` preserves every index, including duplicates and missing
  indices. `Tr.deadlockOf` gives the same policy, including the default.
  `Agreement.keys_eq` justifies reporting the ordered owner/member pairs
  from the production resolver. `matches_iff` characterizes the probe's
  comparison by list equality.

[DriverUniversal](../../formal/experimental/f0029/DriverUniversal.lean)
uses [ParametricInput](../../formal/experimental/f0029/ParametricInput.lean)
unchanged. For every positive N, `agreedEverySize` gives `Exact`, `Result`
and `Family.Agreement` for the **same** checked input via uniqueness of
`produce`. The parameter varies only the chosen domain via `graphAt`.
`productionAnchor` uses `original` and `inputExact` to recover the raw
graph and selector, including label spans. The proof checks the carrier
against the requested family file. The driver audits the theorems and
reads the reported invariants through `Family.keys`. All three inputs
below use this one template.

This stops at extraction. It does not establish acceptance by `Check.run`,
preservation of the selected model through its passes, correctness of the
resolution tables, or equivalence of translated bodies. In particular,
production `trModel` can prepend `typeOk` to the user list. Agreement here
is about the user occurrences before that step. The existing experimental
safety result has no new production semantics guarantee.

## Evidence at the kernel boundary

| Source | Model and carrier | Anchor | Requests in order | Deadlock | Preservation obligations |
|---|---|---:|---|---|---:|
| tcommit | three_rms, RM | 3 | consistent | off | 3 |
| prepared | three_rms, RM | 3 | consistent, all_prepared, decision, votes | on | 7 |
| publish | workers, Worker | 2 | recorded | on | 1 |

The [record fixture](../../formal/experimental/f0029/record_family_cases.py)
adds three ordinary predicates and requests to `two_phase.spock`. The proof
is for that strengthened `prepared.spock`. The separate `tcommit.spock`
has one request. No model supplies Lean. The stock kernel reported only
`propext`, `Classical.choice` and `Quot.sound` for `agreedEverySize` and
`certified` on all three.

The `experimental-driver-modules` gate compiles
[FamilyControls](../../formal/experimental/f0029/FamilyControls.lean).
It checks a matching second model with requests x, y, x and rejects a
changed middle request, a permutation, deduplication and a different
model. These are reader checks, independent of action typing.
The `experimental-record-test` recipe exercises the installed driver.
The direct probe refused Worker on prepared and both publish collisions
(a function or parameter named w3 beyond the two-label anchor). Host
installation and end-to-end acceptance are separate from these checks.

## Incremental costs against 2d3f56be3

Three paired runs per input used the same surface dumps, cached input,
base and step modules, and shared module directory. Each pair ran the old
then new probe and universal templates serially via the lane wrapper and
stock Lean. All 36 invocations succeeded. Proposal and claim files matched
between versions. Times are median wall seconds per invocation. Peak is
the largest universal process resident size in MiB, rounded.

| Input | Probe old / new | Universal old / new | Peak old / new |
|---|---:|---:|---:|
| tcommit | 0.525 / 0.519 | 0.428 / 0.938 | 912 / 1101 |
| prepared | 0.529 / 0.537 | 0.442 / 1.482 | 913 / 1308 |
| publish | 0.512 / 0.446 | 0.430 / 0.759 | 912 / 1023 |

For one probe and two universal checks, the median differences imply
about 1.01, 2.09 and 0.59 extra seconds respectively. This is a warm
component estimate. It excludes install, generation and the rest of the
driver. One shared build took 0.56 s for production Model and 1.67 s
total for the three new modules. Recheck the largest proof first if
more passes are discharged by reduction.

## Remaining G4 estimate

This was the M1 forecast. See [checker acceptance](f0029-family-checker.md)
and the [revised estimate after the quantified update](f0029-family-update.md#remaining-g4-estimate).

The three surface dumps have 7, 13 and 4 implementation bodies. Counting
dictionary-valued `kind` tags recursively under each impl item's `body`
gives 92, 221 and 42 nodes. The union has 13 tags, with 122 paths, 74
binary operations, 56 fields, 23 structures, 20 methods, 17 indices,
10 unary operations, 9 sets, 8 quantifiers, 7 choices, 4 Booleans,
3 map constructors and 2 blocks. These counts size the observed inputs.
They do not measure rule coverage or the number of specialized visits.

Budget **132–292 further focused proof and integration checkpoints**
for a first every-N migration on this scope, subject to the risks below.
A checkpoint is one proof increment with local checks. The current step
needed separate resolver, reader, symbolic instantiation and control work.
Use four increments as a starting allowance for a comparable unit, with
additional passes for recursion, refusal cases and semantic preservation.

| Remaining work | Basis for the range | Checkpoints |
|---|---|---:|
| Checker state and resolution | 12 passes in `Check.run`, grouped into declarations, definitions, model lowering and pending/recursion work, 4–8 per group | 16–32 |
| Shared translation and semantic agreement | 13 observed body tags at 4–8 each, sharing proofs across all 355 nodes | 52–104 |
| Endpoint and F0028 obligations | State, init, next, generated type checks, ordered predicates and progress, 4–10 each including preservation and completeness | 24–60 |
| [SI-05](https://github.com/vrai-lang/vrai/issues/551) | Dependency theorem, specialization semantics, cross-engine matrix and mutation/CI work, 6–14 each | 24–56 |
| Production comparison and integration | Corpus, seeded fuzz, call-site and compatibility audit, independent and human review, 4–10 each | 16–40 |

These are planning ranges. Only the input sizes, obligations and costs
above are measured. One tag may require several rules. Re-estimate after
deriving table preservation and translating the first quantified update.
Previously unseen cases, disputed verdicts, or a change to the checker
can exceed the range. It excludes finite and fixed induction, a general
frontend replacement and time waiting for human approval.

SI-05 still requires a general theorem preserving values, faults, refusals
and verdicts for existing requests when adding unrelated well-formed
specializations. Keep isolated, combined, reordered, repeated and extended
runs across Rust, Lean and F0029 where applicable, including same-layout
Nat/Int, Bool/Int, nested conditionals and collections. Require detection
of a shared type stamp, lost narrowing and misplaced conversion, with
deterministic PR cases and generated nightly cases. No public exposure
or recovery deletion follows from this pilot. All
[G4 replacement gates](../F0029-evidence-producing-elaboration.md)
still apply, including the full differential and human review.
