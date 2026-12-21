# B1 feasibility for F0029 and #602

**Decision requested at CP4.** Keep the symmetric comparison and the ordinary
worklist proof. Budget the source theorem and the installation separately.
The earliest remaining integration risk is a profile-specific Scope binding
with a generated range check and enabled deadlock checking. The earliest
language risk is faithful resolution of lexical bindings and nested
arguments on the actual producer schedule.

This experiment is downstream of `cd26ecc94`. It changes no producer,
checker, B0 module, installed selection or receipt. There is no B1
certificate here. B0 acceptance, independent review and human approval
remain separate. The baseline design is
`docs/research/f0029-b1-design.md` at `ee875956e`. The readiness analysis
is `docs/research/f0029-die-hard-readiness.md` at `a3a83e231`.

## Reproduction and evidence

Use this directory's [justfile](justfile) in the following order. Supply
absolute paths. `install` is a matching B0 experimental installation,
`out` is a fresh private output directory outside the tree, `lane` is the
deployed lane_lean.py, `lean` is stock 4.37.0 and `lib` is the merged
compiled library at the B0 pin, including SurfaceQuote, RustSearchQuotation
and B0V1Inventory. The scripts never build Rust. Each Lean module gets its
own guarded single-worker process. Keep the output path distinct from
the library. The probe recipe refuses colliding module names. An early
diagnostic called Raw shadowed F0029's Raw.olean on the local search path
and subsequent imports hit the RSS guard. Use B1Raw and a fresh directory.

| Recipe | Arguments | What to review |
|---|---|---|
| `capture` | install out | 40 fresh single-file roots, 38 executed comparisons and two out-of-range parser refusals. Each successful capture retains source, graph, IR, public result and VM events. |
| `raw` | lane lean lib out | Original ten component checks and per-slot comparisons for 26 roots, plus the profile 0 refusal and an admitted control. The file terms.txt retains both next actions and both predicate lists. |
| `normalized` | lane lean lib out | Operational proof, 35 comparisons at depth 32, a separate 40-arm depth sweep, regroupings, mutations and fault controls. |
| `ordinary` | lane lean lib out | Actual checker acceptance, duplicate and indirect calls, cycle controls and kernel comparisons on five roots including Die Hard. |
| `range` | lane lean lib out | Separate range and sort kernel equalities at 64, 256, 1,024 and 4,096 values. |
| `policy` | lane lean lib out | Seven diagnostic traces, including the two additional simultaneous failures. |
| `profiles` | lane lean lib out | Conditional row interface, both module instances and compiled dependency walks. |

The [unchanged source](../../../spock/specs/die_hard.spock) has 1,209
bytes, SHA-256 `6538cac8140ca5a99eb225a1aac9dc9526860570fcf912db02e4b9f5b4cbb8d7`.
The final local run used the retained OPS-96 executables. The spock digest
was `52d1d1e6d8067f029db2fe91ba9f419a7405f703984915a4581ecd149296fdbb`
and the surface_ast_dump digest was
`bd77e94a508a2be27cdb5da20a3243b6ba911bb716887b0af9ec70f54e0ac4e9`.
[capture.py](capture.py) checks the input event, the executed program
against the IR event, the continuation flag, and public against tagged
rows for the replay probes. Diagnostic invocation IDs are local labels.
This run exercises ordinary VM search with the frozen child options.
It does not attest a build or run the installed strict provider.

Die Hard exited 12 after generating 73 states, 14 distinct. The seven
chronological rows were (0,0), (5,0), (2,3), (2,0), (0,2), (5,2), (4,3).
The named request is State::not_solved at occurrence 0, physical slot 1.
Both bounds share slot 0. The last state still expands to six candidates.

## CP1 and CP2. Where equality fails and what the proof repairs

[B1Compare](B1Compare.lean) loads the captured IR, checks #608, runs the
ordinary checker, and compares the public proved lift directly against
`Machine.produce`'s `core.model`. A comparison with the recording front end
would miss the binary choice shape. All 26 baseline cases produce ready
cores. [B1Raw](B1Raw.lean) asserts each exact failure set.

| Minimal roots | Original check | Explanation |
|---|---|---|
| die_hard | next only | One six-child action against five right-associated binary joins. All six paired arms pass separately, including the pours. Mode, deadlock, assumptions, init, both invariants, constraints, step constraints, step properties and terminal match. |
| bare, arms1 | pass, next | The executed lift retains a singleton choice. ModelResolve.pack returns its only child. The two payloads compare equal. |
| arms2, arms3, arms6 | pass, next, next | Two children agree. Larger flat lists differ from the binary shape. |
| arms40 | next | Forty alternating returns form one flat choice in the lift and 39 binary choices in the produced core. |
| arms_left, arms_right | pass, pass | Explicit left and right nestings of the same three ordered arms survive both routes. |
| call_guard, call_pred | next, invariants | A pure conditional with min calls and a non-strict comparison appears in a requirement or a predicate. At x=0 the check passes. At x=1 the VM reports deadlock or S::inv respectively. |
| lt, gt, le, ge | pass, pass, invariants, invariants | The lift has le. The structural emitter has negated reversed lt, including the operand exchange for ge. |
| single_let, single | pass, next | A leading staged min call can shed aliases. The same call under a pair cannot use the old leading-let rule. |
| nested, later, nested_let, later_let, chain | next | Staged actuals appear under another argument or helper. Moving only the outer call to a let is insufficient. |
| shadow, lexical, formal, capture | pass, pass, next, next | Ordinary action shadowing works. The last two combine binding with a staged function under a record. A formal can be shadowed and an actual can refer to a caller name also used by a formal. |

**Singleton regression.** With B1Choice and B1Equiv at `5af9dc65c`,
the new B1Controls failed with `arms1 failed normalized comparison`.
The kernel confirmed `exactCheck = false` on the quoted singleton.
The fixed [B1Exact](B1Exact.lean) proves true on byte-identical graph
and IR, and also proves both conditional comparisons. The singleton
IR file has SHA-256
`96da5d103280aa69a83fffdf208dd52a174b6188914a43ce8a87fbc3cead4720`.
The normalized test pairs every IR with every produced core within
each group (bare and singleton, then flat and both nested triples).
It also rejects deletion, duplication or substitution of the sole arm.
These pairings test lowering equivalence alone. They confer no packet
or source identity.

With the same strict engine flags and original limit 127, profile 0
admits bare in engine-linked mode. On unchanged Die Hard, classifyInput
returns the rank-6 declaration refusal for min at bytes [315,378) and
admitted returns none. Successful comparison leaves this gate intact.

[B1Choice](B1Choice.lean) rewrites both sides under the defined names.
It descends into scalar contexts, evaluates the initializer in the old
scope and uses the proved capture-avoiding alias pass on the new chain.
The le law covers non-integer values and errors as well as integers.
Action normalization concatenates nested choice branches, without
distributing a binding or requirement across the choice. The regroup
lemma unwraps exactly one surviving arm and keeps an empty list as an
empty choice. Together with the append law this preserves order,
duplicates, empty expansions and the disjunction of faults.
At depth zero the subtree stays intact. Retain strict `require e;`. Defer
action conditionals and short-circuit conjunction and disjunction.
The scalar conditional inside min is included.

**Depth 32 is incomplete.** In arms40 the written choice and return
have action depth two. The VM exited 0 with 81 generated states and
two distinct states. From each state the lift and produced core, before
and after normalization, yielded all 40 candidates in alternating
order with a clear fault bit. Comparison failed at depths 32 and 37
and passed at 38, 39 and 40. At 38 the parent still extracts the arms
of the last untouched choice. Its leaves need no scalar rewrite.
Depth 40 visits the entire spine including the final return.
[B1Feas.depth_boundary](B1Exact.lean) kernel-checks the pair
`(false, true)` at 32 and 40 on the same loaded IR and ready core.

This false negative leaves the conditional soundness theorem intact.
Before freezing, bound comparison by the actual emitted shapes on both
sides or prove a sufficient source-derived bound accounting for the
binary expansion of each choice. Written action depth alone fails here.
Keep #608 independent and retain the depth-32 failure as a control.

[B1Feas.comparison](B1Equiv.lean) requires the order gate, mkCx,
liftModel at liftFuel and modelEq on both normalized models.
`ModelEquiv` equates evaluations at every state and state pair, including
the ordered predicate results, assumptions, constraints, step properties,
terminal, config, policy, initial and successor lists and both fault bits.
The theorem also transfers SafeC both ways between lift and produced
model using safeC_iff. Only the direction IRSafe to SafeC follows through
lifted_safe. No fairness or event-position equivalence follows.
[B1Feas.die_operational](B1Exact.lean) checks ordinary acceptance,
the continuation gate, load, actual production, readiness and that
pointwise conclusion for the quoted graph and IR. The kernel reduces
the same comparison used in the diagnostics. Graph export, capture,
decoding and quotation still connect these typed inputs to bytes.

[B1Controls](B1Controls.lean) rejects swapped arms, an omitted arm and
a duplicated arm in place of another. An unused bind leaves normalized
modelEq true but fails #608. The kernel checks a nested choice containing
empty lists, repeated candidates, a disabled branch and an enabled
overflow. The VM and both evaluations exercise the boundary directly.
The exporter emits the minimum signed integer as a single negative Int
node, and minus the positive maximum as Neg over a positive child.
The minimum computed by subtraction agrees. A magnitude one beyond
either endpoint is refused before execution. Enforce the fit test on
the actual syntax, including every existing child.

## CP3. Ordinary acceptance and kernel costs

[B1Feas.worklist](B1Work.lean) proves a sufficient condition for the
real markRecursion pass to return the same checker state, for any
callable enumeration. The certificate checks every reference key,
including function keys. This is stronger than the action-only pass and
is appropriate for the proposed acyclic fragment. It consumes one round
per queued edge, expands a callee once, refuses a return to the root and
charges one final empty pop. [B1Ordinary](B1Ordinary.lean) reduces the
ordinary checker up to this pass, rewrites map lookups through insertion
laws to avoid opaque String.hash, splits on keys, and reduces the
remaining worklist in the kernel. The same tactic handles both graphs.

* State::next has [min, min]. Two rounds fail and three suffice. The
  second pop visits an already seen key. In the other graph S::next
  reaches cap, then min. Direct and indirect returns to the action
  fail both the certificate and the actual checker pass.
* A successful packet tactic does not establish ordinary checker
  completeness. The pending-declaration proof for Machine.produce
  is also separate. Still prove that minimum-rank pending helpers
  resolve, earlier resolutions survive extension, and the final order
  follows the original keys. A program-specific proof is a stop.

Local wall time, process CPU and peak resident bytes below include
imports and kernel checking, with a prebuilt base. Each measurement
uses a fresh process, without host acceptance. The 40-arm follow-up
remeasured B1Exact and retained the ordinary and range timings.

| Module | Wall s | CPU s | Peak bytes |
|---|---:|---:|---:|
| B1Ordinary, both graphs | 12.621 | 12.565 | 1,155,645,440 |
| B1Exact, five roots including both depth checks | 1.512 | 1.463 | 1,296,515,072 |
| B1Range, 64 | 0.219 | 0.181 | 260,784,128 |
| B1Sort, 64 | 0.218 | 0.186 | 263,225,344 |
| B1Range, 256 | 0.329 | 0.266 | 293,650,432 |
| B1Sort, 256 | 0.324 | 0.232 | 283,623,424 |
| B1Range, 1,024 | 0.655 | 0.574 | 426,377,216 |
| B1Sort, 1,024 | 0.545 | 0.531 | 400,867,328 |
| B1Range, 4,096 | 2.195 | 2.168 | 983,187,456 |
| B1Sort, 4,096 | 1.819 | 1.790 | 868,417,536 |

[B1Range](B1Range.lean) checks makeRangeSet from zero through width
minus one against every expected value. [B1Sort](B1Sort.lean) separately
checks sortVals on the ascending interval, the actual order fed to
canonSet. Both use decide +kernel. The range-inputs recipe specializes
the two 4,096 files at the three smaller widths. One process per equality
includes startup and imports. The original 4,096 run took 2.14 and
1.80 seconds respectively. These single samples cannot establish a
growth rate. Sorting is insertion-based. Reverse permutations and
repeated range checks across an entire cover remain unmeasured.
Keep 4,096 as a candidate aggregate bound, subject to the independent
4,097 exclusion test and an installed high-width measurement.

## CP4. Replay boundary

[B1Policy](B1Policy.lean) checks existing functions on one chronological
row list per run, using readRows and sourceRows, reversing only coreRows.
The named checks are replayB at occurrence i, replayNamedInvC at physical
slot j, Finite.accepts and SourceSem.checkReported. The last combines
independent replay with engineNames. The following are executable
observations. The issuance column is a proposal for an isolated v1.

| Root and VM exit | Last expansion (candidates, fault) | Replay observations | v1 disposition after all other gates |
|---|---|---|---|
| die_hard, 12 | 6, false | All four named checks pass at i=0, j=1. | Named violation only. No global deadlock conclusion. |
| both, 12 | 0, false | At (1,0) the invariant is false and the enabled expansion is empty. All four name the invariant at i=j=0. Both deadlock replays fail. | Permit the matching named replay. Do not report a second verdict or infer that the state has a successor. |
| require, 11 | 0, false | Same path and empty step with a true invariant. Both finite and source deadlock replays pass. Named checks fail. | Retain the engine deadlock and withhold scalar issuance. A deadlock-only certificate requires its own reviewed outcome. |
| enabled and mixed, 150 | 1, true | A success survives alongside overflow, in opposite arm orders. Source and finite checks diagnose a step fault. | Neither safety nor a named violation. No receipt. |
| only, 150 | 0, true | Enabled addition overflows with no successful sibling. | Fault, never a deadlock. |
| conflict, 12 | 0, true | The public invariant and tagged InvariantViolated both name S::inv. Translated replay passes. Final expansion faults. IR replay, Finite.accepts and checkReported reject the name. | Withhold. Never accept on a translated replay plus engine name alone. |

The capture checks the conflict variant and name in each channel.
Changing one of the four fields at a time after execution, keeping
the trace and exit 12, passed the old checks at `5af9dc65c`. Each
mutation now fails its channel's assertion.

For the paired overflow control, x starts at zero. A true requirement
executes MAX + (1 − x). Flipping just the guard disables that arm and
leaves one success with a clear fault bit, exit 0. A fault stops the
safety proof even when there is a candidate. The pair of observations
cannot locate the first fault, distinguish its identity, count yields
before it, or implement prefix-sensitive enabledness. An ordered event
proof is necessary for those guarantees, for changing continuation
admission and for claiming VM first-error agreement. A successful named
replay validates the supplied trace and diagnosis, without asserting
search minimality or agreement on an arbitrary competing fault.

## Integration decision for separate branch interfaces

1. **Frozen provider, cd26ecc94.** Keep the installed B0 library, route,
   selector, claim types, mandatory list and signed inputs isolated.
   `RustSearchInputs` fixes Observed, Scope.Bound and checkLowering.
   `RustSearchValidation` uses checkLowering_sound in its closure arm.
   Never add a scalar alternative or an import to either module. The
   branch contributes new downstream modules only. Compare the original
   library and dependency inventories byte for byte before any rollout.
   Keep G8 and G9 on their own heads. Audit the new provider separately.
2. **Deadlock integration, a8dd87b00.** Retain the effective mandatory
   list and policy checks. Its Rust parent withholds enabled invariant
   failures and restricts closure. Its Lean Observed and decoder refuse
   an enabled invariant. Blocked.Replay, Blocked.translated and the
   exit-11 reply concern an actual deadlock. Its recording-dependent
   RustScalarAlign, Links and Established do not belong in the structural
   path. Stage only the reviewed scalar closure and named cases using
   the exact written policy and effective bit. Preserve refusals for
   unsupported modes, terminal exemptions and disagreement.
3. **Ordered evaluator, b521fe3f3 and #608.** A stream retains more
   information than the present list and bit. Do not exchange evaluator
   libraries underneath a frozen proof. Keep the executed-program check,
   the packet-byte and executed-IR comparisons, both provider checks
   and refusal for either polarity even after substitution. Require
   the enabled-through-bind and refinement checks of a8dd87b00 before
   installation. A later event migration needs a separate equivalence
   proof for every observation it exports. This probe uses the B0 IR.
   It neither enables binds nor tests the other branch's binary.

The scale path in `docs/research/f0029-scale.md` at `5df703b55`
is orthogonal. Keep the chunk scan, widths, source starts and per-row
checks, and recombine them on exactly the same ordered cover. Port the
`validates` conclusion to the same indexed row interface before changing
chunking. No scaling result transfers to these scalar traces.

### How the row boundary fits

[FeasRows](FeasRows.lean) is a compile probe for the varying lowering
premise. A Profile contains a test and its forward safety theorem.
Compared requires continuationFree independently. The load proof tracks
the program through constant initialization. Generic closure consumes
CoverOK. Generic named requires both raw and translated replay on the
same rows. [B0RowProbe](B0RowProbe.lean) consumes the original Inputs
plus order evidence. [B1RowProbe](B1RowProbe.lean) fixes the normalized
test and also retains pointwise agreement. No caller-supplied profile
can serve as an issuer. These lemmas provide only parts of RowEvidence.

For implementation, keep the common definitions in a new lower module.
The B0-facing instance belongs in a new downstream B0 module, with no
back edge. Leave the existing installation on its original path. The
B1-facing instance imports normalization separately. Pin each record by
module constant in the provider theorem and check its compiled ownership.
Never deserialize one or existentially quantify over a successful profile.

* Complete the profile with the observation check and proof, exact
  admission relation and soundness, independent binding and layout
  agreement, and lowering test and transfer. Use a common typed input
  indexed by the profile, packet and model. Keep context load,
  continuation eligibility, same graph and model, unique produced core,
  ready and engine mode mandatory. For B1 the supplied model is that
  core's model. Attach the independent grammar, budgets, ordinary
  acceptance and universal derivation outside the row theorem.
* Keep one generic row proof for the new library. Share the existing
  decoding, coreRows, sourceRows, SameRows, IR cover and replay facts,
  typed tree permutation, Finite.certify, source closure and replay
  theorems. Require nonempty, distinct, correctly counted closure with
  all enabled obligations. For failure require the actual chronological
  trace, clean prefixes, final fault checks, namesSlot, binding.reads,
  occurrence, slot, engine diagnosis and the exact same mapped rows.
  Neither a successful lift nor the profile's transfer proves origin,
  scope, source semantics or an adverse verdict.
* Resolve all request occurrences, including duplicates. For bounded
  fields in declaration order, derive the single conjunction in the
  produced core, compare its term and bind the individual sites. Offset
  δ is 1 exactly when that prefix exists. Use i for request, occurrence
  and IR list position, and j = δ + i for the predicate slot. Check
  representability before addition and exact equality at the parent.
  Preserve written versus default policy and export Outcome.Agrees for
  both polarities. Test reversed bounds with the same truth values,
  reordered true requests, a forged offset and a policy-only mutation.
* Keep `Run.verified` as the only gate. A separate proposed
  `vrai.b1-source/1` uses `vrai.b1-search/1` and
  `vrai.b1-search-claim/1`. Select by sealed installation and independent
  source classification once. Only grammar exclusions advance to the
  next eligible provider. Never retry on exhaustion, a mixed identity,
  missing evidence, failed proof or disagreement. Bind packet version,
  issuer, capture digest, invocation, source, settings, binary identities,
  sites, executed IR and result through quotation, second read, process
  output, and staged byte checks on both sides of verification.
* Require positive whole exchanges on both historical pins, then cross
  them in both directions. B0 packet /1 uses a contract-bearing claim /2
  for the versioned provider. The deadlock pin's packet /2 uses claim /2
  only for deadlock and omits contract. Reject foreign packets and also
  crossed otherwise-valid replies on native packets. Keep both historic
  /1 paths on their original pins. Test the third envelope against both
  old versions in both directions. These are remaining installed tests.

[B1FeasAudit](B1FeasAudit.lean) walks compiled constants and owners and
the separate transitive import graph. Zero forbidden Tr or Verify hits
in every row. The printed theorem axioms were propext, Classical.choice
and Quot.sound. This is a local dependency check on the probes, separate
from a reviewed statement, alias-aware D1 or an installed audit.

| Root | Constants | Modules |
|---|---:|---:|
| die_operational | 16,463 | 2,373 |
| comparison | 10,617 | 2,296 |
| Rows.fromComparison | 10,625 | 2,370 |
| Rows.fromInputs | 12,953 | 2,368 |

## Revised v1 budget and decision gates

**Estimate after this investigation.** Reserve 34 further checkpoints
if approved. The previous 32 included two diagnostics, now covered here.
Keep 18 for the independent theorem and three for measurements and
freeze. Increase the installation block from nine to 13 for isolation
of the row proof, enabled-policy checks across both parents and the
three-way exchange tests. This is a planning estimate. It excludes
external review, queue time and any change to the event semantics.

Estimated additional Lean lines use the design's identifiers. The
864 Lean lines in this directory include diagnostics. Do not count them as
finished production proofs. Rust integration and controls consume time
within the installation block but are excluded from the line counts.

| Scope | Remaining Lean lines | Reason for the estimate |
|---|---:|---|
| A, C1, I1, I2, J | 1,770–3,000 | Shared grammar and costs, state, production, initialization, alignment, fuel, both safety directions and executable result. |
| C2, D, E | 820–1,590 | Bounds 180–350, arithmetic and comparisons 450–850, scalar conditional and negation 190–390. The le rewrite does not prove source fault correspondence. |
| F1, G1, G2 | 820–1,500 | Lexical scope 170–300, pure argument staging 370–650 and declaration scheduling 280–550. A second helper using those rules should need no new proof. |
| F2, H1, H2 | 460–830 | Partial simultaneous writes 180–300, requirements and block lets 110–210, ordered choice 170–320. Adding a seventh arm should add no proof. |
| B, K1, K2 | 750–1,550 | Admission 450–900, domain agreement 200–400 and generalizing ordinary packet reduction 100–250 after the worklist result. |
| Shared validation and K3 | 400–830 | Separate and harden the row and normalization interface 250–500. Transport and quotation 150–330. |
| K4, K5 | 470–1,050 | Enabled named replay 220–450, issuance, projections and audits 250–600. |

The independent theorem subtotal is **3,870–6,920**. Installation adds
**1,620–3,430** for a total of **5,490–10,350**. Of the language subtotal,
2,100–3,920 covers the listed constructs. Deferred action conditionals
and Boolean short-circuiting would reopen E and H1. Do not infer a price
for sets or nested action calls from a pure helper. Keep those out of v1.

| Future checkpoints | Required result before advancing |
|---|---|
| 1–4 | Freeze the independent grammar, semantics, source costs, exact exclusions and Boolean embedding. First try an isolated Scope binding with bounds in slot 0, an enabled named request in slot 1, and altered order and policy controls. Fail early if exact agreement requires changing B0. |
| 5–8 | Close the scalar value, bound, checked arithmetic and lexical lemmas. Exercise a shadowed staged actual and an unused failing argument. Keep the 4,096 and 4,097 boundary checks separate from execution. |
| 9–11 | Derive helper staging and progress for arbitrary acyclic declaration permutations. Require a nested call with aliases and no handwritten schedules. |
| 12–14 | Close pre-state reads, partial writes, strict guards and ordered choices including the mixed-fault cases. |
| 15–18 | Assemble the universal source theorem with only independent eligibility and ordinary acceptance. Derive actual production, readiness, ordered requests, policy, both safety directions and the exact replay obligation. |
| 19–22 | Finish the independent classifier, domain proof and reusable ordinary worklist discharge on fresh captures. Exercise both prefix lengths and duplicate requests. |
| 23–26 | Complete the common indexed rows, fixed instances and new schema. Reproduce unchanged B0 results and inventories. Reject foreign sealed packets and foreign otherwise-valid replies in both directions. |
| 27–31 | First end-to-end reuse milestone. One fresh eligible safe sibling and unchanged Die Hard reach the installed gate on the same provider theorem with no per-program proofs. Run the full refusal, fallback, policy, fault, #608, substitution and dependency controls. |
| 32–34 | Measure identical-input time, memory and bytes, including a wide cover. Compare the corpus, freeze the installation and hand off the existing ten-program challenge plan to independent custody. |

Stop at the first failed boundary or spent block and report the smallest
open statement. In particular, stop for a changed frozen dependency,
a need to weaken #608, loss of slot or policy identity, an ordinary
checker or schedule proof specialized to a program, a false positive on
the conflict trace, or any obligation requiring first-event information.
Do not silently narrow eligibility, change the issuer or retry a failed
proof. Keep implementation, release, the blind challenge and human
sign-off separate from this feasibility decision.
