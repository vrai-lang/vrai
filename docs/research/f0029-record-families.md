# F0029 experimental record families (#574)

**Installed acceptance passed at b48f18388.** The experimental driver
certified `prepared.spock` for every positive manager count, including
all four requested predicates and deadlock freedom. The premature-commit
control left preservation open. The merged freshness fix and two new
collision controls await a fresh installed run.

## Input and claim

The two-phase commit certificate covers the generated `prepared.spock`
with four proved predicates, `consistent`, `all_prepared`, `decision`
and `votes`. It does not directly certify the original one-request
`tcommit.spock` or the unmodified `two_phase.spock`.
The [test harness](../../formal/experimental/f0029/record_family_cases.py)
reads [two_phase.spock](../../spock/specs/two_phase.spock) and adds the
last three predicates as ordinary requests. The state, initialization,
seven actions, choice tree, original consistency predicate, three labels
and default deadlock setting are unchanged. No assumption, new proof hint
syntax, model-specific Lean or invariant inference is used. The original
[tcommit.spock](../../spock/specs/tcommit.spock) has its own separate
single-map certificate for consistency alone.

* Consistency forbids an Aborted and a Committed manager in the same state.
* If Commit has been sent, every manager is recorded by the coordinator
  and every corresponding Prepared message is present. The sole producer
  of a Prepared message is a manager's prepare action. The receipt set
  and message set retain that history after a manager leaves Prepared.
* The coordinator state agrees with the two decision messages. Before
  deciding it has sent neither. After deciding it has sent exactly the
  one matching its decision.
* Recorded votes have matching messages. A manager that sent Prepared
  is Prepared or Committed unless Abort was sent. A Committed manager
  has received a decision that remains in the message set.

The mutant deletes the all-prepared conjunct from the coordinator's
commit guard. A commit from the start state already breaks the second
request. An open preservation goal alone says nothing about reachability.

## Reuse and checked theorems

The original positive family construction still substitutes only the
selected atom labels, proves distinctness, freshness, cardinality and
plan equality, transports evidence, and recovers the anchor graph.
The AST and trusted export boundary stay as in the M7 pilot. The
[map](../../formal/experimental/f0029/ParametricMap.lean) and
[reflection](../../formal/experimental/f0029/ParametricLogic.lean)
modules are unchanged. In particular, the proof uses the original
initial table, lookup, sorted write, universal quantification, Boolean
reflection and actor choice lemmas. It reuses fixed induction's symbolic
column expressions for products, sum constructors and set operations.
The original induction conclusion, source-to-core transfer, CLI selection,
request binding, two proof passes, receipt checks and axiom allowlist
are unchanged.

The [input theorem](../../formal/experimental/f0029/ParametricInput.lean)
`exactAt` now relates the full ordered invariant list, check count and
deadlock setting to the anchor. The generated offset remains zero and
assumptions remain absent. Single-map induction still proves deadlock
checking is disabled. Replay still requires one predicate and that policy.

The [record rules](../../formal/experimental/f0029/RecordRules.lean)
use a leading total table and a product of arbitrary auxiliary columns.
For a table represented by entries m and function f, encode the record
as the pair of the map m and the encoded columns x. The representation
requires no extra facts about messages or decisions.

| Theorem | Statement in words |
| --- | --- |
| `Record.consChecks` | If the head evaluates successfully with truth condition P and the remaining observations jointly hold exactly when Q, the entire list holds exactly when P and Q. |
| `Record.initialRecord_eq`, `Record.start` | Pairing a uniform tabulation with a fixed tail yields one fault-free start. Given ready loads, no assumptions, the initial equation, observation equivalence and the initial predicate, initialization holds. |
| `Record.Offers.give`, `guard`, `either`, `pick` | A return supplies a successor. A true reflected guard passes that witness through. Either branch suffices for choice, and one in-domain actor suffices for a draw. |
| `Record.advance` | If observation equivalence holds and each represented satisfying state has only fault-free satisfying returns and at least one successor, preservation and local safety both hold. |
| `everySize` | For each positive natural N, there exists a checked instance on the relabelled graph with size N, exact requests and `Induction.Result`, including source and core safety. |

The [generator](../../formal/experimental/f0029/RecordGenerator.lean)
targets the experimental family route with deadlock checking enabled.
It proposes the observation, start and successor equations for kernel
comparison at symbolic N. The kernel checked seven preservation
theorems, one per guarded return. Every actor must be safe.
For progress the generator tries actor zero, available by positivity.
An initial coordinator can abort, and after a decision that actor can
receive the corresponding message. A protocol requiring a different
witness may leave progress open. No fairness or eventual decision is claimed.

## Reproduction and evidence

Use the [F0029 justfile](../../formal/experimental/f0029/justfile)
recipe `experimental-record-check` with the absolute delivery-v2 directory
and a fresh path under `/private/tmp`. It builds shared modules through
the lane runner, builds each Rust crate separately through the guard,
installs privately and exercises auto selection. Successful acceptance
requires a stock-kernel receipt over positive RM sizes, the original
anchor and singleton, and an inconclusive step with no receipt for
premature commit. The separate [publish fixture](../../formal/experimental/f0029/fixtures/publish.spock)
has one set, no coordinator and two worker labels. It exercises the same
templates and has a deadlocking control. Two variants declare `w3` as
a free function name or its parameter. Both parse at the two-worker
anchor, but the third generated label conflicts. Each must report
`unsupported` with the family label diagnostic and no receipt.
The final case rechecks the original single-map family.

With cached debug tools, `experimental-record-export` parsed and lowered
four inputs. `experimental-record-observe` ran ordinary Rust checking.
At three managers the safe input passed with 288 distinct states and
the mutant failed `State::all_prepared` on the second state. At two
workers the publish input passed with four distinct states and its
mutant deadlocked after both workers published. These are observations
at the anchors only. The guarded recipe remains the acceptance test.

### Run ledger

The implementation base is `acc662692`. The independent static review
of `0925b9305` stopped on missing evidence. At `51a0d29a6` the helper
is called `initialRecord` to avoid a Lean command keyword and the tests
also require the positive domain, all four established claims and all
three mandatory checks.

| F0029 recipe and inputs | Observed outcome |
| --- | --- |
| `experimental-record-export` with cached debug `examples/surface_ast_dump` | Exit 0, four successful lowerings |
| `experimental-record-observe` with cached debug `spock` | Exit 0, underlying exits 0, 1, 0, 1 in fixture order |
| `experimental-record-tools` with delivery-v2 and fresh scratch | Exit 1 at `vrai-fleet-cargo.lock` before Cargo started |
| `experimental-record-check` with delivery-v2 and fresh scratch | Exit 1 at `.lean-slot-0` before the first shared module. Zero installed cases executed |

At `eda643821`, calling `lane_lean.py` directly resolved the Lean lock
failure. Using stock Lean 4.37.0, one thread and a 16384 MiB limit, all 152 shared
modules from `experimental-induction-modules` and
`experimental-driver-modules` compiled. The per-request checks used
fresh directories separate from those modules. All five family probes
returned `candidate`. Each selection, input and base phase passed.

| Input | Direct stock kernel result |
| --- | --- |
| Two-phase commit | Seven preservation obligations and progress closed. The singleton and original anchor audits passed. `DriverUniversal` reported RM, stem r, anchor 3, four ordered predicates, no assumptions, no auxiliary hints and deadlock checking enabled. |
| Premature commit | The first return left the goal that every key is in the recorded vote set and its Prepared message is in the message set. |
| Publish | One preservation obligation and progress closed. The universal phase reported Worker, stem w and anchor 2. |
| Stalled publish | Preservation closed. Progress left the goal that the selected worker is Waiting. |
| Original tcommit | Universal phase passed with anchor 3, consistency only and deadlock checking disabled. A separate `DriverReplay` check verified the original pilot mutant's five-state violation at size 2. |

Both failed step phases exited 1 with unsolved goals and no guard stop.
The audits rejected the incomplete proofs and neither produced a step
module or claim. For all three successful families, `everySize` and
`certified` reported only `propext`, `Classical.choice` and `Quot.sound`.
The replay theorem reported the same axioms. These direct checks produced
no installed receipts.

The observed debug binaries had the following SHA-256 digests. Their
build provenance was not independently verified.

* Exporter `4c38dc2b145dd47798baea013ba1830a8a91b23e62761aa37baa45e720b0dbdc`
* CLI `d5fd8cf46ebae4cbcbd920397ec0683f713962af1f4a3809db256063280b7e8e`

### Installed acceptance and freshness review

The host ran `experimental-record-tools` and `experimental-driver-install`.
The initial test rejected a noncanonical temporary path before proof
selection. After the path fix at `b48f18388`, `experimental-record-test`
exited 0. The driver certified `prepared.spock`, `publish.spock` and
`tcommit.spock`. It reported incomplete results for `premature.spock`
and `stalled.spock`. The receipt for `prepared.spock` was
`c299ce1fa692294a2326d725cb100e690e7ad56b675988998c94eb22b507611b`.

Review found that the original declaration inventory omitted free
functions and their parameters. Both new `w3` inputs returned `candidate`
with the old probe. Merge `18408eb4c` incorporates `1cdd28aab` from F0029.
The same `freshLabel` theorem now ranges over the expanded inventory.
With the rebuilt generators, both direct probes returned `unsupported`
because a generated family label conflicts with a declaration.
The host exporter parsed and lowered all six record inputs. Direct
checks again proved all three safe families and left the premature
commit and stalled worker obligations open.
