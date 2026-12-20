# G4 shared production checker experiment

The [G4 decision](../F0029-evidence-producing-elaboration.md) puts finite,
fixed and every-N safety on one migration path. For one fixed graph, the
size, names and spans come directly from the export. No numbered-label
generator or size substitution is needed. The proof consumer is the
experimental installed driver, via automatic finite certification and
explicit fixed induction on the same selection.

## What transfers from every-N

| Existing component at [59405c495](https://github.com/vrai-lang/vrai/commit/59405c49593d8d820f047655367b410ea31d5206) | Reuse on a single graph |
| --- | --- |
| FamilyReaders | `agree`, `Plain.checker`, `matches_iff` and `readFrame` connect direct selection, exact ordered occurrences, init, next and deadlock policy to the production readers. Retain the one-domain and freshness checks. |
| FamilyDefine | The existing type pass uses `define_types` for declaration edits and scope preservation. Reuse the actual labels, declaration IDs and field layout. |
| FamilyPasses | Its all-size statements depend on `ParametricInput`. [InstanceInput](../../formal/experimental/f0029/InstanceInput.lean) applies the underlying `type_passes` and `table_passes` lemmas once, then constructs the starting state and targets from that file. Cross-size identity and specialization independence remain separate. |
| FamilyLinks | Use `Targets`, `Resolved.reference` and the mutation controls on the final state. Every init, next and invariant path resolves at its own span to the source declaration, including both copies of a repeated predicate. |
| FamilySegments and the dispatcher | Reuse actor choice, calls, fresh recording sites, body visits, bounded recursion and `accept`. [InstanceBodies](../../formal/experimental/f0029/InstanceBodies.lean) adds two rules from the existing production `FragmentBlocks` proofs, integer record construction and a field compared with an integer literal. |

[InstanceSegments](../../formal/experimental/f0029/InstanceSegments.lean)
constructs evidence for every method in declaration order, including
methods absent from the selected request. The kernel checks the combined
site list, call graph and correspondence to the source method list.
[InstanceAgreement](../../formal/experimental/f0029/InstanceAgreement.lean)
proves that `Surface.Check.checkModelInfo graph selection true false`
returns success with the stated invariant names and deadlock policy,
and that the production translator reads the same entries and references
from the resulting state. Changing a resolution slot or dropping its
function definition breaks the link. Dropping the definition also
prevents a successful production `refFn` lookup.

[InstanceFinite](../../formal/experimental/f0029/InstanceFinite.lean) and
[InstanceFixed](../../formal/experimental/f0029/InstanceFixed.lean)
pair that result with `Finite.Certified` or `Induction.Result` at the
same `Machine.Checked` index. A changed failure reason, including an
altered occurrence, cannot pass on the certified trace. Only
`propext`, `Classical.choice` and `Quot.sound` occur in the joint proofs.

## Evidence

Direct guarded runs used the installation's exporter and verification
templates, pinned Lean, one thread and the 16 GiB limit. Times and peak
RSS below cover the `InstanceAgreement` invocation alone. Shared builds,
the two input and segment leaves and certification are separate.

| Selection | Finite proof | Fixed induction | Agreement seconds | Peak bytes |
| --- | --- | --- | ---: | ---: |
| [dial](../../formal/experimental/f0029/fixtures/dial.spock) · stable | Two states, duplicate `bounded`, default deadlock policy | Proved | 16.69 | 1,146,699,776 |
| dial · broken | Two-state replay, `low` at occurrence and slot 1, deadlock disabled | Open `InductionAdvance` | 16.87 | 1,149,009,920 |
| [reading](../../formal/experimental/f0029/fixtures/reading.spock) · routine | Two states, explicit deadlock check | Proved | 8.60 | 1,131,429,888 |

Reading changes the record and field names, values, bound, carrier,
declaration order and method count with no Lean edits. The broken
selection has a real counterexample from finite replay. Its open
induction proof alone makes no violation claim. In two separate negative
runs the finite verifier refused a candidate from the other selection
and failed verification after changing occurrence 1 to 0.

Host acceptance of `b280f0ff6` passed with exit 0 and the standard
axioms. The recipe checked six installed CLI results on the three
selections and rebuilt five joint proofs. Review-soundness marked that
revision READY for those examples. This run used the every-N
revision in the table above.

## Two G2 selections at the original size

[InstanceInput.Completed](../../formal/experimental/f0029/InstanceInput.lean)
requires the production checker passes to accept the exact source
methods, header and starting state. Both derivations feed the same
reader, resolution, finite and fixed proofs. The original integer
rules now discharge `Completed` in [InstanceSegments](../../formal/experimental/f0029/InstanceSegments.lean).
Their first failure on tcommit was the initializer's map comprehension.
[InstanceAnchor](../../formal/experimental/f0029/InstanceAnchor.lean)
originally instantiated `FamilyChecked.checkerAcceptance` at the number
of labels in the export. It now uses the same segment replay and
`acceptAt` directly to keep the last recording log. `ParametricInput.original`
identifies the original graph. Kernel equalities check the selected file,
model, request header, source method list, declaration tables and
state ID before using that result. This step reuses
every-N **checker acceptance**. The safety claims remain fixed-size.

| Unchanged G2 selection | Joint finite result | Joint fixed result | Family proof seconds | Peak bytes |
| --- | --- | --- | ---: | ---: |
| 25 · tcommit, three_rms | 34-state closure | Proved | 13.20 | 1,354,514,432 |
| 26 · two_phase, three_rms | 288-state closure | Open | 24.81 | 1,624,817,664 |

The measurements cover the eight guarded leaves from `InductionSelect`
through `FamilyChecked`, with shared imports cached. The additional
instance input, anchor and reader proofs took 2.48 and 3.05 seconds.
The largest single verification was the 288-state finite proof at
2,344,206,336 bytes. Both direct finite artifacts matched the retained
G2 current reports exactly, including the exported AST, selection and
closure. Rebuilding against the new dependency also passed all five
original joint proofs. No model-specific Lean or changed invariants
were needed. Both G2 models select `three_rms` with three labels.
Pairing tcommit's instance input with two_phase's family proof failed
the kernel check of `request.fst = subject.fst` at the graph equality.

The separate fixed attempt on unstrengthened `two_phase.spock`,
`three_rms`, passes initialization. At `InductionSafety.lean:86`,
`seek_progress` tries to construct a draw witness for a disjunction.
Lean reports invalid tuple notation. This is a tactic error, with no
fixed safety proof or violation. Reproduce with the experimental
driver's explicit inductive strategy on that selection. The finite
proof checks deadlock freedom. The stronger prepared variant is a
different request and supplies no credit here.

Use `experimental-instance-agreement` in `formal/experimental/f0029`
with an absolute installation path, a clean detached every-N checkout
at [989b0adf6](https://github.com/vrai-lang/vrai/commit/989b0adf69d7ceb04fc25ceaabcfd51fe81fded2)
and a fresh absolute output directory. The expanded gate requests nine
installed CLI results, including finite only for two_phase. It reconstructs
the packets and verifies their receipts where present, builds the shared
production modules with `experimental-family-passes` and rechecks the
finite artifacts and fixed proof subjects alongside production acceptance.
The recipe stages either derivation as `InstanceDerivation`. Both lanes
and the installation remain unchanged. Review-soundness marked the
expanded gate ready at `34b7b5ebc`. Host acceptance is pending.

## Selection across both G2 snapshots

For each G2 input, does production select the model whose properties
the experimental driver was asked to certify? The answer through
selection is yes for all 42 on both snapshots. There are two separate
proof boundaries.

| Checked fact | Current | Pinned |
| --- | ---: | ---: |
| Successful experimental evidence production on the original graph, production selection and agreement on the request inventory | 42/42 | 42/42 |
| Invariant occurrences in order | 70 | 70 |
| Assumption occurrences in order | 41 | 41 |
| Selections with imports / with a constraint / with deadlock enabled | 4 / 1 / 31 | 4 / 1 / 31 |

[InstanceSelection](../../formal/experimental/f0029/InstanceSelection.lean)
reuses `Family.resolve` and the every-N checker continuation. It takes
the actual `Check.mkUnits` result, including imported units. It proves
that `Check.checkModelInfo g name true false` equals that continuation
on the selected model, just before `declareTypes`. The continuation
can still fail. The proof requires successful `Machine.produce` or
`produceConstrained`. For FIFO it retains the final constraint in the
production model, even though the experimental checker also uses a
base graph internally.

[InstanceReaders](../../formal/experimental/f0029/InstanceReaders.lean)
proves that expansion succeeds with the exact entries and zero spec
expansions, so the production fallback on failed expansion cannot
explain a match. For **any** checker state with this resolved model
(including the actual starting state), the production readers return
the same init and next paths, ordered assumption, invariant and
constraint expressions, and deadlock policy. The theorem includes
expression spans. Applying it to the final state still requires proof
that a successful checker run retained that model. Production method
resolution and full checker acceptance paired with finite or fixed
proofs remain established on the two G2 selections above.

[InstanceReadCase](../../formal/experimental/f0029/InstanceReadCase.lean)
checks the exported input against a separately quoted inventory.
[The adapter](../../formal/experimental/f0029/instance_readers.py)
checks the G2 report, source graph digest with resolution edges,
exporter identity, ordered requests and mandatory checks. It reconstructs
assumption names from the source, since the CLI reports a mandatory
assumptions check. For a verdict it also compares the artifact surface.
Every cap stop gets the same selection test. This is a check on retained
inputs and requests. It confers no new verdict or receipt.

Use `experimental-instance-readers` with absolute paths to the
installation, the same clean every-N dependency, the current and pinned
G2 captures, and a fresh output directory. The gate uses the installed
exporter and cached verifier dependencies. The original capture checker
and the research build may differ. The input index records both source
revisions and the report and surface digests. A proof is reused only for
byte-identical canonical exports, selector strings and inventories.

The direct guarded run used source `34b7b5ebc` and pin `8fa28feb6`,
retained G2 reports from the `9dcb1f1f3` installation and the matching
exporter from the `941a9c1c7` installation. Only consensus, dining
philosophers and EWD840 needed separate pinned proofs. All 45 positive
leaves passed in 105.00 summed wall seconds, with peak per-process RSS
3,303,358,464 bytes. Shared builds and export time are excluded. Each
axiom audit reported only `propext`, `Classical.choice` and `Quot.sound`.
Deleting the last invariant or assumption, dropping the constraint
check and flipping deadlock each failed in the kernel at
`inventory_eq`. Pairing each of the three changed pinned sources with
its current report failed the source graph check. Ten new theorem
declarations, zero prior proof edits, zero model-specific Lean. The
combined host recipe remains to run.

On `lost_update` / `one_proc`, `kernel_rfl` alone could not establish
that `(Check.declareTypes.run initial).toOption.isSome = true`.
This failed reduction gives no evidence of a checker refusal. The
following pass establishes success by a separate derivation.

## Production type declarations

The installed driver's finite and fixed requests now have a common
check through `Surface.Check.declareTypes`. This first pass installs
names, type IDs, unit origins and atom tables. Struct and variant
entries are still placeholders. Field layout comes later, in
`defineTypes`.

[InstanceNames](../../formal/experimental/f0029/InstanceNames.lean)
retains the actual production name map and proves that every lookup
agrees with a list of qualified entries. That lets the kernel test
freshness without reducing a hash operation. The lookup result includes
an alias's target expression and its interpretation unit.
[InstanceAllocate](../../formal/experimental/f0029/InstanceAllocate.lean)
reuses the every-N atom loop and generalizes its single pending atom
binding to a list consumed by name. One induction rule checks the
production loops over units and over items. Unused atom settings,
missing bindings, duplicate type names and generic type declarations
cannot supply this witness.

[InstanceDeclared](../../formal/experimental/f0029/InstanceDeclared.lean)
proves that the first pass returns the constructed production state,
with unchanged model and units. The remaining checker starts at
`declareConsts false`. [The common case](../../formal/experimental/f0029/InstanceTypeCase.lean)
connects the owner of the program selected by the evidence checker to a
root struct ID and every selected atom domain to its root ID and exact
ordered labels. The reader facts hold again in this actual output
state. Each snapshot has 19 selections without atom settings, 14 with
one, three with two and six with three.

[InstanceAlias](../../formal/experimental/f0029/InstanceAlias.lean)
tests a qualified alias with a same-spelled root name. In Voucher the
target of the given `Voucher` resolves in the parent unit. In EWD840
the imported file declares its own `Node` alias, so its target resolves
in the child. The control holds the name and target expression fixed
and proves lookup cannot return the other unit.

[InstanceTables](../../formal/experimental/f0029/InstanceTables.lean)
also joins the unchanged `InstanceInput` declaration proof on the two
`lost_update` selections and the two `three_rms` selections. It checks
the same starting state and state ID, proves table installation and
request signatures, and reduces the remaining production run to
checking bodies. These four examples count as declaration coverage.
The new pair still needs body proofs to count for full acceptance.

The guarded direct checks used the same 45 distinct exports and
inventories as `23b400702`, with the shared every-N imports cached.
All 45 first-pass proofs passed in 58.40 summed wall seconds with peak
RSS 3,215,540,224 bytes. The five alias controls (two EWD840 exports
and three Voucher selections) and four table joins took another
5.98 seconds, plus 4.87 seconds to rebuild their four `InstanceInput`
dependencies. The 54 new case checks reported only `propext`,
`Classical.choice` and `Quot.sound`. This batch adds 18 theorem
declarations with no prior proof edits and no model-specific Lean.
Use `experimental-instance-types` with the same five arguments as
`experimental-instance-readers` and a new output path. It rebuilds
the reader gate and the every-N dependencies. The host reran this gate
in a clean detached checkout of `173035cc6`. It exited 0 with 136
reports containing only the standard axioms.

For host acceptance, use a clean detached checkout of the pushed
revision and a fresh output directory for each run. Keep the family
checkout pinned and clean. The gate builds the shared modules in its
own output directory so edits in an active worktree cannot change the
sources used partway through a run.

Attempts to apply the older single-carrier table proof directly to
AsynchInterface and Channel stopped at the declaration plan. The
existing field reader does not cover their interval types. Consensus
stopped at the older frame selection because `assumptions = [value_nonempty]`
precedes its invariant list. These are limits of those
proofs, with no evidence of a production refusal.

## Constant declarations and use bindings

The same 42 selections on each snapshot pass the ordinary production
`declareConsts false` and `checkGivens`. Nine selections have no constants.
The other 33 have 104 declarations per snapshot when counted by
selection. Of those, 82 take values from a model, 21 have inline values
and one takes a value from a parent unit through `use`.

[InstanceConstants](../../formal/experimental/f0029/InstanceConstants.lean)
reads declarations from the selected units and model bindings from the
evidence header. It constructs the expected production table, including
each source item, value expression, declaration and value units, and
model-origin flag. A lookup theorem covers every key, including misses.
[The common template](../../formal/experimental/f0029/InstanceConstantCase.lean)
checks the actual production state after declaration against that table
and proves that checking the givens leaves it unchanged. The unique
qualified key list in production order equals the constant keys in the
evidence program, for ordinary and constrained selections alike.

At each position every constant named by the production dependency
scan occurs earlier in the list. This uses `Check.namesIn` and the
prefix of the **value** unit, exactly as in the ordinary checker. It
does not assert that the syntactic scan finds every semantic dependency,
or that the ordinary schedule always works for forward references.
The result is checked separately for each export. The theorem reduces
`checkModelInfo` to the remaining production passes starting with
`defineTypes`. The [literal check](#literal-constant-values) below handles
part of the remaining value work separately. Type checking imported
aliases in their interpretation units remains open.

Two controls keep the source fixed.

* [Scope](../../formal/experimental/f0029/InstanceConstantScope.lean)
  keeps the entire key order but moves each supplied value into its
  declaration unit. Both EWD840 exports reject this table. The imported
  `sync_termination_detection::N` is declared in unit 1 and refers to
  `N` in unit 0. The child's inline `NODES` stays in unit 1.
* [Order](../../formal/experimental/f0029/InstanceConstantOrder.lean)
  preserves the whole table and reverses only the schedule. Both EWD840
  exports, Bosco and four StaleShrink selections reject the resulting
  state. Each reversal also breaks a named dependency. For example,
  StaleShrink's `HORIZON` uses `SPAN`.

The direct guarded run reused cached shared imports and the driver
modules at `80c9b5d78`. Re-exporting all 84 retained attempts reproduced
the exact 45 distinct inputs. Their constant proofs took 96.34 summed
wall seconds, excluding prerequisites and controls. B-tree was the
largest at 7.90 s and 3,222,470,656 bytes peak RSS. All 45 proofs
reported only `propext`, `Classical.choice` and `Quot.sound`. All nine
scope and order controls passed their axiom audits. The prior four
inventory mutations were rejected, and the type, alias and callable
table checks passed again. The combined host gate remains pending.

As an isolation check, a clean detached build of the 33 affected
driver modules at `80c9b5d78` matched the installed modules byte for
byte. The sealed `tfw6qz` source reproduced the same candidate and
four-state kernel replay. A separate detached check at `00f3e9606`
reproduced the shared declaration and constant modules and all five
current EWD840 case modules byte for byte, including both controls.
These checks used fresh output directories and cached dependencies.

Use `experimental-instance-constants` with the same five arguments as
`experimental-instance-types` and a fresh output directory. It rebuilds
the earlier gates first. The new proofs share one case template, with
seven new theorem declarations and zero edits to existing proof bodies.
The previous continuation now names the suffix after `checkGivens`.
No production code, certificates or installed selection policy changed.

## State fields and constructor definitions

The checker prefix through `Check.defineTypes` now covers **12/42 on each
G2 snapshot**. The inputs are the same exported graphs and selections as
the constant gate. There are 13 distinct proofs because the pinned
Consensus export differs. The table groups them by the outcome recorded
by the installed driver. These proofs do not award new verdicts.

| Retained method or result | G2 slots | Models |
| --- | --- | --- |
| Finite closure | 07, 18, 25, 26, 27, 30 | Consensus, Lost Update (one), TCommit, Two Phase, Smokers, Echo |
| Fixed induction | 14 | Snapshot store |
| Violation replay | 19, 20, 28 | Lost Update (two), Missionaries, Die Harder |
| Inconclusive | 15, 29 | Key-value store, Die Hardest |

[InstanceColumns](../../formal/experimental/f0029/InstanceColumns.lean)
uses the every-N scalar lookup and collection loop. Its reader allows
eight nested layers of sets, maps, sequences, options or tuples above a
scalar. The proof accounts for each recursive `tyAt` call inside the
production depth. [InstanceDefinitions](../../formal/experimental/f0029/InstanceDefinitions.lean)
adapts the every-N item walk to these fields and to positional payloads.
It reuses the constructor register, type update and scope lemmas.
Production builds the entire type and constructor tables in source
order, including auxiliary records. The frame proof keeps every other
state component, including the constant table. Direct use of the
original every-N field reader admitted eight of these selections.

[InstanceFields](../../formal/experimental/f0029/InstanceFields.lean)
connects that exact result to the continuation of `checkModelInfo`
starting at `declareCallables`. The state owner resolves in unit zero
to the checked ID. The sole matching source record supplies the ordered
field names. Reading back the production types to depth 32 recovers the
evidence checker's state shape, retaining record, variant and secondary
atom names. Separately, production `Front.lay` at its own depth gives
the same Typed TLA type as erasing that shape. These equalities concern
state types. They leave expression checking and value correspondence
open.

[Two controls](../../formal/experimental/f0029/InstanceFieldControl.lean)
keep the snapshot store's erased state type unchanged. Exchanging
`written` and `missed` also preserves the nominal shape but breaks field
order. Replacing the `Val` in `store` with `TxId` keeps all field names
and breaks nominal agreement. The kernel proves that neither altered
table can be the output of the production pass.

The other 30 slots fall into disjoint groups. Four use imports, 21 more
declare aliases, and the last five contain direct ranges (01, 06, 10,
33, 34). Range checking records endpoint expressions and names in
additional tables. A frame restricted to type and constructor updates
cannot justify that step. The field gate does not credit those inputs.

The guarded run used the isolated driver modules from `e3d8995d0` and
cached proof dependencies. Re-exporting all 84 reports matched all 45
distinct graphs, selections and inventories. The 13 selected inputs
rebuilt the reader, allocation, constant and field proofs. The field
step alone took 19.22 summed wall seconds. Echo was largest at 3.95 s
and 1,915,846,656 bytes peak RSS. The two controls took another 2.06 s
together. All reported only `propext`, `Classical.choice` and
`Quot.sound`. The [shared case](../../formal/experimental/f0029/InstanceFieldCase.lean)
requires no model-specific Lean. The change adds 13 theorem declarations
including the controls, with zero edits to prior proof bodies. The
existing continuation now names the suffix after `defineTypes`.

Use `experimental-instance-fields` with the same arguments as
`experimental-instance-constants` and a fresh output directory. It
rebuilds the entire prerequisite gate first. The combined host run
remains pending.

## Literal constant values

On each G2 snapshot **27/42 selections** contain direct root-unit
`Int` literals. The common [case](../../formal/experimental/f0029/InstanceValueCase.lean)
requires a nonempty list and proves agreement for every matching
declaration. The matches cover 53 of 104 constant declarations counted
by selection, all supplied by the model. Eleven selections have only
such declarations. The filter requires both units to be zero, an
unqualified `Int` annotation and an integer literal node. For example,
in EWD840 this includes the root `N` and excludes the imported
`sync_termination_detection::N` whose value is a reference.

* [InstanceLiteral](../../formal/experimental/f0029/InstanceLiteral.lean)
  proves the production `constTy` and `withBody` expression checks for
  a fresh declaration and occurrence. The ordinary recording contains
  the exact type at the source span with no requested conversion.
  In a fresh translation context for that key, production `trDest`
  at any fuel of at least three yields the literal. Evaluating it under
  checked 64-bit semantics gives the same result as `Raw.literal`.
* [InstanceValues](../../formal/experimental/f0029/InstanceValues.lean)
  ties the declaration, value unit and raw expression to the actual
  production table after `declareConsts false` and `checkGivens`.
  It proves agreement with the value looked up by key in the selected
  evidence program's source and core tables, including constrained FIFO.
  Each literal starts from the same declared state.
* [InstanceConstantLoop](../../formal/experimental/f0029/InstanceConstantLoop.lean)
  also proves the result of `Check.defineConsts` itself for a singleton
  schedule. The [schedule check](../../formal/experimental/f0029/InstanceScheduleCase.lean)
  covers selections 08, 10, 11, 22, 23 and 24. Both loops return
  together with no diagnostics and exactly the predicted type and
  occurrence updates.

The loop starts from the declared state too. Production first runs
`defineTypes`, `declareCallables`, `declareDerived` and `declareSpecs`.
The next section carries freshness and lookup through those passes for
two other selections. The six singleton schedules still need that step.
The [schedule proof](#constant-schedules) below composes writes across
declarations in four other selections. There is no new claim of complete
checker acceptance, arithmetic operator agreement or driver coverage.

On both EWD840 exports the [control](../../formal/experimental/f0029/InstanceValueControl.lean)
changes just the numeral at the same span. Translation and evaluation
give a different result and the original core lookup rejects it.
The two signed 64-bit endpoints evaluate successfully. One unit beyond
either endpoint gives an evaluation fault. These boundary inputs are raw
literal nodes, so this check makes no claim about parsing a minus sign.

The guarded run rebuilt reader, type, constant and value cases for 29
distinct inputs, including separate pinned exports for 08 and 09. It
used the same isolated modules and exports as the field run. The value
step took 53.93 summed wall seconds, peaking at 3,218,145,280 bytes for
B-tree (5.83 s). The seven schedule checks took another 7.14 s and the
two control runs 2.49 s. Axiom reports contained only `propext`,
`Classical.choice` and `Quot.sound`. The templates add 20 theorem
declarations including private lemmas and controls, no model-specific
Lean and no edits to previous proof bodies.

Use `experimental-instance-values` with the same five arguments as
`experimental-instance-constants` and a fresh output directory.
Review passed at `c0b75cc89`. The isolated combined host gate passed
at that revision with exit 0 and only the standard axioms.

## Callable tables and requested declarations

The production prefix through `declareSpecs` covers **12/42 on each G2
snapshot**, up from four with the original every-N signature reader.
These are exactly the [field cases](#state-fields-and-constructor-definitions).
Counting each selection separately gives 105 callable headers and 49
requested references per snapshot. The proof includes unused declarations
and requires a successful signature read for every header.

* [InstanceSignatures](../../formal/experimental/f0029/InstanceSignatures.lean)
  uses the field type reader for parameters and results under the
  production receiver scope. It handles the snapshot store's
  `empty_store() -> Map<Key, Option<Val>>`, the `Option<Val>` parameter
  of `write` and the key-value store's `lookup` returning `Ret`.
  Actions must return the selected state. A separate branch handles
  parameterless formulas, including Consensus's unused `success`.
* [InstanceMethods](../../formal/experimental/f0029/InstanceMethods.lean)
  adapts the every-N declaration loops to these signatures and to files
  containing constants and specifications. The proof uses the production
  header extraction, receiver lookup and record scope lemmas.
  [InstanceSpecs](../../formal/experimental/f0029/InstanceSpecs.lean)
  proves registration in source order, including `spec main` in Consensus.
  This step covers one root unit, ordinary state implementations and
  free functions, with distinct keys and no generic callables or traits.
* [InstanceCallTables](../../formal/experimental/f0029/InstanceCallTables.lean)
  proves that `declareCallables`, `declareDerived` and `declareSpecs` run
  from the actual field result. Only the three declaration tables can
  change. For any key, both the signature and the entire source function
  with its origin agree with the header search, including missing keys.
  [InstanceTargets](../../formal/experimental/f0029/InstanceTargets.lean)
  keeps the production reader result and checks each occurrence of init,
  next, assumptions, invariants and any filters against these tables.
  None of these twelve selections exercises a filter. For instance,
  Consensus requests `State::init_inv` even though the spec names
  `State::init`. This is an agreement on table entries. Actual calls
  within bodies and the later `lowerModel` pass remain separate goals.

For 07, 14, 15, 18, 19, 25 and 26 the constant schedule is empty.
[InstanceBodyEntry](../../formal/experimental/f0029/InstanceBodyEntry.lean)
therefore reaches the start of production body checking. For 28 and 29
[InstanceLive](../../formal/experimental/f0029/InstanceLive.lean) proves
the two local checks for `GOAL = 4` in the actual state at entry to
`defineConsts`, including recording and literal agreement. It does
not run the other constants or account for their intervening writes.
At this checkpoint the full checker result paired with a certificate
covered 2/42.

The [control](../../formal/experimental/f0029/InstanceCallControl.lean)
replaces only the body of the snapshot store's `add` with the body of
`update`. Both have the same present signature. The first guard changes
from equality to a conjunction. The kernel rules out this production
pass result even though every signature, name and origin stays the same.
Proving the lookup facts for an arbitrary state satisfying the table
relation reduced the control from 62.53 to 1.50 s.

The guarded run used the isolated modules from `e3d8995d0`, cached
dependencies and the same exports as the field run. The 13 distinct
[cases](../../formal/experimental/f0029/InstanceCallCase.lean) took
17.41 summed wall seconds, peaking at 1,899,855,872 bytes RSS on Echo.
The eight body entry proofs took 5.70 s, including both Consensus exports.
The two literal cases took 2.65 s to rebuild and another 1.41 s to check
at production entry. All axiom reports contained only `propext`,
`Classical.choice` and `Quot.sound`. There are 30 new theorem declarations,
including the control and private lemmas, zero prior proof edits and
zero model-specific Lean for the positive cases.

Use `experimental-instance-calls` with the same five arguments as
`experimental-instance-fields` and a fresh output directory. The combined
host run rebuilds the field gate first. Review and the isolated host
gate passed at `b1e515ed3` with exit 0 and only the standard axioms.

## Constant schedules

**11/42 selections per G2 snapshot now reach production body checking.**
Four add nonempty schedules to the seven empty ones. The current and
pinned exports agree byte for byte for each row below. Counts are
writes during the value loop, including nested expressions.

| Selection | Declared constants in order | Type writes | Path resolutions |
| --- | --- | ---: | ---: |
| 20 Missionaries | `MISSIONARIES`, `CANNIBALS` | 8 | 6 |
| 27 Smokers | `OFFERS` (set of sets) | 10 | 6 |
| 28 Die Harder | `CAPACITY`, `GOAL` | 6 | 2 |
| 29 Die Hardest | `CAPACITY1`, `CAPACITY2`, `GOAL` | 13 | 5 |
| 30 Echo | `R`, `INITIATOR` | Type loop only | Value loop open |

[InstanceSweeps](../../formal/experimental/f0029/InstanceSweeps.lean)
proves the successful case of the two production loops and their
diagnostic collectors. The first loop checks each declared type in
source order. It produces both the complete type table and the list
of keys for the second loop. [The input proof](../../formal/experimental/f0029/InstanceScheduleInput.lean)
starts from the actual callable and specification tables and checks
the type lookup for any key. The kernel checks that the proposed
[value requests](../../formal/experimental/f0029/InstanceScheduleTable.lean)
cover exactly those keys in order, with the same expressions, types
and supplying unit. The four completed schedules use model-supplied
expressions in unit zero. Echo also needs a map comprehension and
the declaration default `choose n: Node { true }`.

The [value rules](../../formal/experimental/f0029/InstanceScheduleNotes.lean)
record the type at the expression span and the atom resolution at
the path span. They check for constant shadowing and select a label
under the expected nominal type. The [collection rules](../../formal/experimental/f0029/InstanceScheduleLists.lean)
follow the production indices for nonempty sets and check each map
key before its value. [The composition](../../formal/experimental/f0029/InstanceScheduleDone.lean)
proves that `defineConsts` returns no diagnostics and reduces
`checkModelInfo` to its remaining body passes in the resulting state.
It makes no assumption about the success of those passes.

The [translation readers](../../formal/experimental/f0029/InstanceScheduleReads.lean)
recover all 37 types and 19 resolutions from the final state, with
no conversion requests. Each run rules out deleting the earliest
resolved path while retaining all later writes. In 28 and 29
[InstanceScheduledLiteral](../../formal/experimental/f0029/InstanceScheduledLiteral.lean)
also proves that translating and evaluating `GOAL = 4` from this
state agrees with the experimental source and core lookups for every
translation fuel of at least three. The next check adds the remaining
values in those schedules. Later passes can still write to the tables.
This adds no installed verdicts or full production acceptance proofs.

The 16 GiB guard stopped two exploratory runs, one unfolding the
whole constant pass and one simplifying reads on a concrete checker
state. Separating the loops and proving the reader equations for
an arbitrary state with empty recording tables avoided both expansions.
With dependencies cached, seven shared modules took 78.85 summed
wall seconds, peaking at 5,842,124,800 bytes RSS. The 19 guarded
case invocations took 49.56 s, peaking at 1,854,849,024 bytes.
All axiom reports contained only `propext`, `Classical.choice` and
`Quot.sound`. This adds 39 theorem declarations including private
lemmas, controls and the extracted `Literal.intAt`. One prior proof
body changed (`Literal.literal`). No selection required model-specific
Lean. The guarded regression run with cached input modules passed all
29 earlier literal cases, seven single-constant schedules and two
control runs, including the signed 64-bit limits.

Run `experimental-instance-schedules` with the same five arguments as
`experimental-instance-calls` and a fresh output directory. It rebuilds
the callable gate first. The isolated host gate passed at `682ddc918`
with exit 0, only the standard axioms and no `sorry`. Independent
review is pending.

## Collection constant values

The [joint theorem](../../formal/experimental/f0029/InstanceCollectionControl.lean)
checks all eight declarations in the four complete nonempty schedules.
It connects the selected experimental program, the production checker
at body entry and the exact ordered declaration keys to the value proof.
The two `GOAL` literals already had individual proofs. The three sets
and three maps bring the combined total to **59 of 104 declarations
across 29/42 selections** per snapshot. Only these eight start from
the production state after all constant checks.

* [Closed terms](../../formal/experimental/f0029/InstanceCollectionTerms.lean)
  use the final expression and path records. Atom numbering starts
  at zero in each domain because the production state has no symmetry
  offsets. [Set translation](../../formal/experimental/f0029/InstanceCollectionSets.lean)
  checks the element type and each recursive call of `trListAt`,
  including the nested offers in Smokers.
* [Map translation](../../formal/experimental/f0029/InstanceCollectionMaps.lean)
  proves the actual `trEntries` freshness test for each atom key
  against the preceding translated updates. The direct rule requires
  distinct keys. The runtime duplicate-key branch remains outside
  this result.
* [Value agreement](../../formal/experimental/f0029/InstanceCollectionValues.lean)
  checks the proposed layout with `Front.lay` and proves that production
  `trDest` returns the typed term for every root context with this state.
  The [shared case](../../formal/experimental/f0029/InstanceCollectionCase.lean)
  uses a sufficient fuel bound of 17 for all eight expressions.
  Evaluation in the empty environment with checked 64-bit integers must
  succeed and equal both experimental lookups. Two faults cannot pass.

The [mutation](../../formal/experimental/f0029/InstanceCollectionDamage.lean)
drops the first outer set insertion or the last map update, or adds
one to a direct numeral. For all eight terms the kernel proves that
the changed term retains its type and evaluates successfully to a
value that differs from both lookups.

The five shared modules took 3.98 summed wall seconds, the four
positive cases 9.79 s and the four controls 5.06 s. Peak RSS was
1,456,930,816 bytes with earlier modules cached. The guarded runs
reported only `propext`, `Classical.choice` and `Quot.sound`.
There are ten new theorem declarations including private lemmas
and controls, zero prior proof edits and zero model-specific Lean.
The proof concerns the value expressions directly. It does not yet
cover the caller's `trPath` read after body checking, the symmetry
translation or a complete model lowering. The installed driver and
the 4/42 full checker and certificate pairs are unchanged.

Run `experimental-instance-collections` with the same five arguments
as `experimental-instance-schedules` and a fresh output directory.
It rebuilds the schedule gate first. The isolated host gate passed
at `3e83dff43` on rerun. The first attempt timed out running `ps`
under load. Independent review is pending.

## Constant references in a caller

Case 29, `five_three_three` in `die_hardest.spock`, starts with a
closed function used as the first assumption. It asks whether
`CAPACITY1 != CAPACITY2`. Both declarations have type `Map<Jug, Int>`.
The current and pinned G2 packets share one exported tree, selector
and inventory. The [joint theorem](../../formal/experimental/f0029/InstanceRefControl.lean)
proves that the production checker accepts this function immediately
after `defineConsts`. Production translation in the resulting state
evaluates the assumption to `true`, as do the experimental source
and typed core at the same request index.

* The [lookup](../../formal/experimental/f0029/InstanceRefPaths.lean)
  rules out a local binding, checks the root declaration and cached
  type, and records the constant identity at the path span.
  [Comparison](../../formal/experimental/f0029/InstanceRefCompare.lean)
  follows `needsContext`, `pairAt` and the contextual right operand.
  Both operand types and the Boolean result occupy fresh expression
  spans. The rule requires the sibling type to be unchanged.
* [Body checking](../../formal/experimental/f0029/InstanceRefBodies.lean)
  uses the actual function context and checker depth. It proves both
  `defineCallable` success and the first step of `defineCallables`.
  The [case](../../formal/experimental/f0029/InstanceRefCase.lean)
  reduces the original `checkModelInfo` to the remaining bodies and
  [subsequent passes](../../formal/experimental/f0029/InstanceRefLinks.lean),
  preserving their error behavior.
* At this point the model pass has yet to record the assumption
  reference. The theorem checks that absence explicitly. Production
  [`refFn`](../../formal/experimental/f0029/InstanceRefAssume.lean)
  falls back to the written function name and finds the first checked
  declaration in unit zero. Inside the function, [`trPath`](../../formal/experimental/f0029/InstanceRefTerms.lean)
  reads each recorded constant key and re-enters its value unit with
  the production cycle check. The [translation proof](../../formal/experimental/f0029/InstanceRefLower.lean)
  checks both proposed values against the declaration table, reuses
  the map rules with the extended log, and runs `Tr.assumption` at its
  normal block fuel of 1000.

The control redirects the right path to the left declaration.
Every other resolution lookup, the type table and the conversion
table stay equal. Translation still succeeds and evaluation returns
`false`. The kernel rules out this altered log as the result of
checking the same function. This tests declaration identity even
when both references have exactly the same type.

The result covers one assumption at an intermediate production state.
The remaining functions, the second assumption, stability under later
writes and the complete lowering remain open. Full production checker
and certificate pairs stay at 4/42 per snapshot. Installed verdicts
stay at 20/42. This proof runs alongside the installed driver.

With earlier dependencies cached, the six shared modules took 6.22 s
and the three input modules 12.96 s of summed guarded wall time.
Peak RSS was 1,458,388,992 bytes. Guard times exclude the queue.
The first and last compiled outputs were 4 min 41 s apart under
contention. All five axiom reports contained only `propext`,
`Classical.choice` and `Quot.sound`. This adds 25 theorem declarations
including private lemmas and controls, with zero prior proof edits.
One input exercises this template. No model or declaration names
are embedded in the Lean proof.

The 16 GiB guard stopped three exploratory builds during lookup,
caller instantiation and translation. Isolating the successful
lookup branch, proving the declaration scope before installing
the log and reducing translation at symbolic fuel kept the final
build within the guard. The local sandbox denied the shell wrapper
access to the guard lock. All nine checks ran individually through
`lane_lean.py` with the same flags and isolated output directories.

Run `experimental-instance-references` with the same five arguments
as `experimental-instance-collections` and a fresh output directory.
It rebuilds the collection gate first. The isolated host gate passed
at `a66299656` with exit 0, standard axioms and no `sorry`.
Independent review is pending.

## Numeric bodies and production annotations

G2 selections 18 and 19 now pair full production acceptance with
finite certificates. Both snapshots export identical inputs for each
selection. Together with 25 and 26, this brings the paired check to
**4/42 per snapshot**. The remaining three selections with an empty
constant schedule that reach body checking are 07, 14 and 15.
These are Consensus and the two stores. The numeric proofs use the
single-domain declaration pass in `InstanceInput`. They do not assume
the result of the broader callable gate.

| Lost Update request | Kernel result on the same graph | Corrupted packet rejected |
| --- | --- | --- |
| `one_proc` | Three-state closure | Rebuild the tree after removing one entry |
| `two_procs` | Five states, violation of `State::no_lost_update` at occurrence and slot 0 | Remove an interior state while retaining both endpoints and the failure label |

[InstanceIntFields](../../formal/experimental/f0029/InstanceIntFields.lean)
keeps the signed literal value through contextual checking for a record
field and a map comprehension. It records the map binder's pattern under
the selected atom type. [InstanceArithmetic](../../formal/experimental/f0029/InstanceArithmetic.lean)
checks the order, expected types and fuel of the production calls for
addition of a literal, map length, equality and implication. These are
static checking rules. Execution agreement for checked addition remains
open.

[InstanceRecord](../../formal/experimental/f0029/InstanceRecord.lean)
and [InstanceMembers](../../formal/experimental/f0029/InstanceMembers.lean)
use the actual field and variant tables. A local path must resolve in
the binder scope and a constructor must be unshadowed. Each input
uses the same proof for all six methods in source order, including
the unrequested `terminated` predicate. The initializer comes first.
Ordinary actions and predicates can occur on either side of the
[shared dispatcher](../../formal/experimental/f0029/InstanceDispatch.lean).

[InstanceProgram](../../formal/experimental/f0029/InstanceProgram.lean)
checks distinct write sites, combines the summaries of all six bodies
and adds the model reference writes. It proves the actual production
checker result, the selected init and next definitions, and the matching
state layout. [InstancePacket](../../formal/experimental/f0029/InstancePacket.lean)
proves that in any translator context with that checker state the
ordinary unit-zero type, resolution and pattern reads at every span
match the summary. Conversion reads are absent. The kernel also rules
out a checker result with the first direct integer field initializer
retyped as `Nat`. This control changes a recorded entry, leaving the
graph untouched.

The two inputs used the same nine guarded Lean invocations from
`InstanceInput` through `InstancePacket`, including the installation's
`FiniteVerify`. With dependencies cached, summed wall time and maximum
RSS were 14.98 s and 1,167,802,368 bytes for 18 and 14.56 s and
1,176,141,824 bytes for 19. All axiom reports contained only
`propext`, `Classical.choice` and `Quot.sound`. The original three
fixtures also passed after extracting the dispatcher. This adds 18
theorem declarations including private lemmas and controls. Two old
theorems and the dispatcher moved unchanged. No prior proof bodies
were edited and neither selection required model-specific Lean.

Run `experimental-instance-numeric` with the installation, the original
every-N checkout at `989b0adf6`, a second clean detached checkout at
[14b535981](https://github.com/vrai-lang/vrai/commit/14b5359816e0e69c4e06a11c91357fd952af8559),
the current and pinned G2 captures and a fresh output directory, all
absolute paths. It runs the original five-example gate first and
builds the newer literal and annotation rules in a separate directory.
The [packet check](../../formal/experimental/f0029/instance_numeric.py)
requires the fresh installed CLI artifact to match both retained
artifacts after canonical encoding. It checks each receipt against
its own verification packet. The local run re-exported all 84 requests,
checked the retained artifacts and rejected changed report digests
under Python `-OO`. The isolated combined host gate with fresh CLI
results passed at `6d1b17667` with exit 0 and only the standard axioms.
Independent review is pending.

## Production translation assembly

[InstanceAssembly](../../formal/experimental/f0029/InstanceAssembly.lean)
reduces production `Tr.accept` to five computations on the recording
checker state. They are `stateOf`, `stepActOf` for each of init and
next, `typeOkOf`, and the ordered traversal of user predicates with
`statePred`. The equations for `trModel` and `trFull` are equalities
of `Except` results. They preserve the first error, including its
message. On success the result contains the typed init and step,
selected owner, deadlock policy, and the generated test if present
followed by all user tests. There are no ignored entries or property
errors in this frame.

The proof uses the actual production references and definitions.
It derives the absent settings from a single atom domain, no supplied
constants, no assumptions and the selected frame's tail. The effects
list is empty. For every position in the request, `positions` locates
the corresponding production term and name at that position plus the
length of the generated prefix. It also fixes the total test count.
Repeated references occupy separate positions.

[InstanceAssemblyCase](../../formal/experimental/f0029/InstanceAssemblyCase.lean)
discharges the reader, checker, reference and settings hypotheses
on each certified input. It pairs the equations with the experimental
finite certificate on that graph and selector. It requires no premise
that translation succeeded. Removing the first name fails even in
Dial's `stable` request, where another `bounded` remains.

Direct guarded checks reused the retained inputs, certificates and
compiled dependencies from the numeric gate. Both Dial selections,
Reading, tcommit, two_phase and both Lost Update selections passed
(five closures and two replays). The seven case invocations took
1.82 to 4.06 seconds each, peaking at 1,260,945,408 bytes RSS.
The shared module also built separately against the numeric family
revision, and both Lost Update cases passed again with that build.
Only `propext`, `Classical.choice` and `Quot.sound` appeared in the
axiom reports. This adds 14 theorem declarations including private
lemmas and controls, with zero changes to existing proof bodies and
zero model-specific Lean.

A separate executable check ran the nonrecording checker and actual
production `Tr.accept` on all seven inputs. It checked success, owner,
names including the generated prefix, count, policy and absence of
ignored entries and property errors. No result of this computation
is used as a proof. The equations alone leave successful translation of
the individual computations to prove. Agreement of the translated
semantics with the experimental certificate remains open.

Run `experimental-instance-assembly` with the same arguments as
`experimental-instance-numeric` and a fresh output directory. It
rebuilds that gate first. The combined run with fresh installed CLI
outputs and independent review are pending.

## Production layout and generated invariant

The three derivations of [`Completed`](../../formal/experimental/f0029/InstanceInput.lean)
now retain the declaration tables, the actual log of body writes
and the production model-reference writes. Previously the three
intermediate states were existentially quantified. The new statement
fixes their construction and quantifies only over the log. The reader
can still reason about an abstract accepted state. This matters for
cost. Letting the reader unfold the final tables on tcommit exhausted
four million heartbeats at `proof.resolution.reference` after 214.50
wall seconds. Applying the reader proof to abstract tables before
supplying the recorded state took 1.74 wall seconds under the same
limit.

[InstanceState](../../formal/experimental/f0029/InstanceState.lean)
identifies the result of `Front.run` by determinism. On this state
`Tr.stateOf` returns the selected nominal ID and the core type in the
experimental plan. `Tr.typeOkOf` succeeds with no generated test, and
the experimental plan independently has no generated test. Replacing
just the selected record kind by an abstract declaration preserves
the state ID but makes production layout fail.

For each possible successful output, `remaining` gives an equivalence
between production acceptance with that output and successful
translation of init, next and the ordered predicate bodies with those
terms assembled into that output. Success of these three computations
is still open. The seven inputs do not exercise a nonempty generated
prefix. The general `bodies_iff` lemma allows one.

All seven selections passed the expanded `experimental-instance-assembly`
proofs in direct guarded runs. With the previous dependencies, exported
inputs and verification modules cached, 56 successful Lean invocations
took 95.43 summed wall seconds and peaked at 1,262,583,808 bytes RSS.
The seven `InstanceState` checks accounted for 11.98 seconds with a
maximum of 1,240,743,936 bytes. Both new axiom reports on every input
listed only `propext`, `Classical.choice` and `Quot.sound`. The kernel
still rejected tcommit paired with two_phase at the graph equality.
The change adds seven theorem declarations including the extracted
reader proof and edits four existing proof bodies (three derivations
of `completed` and `agreement`). No model-specific Lean was added.
The isolated host gate passed at `e2771f3c9` with exit 0, standard
axioms and no `sorry`. Independent review is pending.

## Fixed certificates on the production translation

Two inputs now reach `Tr.accept` and the plain safety judgment
`Pipeline.Surface.ElabSafe (Tr.Frontend.tr g) name` on the **original**
graph and selection. Each proof starts with a fixed certificate. The
production translator and the experimental lowerer may emit different
terms.

| Request | Finite proof | Fixed induction | Policy |
| --- | --- | --- | --- |
| G2 tcommit, three_rms | 34 states | Proved independently | Deadlock check disabled |
| [publish](../../formal/experimental/f0029/fixtures/publish.spock), workers | 4 states | Open progress obligation | Deadlock check enabled |

[InstanceTransfer](../../formal/experimental/f0029/InstanceTransfer.lean)
uses the every-N lane's `OutcomesAgree`. It requires the actual
assumption and invariant results in order, initialization and next
results including faults, and the same deadlock policy. For **every**
state tree, `sameTree` proves equality of both Boolean `checkTree`
results by rewriting the global and per-state checks. In particular
the tree need not be a closure. The finite proof uses this equality
on the original tree followed by production `checkTree_sound`. The
fixed induction proof instead transports the safety conjunct of
`Induction.Result` through agreement on all states.

[InstanceOrigin](../../formal/experimental/f0029/InstanceOrigin.lean)
uses `acceptedFull` and `familyAgreement` from the pinned every-N
checkout at [14b535981](https://github.com/vrai-lang/vrai/commit/14b5359816e0e69c4e06a11c91357fd952af8559).
Both are specialized at the original number of labels. Determinism of
`Machine.produce` identifies the checked input, and the kernel checks
that substitution recovers the original graph and request. This step
reuses existing model-specific translation and evaluation proofs for
each protocol. It imports neither the every-N induction result nor its
production safety theorem.

[InstanceClosure](../../formal/experimental/f0029/InstanceClosure.lean)
requires the finite reader's graph and selector to agree with this
export. Removing the first state of each tree fails both evaluators.
Pairing the valid tcommit certificate with the valid publish translation
fails at the kernel equality in `sameExport`.
[InstanceInductive](../../formal/experimental/f0029/InstanceInductive.lean)
checks the projected fixed request against the export and imports no
finite verification result. For publish, fixed initialization passed,
but the fixed progress tactic in `InductionSafety` could not establish
a successor under the disjunctive guard. This is an open proof. The
finite gate retains the default deadlock check.

Run `experimental-instance-transfer` with the installation, a clean
detached every-N checkout at the revision above, and a fresh output
directory, all absolute paths. The [installed checks](../../formal/experimental/f0029/instance_transfer.py)
request finite certificates for both inputs, fixed induction for
tcommit and every-N induction on the unchanged publish graph. The
family report must bind that same graph and the two-worker anchor.
The gate runs the pinned production recipe and checks the three
fixed transfers separately. The pinned recipe also builds
`FamilyPublishSafe` for every positive size. Its family safety proofs
are outside the imports of these transfers. The installed every-N
receipt and this separate production proof use different templates.
The results add no new installed receipts or G2 verdicts. The driver
continues to certify the experimental semantics.

**Direct measurements.** All 149 installed modules from the D1/D2
build matched the local proof path byte for byte. With the common
production and family dependencies cached, 77 guarded invocations
rebuilt the two input-specific derivations, the publish proposal and
the fixed certificate checks in 158.82 summed wall seconds, peaking
at 1,480,540,160 bytes RSS. The tcommit packet came from the earlier
installed run. Its rebuilt induction summary matched the retained
subject. The six additional transfer invocations took 6.03 seconds
and peaked at 1,143,799,808 bytes. Nine separate invocations for the
installed every-N templates and the production publish proof took
11.10 seconds. The installed proof reported carrier `Worker`, anchor
2 and default deadlock checking. All new positive axiom reports had
only `propext`, `Classical.choice` and `Quot.sound`.

The change adds nine theorem declarations including one private
lemma and the export equality. It edits no earlier proof bodies
and adds no protocol-specific Lean. Independent review and the
combined gate with fresh installed CLI reports are pending.

## Literal range aliases

The two selections of [guarded.spock](../../formal/experimental/f0029/fixtures/guarded.spock)
have the same graph, keys and requested invariant. Only the selected
value of `LIMIT` changes. This example has no atom domain. The map
key uses `type Slot = 0..2`. Its value and the scalar field each
use `0..=3`. The action and predicate both index a neighbor and
depend on short-circuit evaluation.

| Selection | Experimental result | Recheck on the quoted production model |
| --- | --- | --- |
| guarded, 2 | 36-state closure and fixed induction | `checkTree` and `Safe`. Dropping the first state fails. |
| exposed, 3 | `stepFault` on the initial state | `IsTrace`, fault in `next`, `replayErr` and `¬ Safe`. Initialization is clean and both predicates return true. |

**Kernel results from the graph.** The original type allocation proof
already records an alias with its declaring unit. The field reader
previously refused that entry. [InstanceRangeBounds](../../formal/experimental/f0029/InstanceRangeBounds.lean)
proves the production endpoint check including the predecessor rule
for an exclusive upper bound. Both the literal and its predecessor
must fit signed 64 bits to use that key. The controls exercise both
ends of the signed interval. [InstanceRangeAlias](../../formal/experimental/f0029/InstanceRangeAlias.lean)
proves the first lookup and a subsequent cache hit.
[InstanceRangeFields](../../formal/experimental/f0029/InstanceRangeFields.lean)
and [InstanceRangeLayout](../../formal/experimental/f0029/InstanceRangeLayout.lean)
allow any list of literal range columns or maps from that alias
to a literal range. [InstanceRangeDefine](../../formal/experimental/f0029/InstanceRangeDefine.lean)
handles one root unit with one such alias preceding one record.
This scope excludes alias chains and computed endpoints.

[InstanceRangeCache](../../formal/experimental/f0029/InstanceRangeCache.lean)
proves that subsequent writes retain the original expression at an
occupied key. For the two inputs the key is `1` and the expression
is still the literal `2`, at its original span in unit zero, with
the predecessor flag set. [InstanceRangeCase](../../formal/experimental/f0029/InstanceRangeCase.lean)
connects the selected checker continuation, source field order, type
ID, unit, alias memo and core layout to the exact experimental witness
and finite certificate. Pairing the exposed replay with the guarded
selection fails the kernel equality in `sameSelection`.
[InstanceRangeFixed](../../formal/experimental/f0029/InstanceRangeFixed.lean)
also checks that the fixed guarded proof has that same target with
no auxiliary assertions.

**Output comparison.** [InstanceRangeOutput](../../formal/experimental/f0029/InstanceRangeOutput.lean)
runs production `Tr.accept`, quotes its complete `Pipeline.Model`
and compares the literal back to that output. This executable check
requires the expected owner and invariant order, generated range test
first, no ignored settings or property errors and the original deadlock
policy. The kernel establishes the table above on the literal with
checked 64-bit arithmetic. It also proves equality with the experimental
source evaluator for the initial results, assumptions, deadlock policy
and, at every state in the packet, the ordered successor list with
duplicates, step fault bit and all predicate results. The exposed
packet contains only the initial state.

**Remaining proof.** Neither a successful executable comparison nor
the proof about the literal establishes `Tr.accept` in the kernel.
Closed reduction stalls at production string-keyed lookups. The first
range checkpoint reached `defineTypes`. The [next checkpoint](#range-aliases-at-callable-body-entry)
handles the callable declarations and constant checking with the alias
in scope. Body checking, translation of the three bodies and final
model equality remain. The [generated test](#generated-range-invariant)
requires preservation of the earlier integer sites. This is a separate gap
from independent source semantics and the scope classification.

Run `experimental-instance-ranges` with the same installation, the
completed output of `experimental-instance-transfer` and a fresh
directory, all absolute paths. The gate compares every installed
module with the shared dependency tree before reuse. It captures
new installed packets, requests explicit replay, rejects replay
under the sibling selection, rebuilds the instance modules and checks
the swapped selector control. The fixed proof only enters the final
guarded check. No installed code, strategy or receipt format changes.

**Cost at this checkpoint.** A direct rebuild using both saved
packets, the 149 matching installed modules and cached production and
family imports took 149.22 summed wall seconds for 34 guarded Lean
invocations. The 11 invocations of new modules took 39.59 s of that.
Peak RSS was 1,601,699,840 bytes. The separate swapped-selection check
failed as expected in 2.38 s. The three rebuilt certificate summaries
matched the saved summaries byte for byte. The new proofs reported
only standard axioms. This adds 30 named theorems including private
lemmas, one anonymous boundary control and no edits to earlier proof
bodies. Both selections use the same finite proof template. The
isolated installed CLI run and independent review remain pending.

## Range aliases at callable body entry

On both selectors [InstanceRangeCalls](../../formal/experimental/f0029/InstanceRangeCalls.lean)
proves that the production checker declares the callables, derived
items and specifications. The method and function-definition tables
still agree at every key, including misses. The selected init, next
and invariant resolve to their source declarations.

The old premise required every entry of the type name table to be a
nominal ID. `cannotErase` proves that no list of IDs can satisfy this
premise in the actual state. The table also contains `Slot` as an alias.
[Columns.Visible](../../formal/experimental/f0029/InstanceColumns.lean)
instead requires every positive ID lookup used by the signature reader
to agree with the production table. The proof still checks the root
scope, builtins and type arguments. It does not treat an alias as a
nominal type or admit an arbitrary alias in a method signature.

[InstanceRangeSites](../../formal/experimental/f0029/InstanceRangeSites.lean)
characterizes the type recorded at every root span after the alias and
field annotations. The upper endpoint is occupied. The selected
`LIMIT` span is fresh. [InstanceRangeLimit](../../formal/experimental/f0029/InstanceRangeLimit.lean)
uses that distinction to check both production constant loops in order.
The selected integer translates and evaluates to the same value as the
experimental source and core, 2 for guarded and 3 for exposed. There
is no recorded conversion. The proof retains the alias and the original
exclusive endpoint in the bound cache.

`entry` equates the actual `checkModelInfo` call with `Calls.atBodies`
on the resulting state. This leaves `defineCallables`, model lowering,
pending checks and recursion marking in the continuation. Neither
selection yet has a kernel proof of full production acceptance.
The same `experimental-instance-ranges` gate checks both.

**Reuse boundary.** The every-N proof of `define_bodies` at
`14b535981` takes `Tables.scope`, which again requires the exact
nominal table, and `Start.plain`, which excludes a constant declaration.
Its individual `single_loop` and `body_cons` lemmas need neither.
Use those with the proved signature lookups and the actual recordings
when checking the bodies. The positive generated range test has a
[separate translation proof](#generated-range-invariant).

This checkpoint adds 14 named theorems, removes the private
`intType` extraction and changes 12 existing declarations. Eight
proof bodies changed. Four changes affect only premises
(`withColumn`, `arguments`, `walk` and `build`). The range examples
use one template. No checker, installed driver or every-N module
changed.

**Direct checks.** With the retained inputs and dependencies, 27
guarded Lean invocations against `14b535981` took 154.99 summed wall
seconds. Both packet proofs and the guarded fixed proof passed again.
The five invocations for the three new modules took 9.07 seconds
of that. Against the older G2 pin `989b0adf6`, 13 shared modules
and 44 case checks took 167.88 seconds. These covered field and
callable checks on all 13 distinct exports in the 12-model field
group, eight empty schedules, five nonempty type sweeps, the
substituted-body control and both literal and post-declaration
checks for 28 and 29. Peak RSS across the 84 invocations was
1,918,025,728 bytes. All 67 printed axiom reports listed only
`propext`, `Classical.choice` and `Quot.sound`. These focused checks
reused earlier reader proofs and did not rerun downstream G2
certificates. The isolated installed gate and review are pending.

## Production settings after the range bodies

[InstanceDirect](../../formal/experimental/f0029/InstanceDirect.lean)
proves the settings pass for any number of atom domains and supplied
constants, including zero. The input has direct init and next references,
no assumptions or filters, a written invariant list and optionally a
deadlock setting. This pass reads the original entries after the
declaration and constant passes. It retains the order of the invariants
and the reference writes, including their source spans.

[InstanceDirectEnd](../../formal/experimental/f0029/InstanceDirectEnd.lean)
uses `single_loop` and `body_cons` from the every-N proofs. It transports
the actual log from one body to the next, discharges the empty diagnostic
and pending-queue cases, and requires an acyclic action graph before
recursion marking. [InstanceRangeEnd](../../formal/experimental/f0029/InstanceRangeEnd.lean)
checks the three header signatures and their order on both selectors.
For **every** ordinary recording log, the production settings pass
succeeds on the declared table. Giving `next` the resolvable initializer
instead proves the receiver error in `Check.behavior` at the offending
reference. These proofs do not assume successful body runs.

The separate `afterBodies` implication still needs `Visits` for init,
next and positive and an empty final call graph. Each visit requires
the exact production body result, including all prior recordings and
the restored caller context. Only the executable check has crossed
the body boundary so far. On both selectors it observed 106 additional
type entries, three pattern entries and 16 resolutions, increasing to
19 after settings. There were no recorded conversions, resolution
conflicts, pending items or call edges. These observations supply no
theorem premises.

Run `experimental-instance-range-settings` with the installation,
the completed transfer and range directories and a fresh output
directory. It reuses both CLI packets. The four direct Lean invocations
with retained imports took 30.28 summed wall seconds with a peak RSS
of 1,438,679,040 bytes. All ten printed axiom reports listed only
`propext`, `Classical.choice` and `Quot.sound`. This adds 14 named
theorems including the receiver control and a private lemma. It
changes no existing proof bodies or installed code. The isolated
host gate and independent review are pending.

## Generated range invariant

Both selections now have a kernel proof for the **first invariant**
of the quoted production model. It checks the key and corresponding
value at every member of the actual map domain, then checks the scalar
field. The map keys range from 0 through 1. Values and the scalar
range from 0 through 3. The user predicate `positive` follows this
test and has a separate translation obligation.

[InstanceRangeKeys](../../formal/experimental/f0029/InstanceRangeKeys.lean)
proves every bound lookup from the source-order sequence of writes,
including duplicate keys and misses.
[InstanceRangeDomain](../../formal/experimental/f0029/InstanceRangeDomain.lean)
proves `trBound` and `tyDom` on recorded root literals with no conversion
or specialization. [InstanceRangeTest](../../formal/experimental/f0029/InstanceRangeTest.lean)
builds the open predicate for a record containing a ranged map and
a scalar with the same range as its values.

The [interval proof](../../formal/experimental/f0029/InstanceRangeIntervals.lean)
and [generated test](../../formal/experimental/f0029/InstanceRangeGenerated.lean)
use one template specialized to the two fields and endpoints of
`guarded.spock`. Clearing just the exclusive flag at key `1` changes
the translated upper endpoint from 1 to 2. Overwriting that endpoint's
recorded type with `Bool` breaks the preservation premise.

`testResult` proves the exact typed output of production `typeOkOf`
for every ordinary log that retains the earlier integer recordings.
`generatedSlot` proves that this term's expression is the first one in
the literal model used by the packet recheck. The experimental plan
has a generated test too. Expression equality with that other test is
not asserted. `atStart` instantiates the production result with the
actual declaration log. To connect it to `Front.run`,
`prefixFromBodies` still requires the three body runs, no outgoing
calls and preservation of the earlier integer sites. The full
graph-to-output proof remains open.

The extended `experimental-instance-range-settings` recipe runs
these seven additional checks sequentially after the range gate.
With the earlier imports cached, the new modules took 11.40 summed
wall seconds with peak RSS of 1,231,470,592 bytes. All 20 axiom
reports listed only `propext`, `Classical.choice` and `Quot.sound`.
There are 21 new named theorems and no prior proof edits. The
isolated gate and review are pending.

## Body writes after range declarations

[InstanceRangeSegment](../../formal/experimental/f0029/InstanceRangeSegment.lean)
uses the existing every-N `Segment.run` field to carry the declaration
log into a sequence of production bodies. The finite vacancy test
accounts for writes at both ends of the alias, both ends of every
range field and the selected constant. A segment cannot write to a
previously occupied site. Its frame property therefore preserves
every earlier integer type, including the ones the generated test
needs. The checker prefix requires a present annotation summary and
proves that applying it to the declaration log yields the final notes.

The call graph premise now asks for no successors at every key.
This is the equation a segment supplies and the recursion check reads.
It allows a key that maps to an empty list. The new
`prefixFromSegment` reduces the checker and generated invariant to
one annotated derivation for the three bodies, distinct and vacant
write sites, and empty outgoing lists.

Both selections have a kernel proof that the three root expression
sites are distinct and vacant. Adding the alias upper endpoint or
the selected constant makes the freshness premise false. A separate
executable check reads every new type write from the production
checker. On each selection all 106 were distinct and vacant and the
table grew by 106. That observation does not supply the segment
derivation or discharge its proof obligations.

The extended `experimental-instance-range-settings` gate includes both
checks. With earlier imports cached, nine sequential guarded runs took
16.82 summed wall seconds and peaked at 1,229,586,432 bytes. All 31
printed axiom reports listed only `propext`, `Classical.choice` and
`Quot.sound`. Six new theorems, three existing premise changes and
zero edits to existing proof bodies. No installed code changed.
The isolated gate and independent review are pending.

## Production initializer with a range alias

For both selections [InstanceRangeInit](../../formal/experimental/f0029/InstanceRangeInit.lean)
proves a visit for the first method of the actual file and reduces
`Check.defineCallables` to the remaining two bodies. The residual loop
runs with the initializer's recordings and the caller scope restored.
The visit has no outgoing edges and preserves all earlier integer
recordings. Its summary gives the actual notes used by the next body.

[InstanceRangeMap](../../formal/experimental/f0029/InstanceRangeMap.lean)
reads the cached range alias under a local scope even if the log
already contains non-integer writes. The map binder records the
`Slot` interval for the pattern. Under the value field's range hint,
the literal still records `Int`, so the comprehension records
`Map<Slot, Int>`. The production checker accepts that type without
recording a conversion. The kernel also proves that replacing this
annotation by the declared map type gives a different result.

The every-N record rule requires a complete table of nominal names.
That premise contradicts the alias lookup here.
[InstanceRangeRecord](../../formal/experimental/f0029/InstanceRangeRecord.lean)
uses the existing one-way visibility proof for just the record owner.
It reuses the field and base checks. The production record loop proof
overlaps the every-N implementation until the two can share this
weaker premise. The every-N sources are unchanged.

Four additional sequential guarded runs under
`experimental-instance-range-settings` took 5.60 summed wall seconds
with cached imports, peaking at 1,225,326,592 bytes. All ten printed
axiom reports listed only `propext`, `Classical.choice` and `Quot.sound`.
Six new named theorems, four reusable evidence builders and one
initializer derivation shared by both selectors. No previous proof
bodies changed. The isolated gate and independent review are pending.
The production checker proofs for `next` and `positive` and all three
body translations remain open.

## Translating the range initializer

Checkpoint 11 uses the pattern type in the production log to translate
the domain of the map comprehension. [The generic rule](../../formal/experimental/f0029/InstanceRangeMapTr.lean)
reads both endpoints and the exclusive flag. [The application](../../formal/experimental/f0029/InstanceRangeInitTr.lean)
proves the selected alias has normalized keys `"0"` and `"1"` while
the domain is still `0..<2`. The first attempt failed to identify
these keys by unification. An explicit kernel equality now links the
recorded pattern and the interval. The proof uses the actual initializer
visit and only the recordings read by the translation.

The three additional guarded checks for the shared rule, `guarded`
and `exposed` passed with cached imports in 4.14 summed wall seconds.
Peak RSS was 1,220,296,704 bytes. The six printed axiom reports contained
only `propext`, `Classical.choice` and `Quot.sound`. Seven new theorems
and no prior proof edits. The recipe is `experimental-instance-range-settings`.

## Production initializer action

Checkpoint 12 [assembles the two fields](../../formal/experimental/f0029/InstanceRangeInitAction.lean)
and proves that translating the checked initializer with its recorded
references yields the quoted production action. This uses the first of
three body visits. It does not assume the other two visits succeeded.
Both selectors passed the additional guarded checks with cached imports
in 2.00 summed wall seconds, peaking at 1,186,365,440 bytes. The four
axiom reports listed only `propext`, `Classical.choice` and `Quot.sound`.
Four new named theorems, no edits to previous proofs.

At the twelve-checkpoint reassessment, the shared map binder rule and
four final proofs cover the initializer on both selections. The next
increment would require separate checking and translation of `next`
and `positive`. Stop here for the Rust certificate bridge. Neither this
prefix proof nor the installed verdicts establish whole-model production
translation agreement.

The isolated rerun used archived sources at `292629cfc` for checkpoint
11 and `dc7506246` for checkpoint 12 with cached parent modules. The
five additional checks passed in 3.81 and 2.07 summed wall seconds
respectively. All ten axiom reports again listed only the three standard
axioms. This rerun did not repeat installed search.

## Boundary of the full checker proofs

All seven full checker examples use one file, direct selectors and one nonempty atom domain.
The original three exercise integer fields, literal record returns,
an actor dispatch and field comparisons. The G2 commit protocols add maps, variants,
sets, guards, quantifiers, helper calls and payloads via the every-N
proofs. Lost Update adds integer map values, addition and map length.
There are no auxiliary invariant projections,
imports, generic specializations or constraint filters here. This is
one-way production acceptance for the checked examples. It establishes
neither checker equivalence on arbitrary input nor general semantic
equivalence of the two lowerings. Of these seven, tcommit has the
additional production safety proofs above. The other six still require
body translation and outcome agreement. The installed proof format
and strategy selection are unchanged. All ten finite outcomes and corruption controls, SI-05,
full compatibility and human review remain graduation gates.
