# B1/B2 consumption of a Rust search

Experimental consumer for [#585](https://github.com/vrai-lang/vrai/issues/585).
The stock kernel [establishes both results](#full-verification-of-both-captures)
on the private B3 checkpoint-16 captures. The executable probes include
engine order and source receipt controls. No command here writes
`claim.json` or changes strict reporting.

## One input

B3 owns the [frozen interface at b015b197f](https://github.com/vrai-lang/vrai/blob/b015b197f3c85753f8925c5fbe52e0f41db744ad/docs/research/f0029-rust-evidence.md).
It independently records and rechecks the exact parent request, tool
pins, nonce, graph, bindings, lowering, settings, execution events and
public outcome. It validates the original JSON bytes, including duplicate
keys, before staging a private `rust-run.json`. The consumer has no search
entry point. Only B3 can distinguish the path actually observed from a
different legal path to the same failure.

[Packet](../../formal/experimental/f0029/RustSearchPacket.lean) reads
the frozen wire fields, ordered options and resolved invariant keys.
It retains the original IR declaration sites before decoding the program
and uses `CertifiedRun.readRows` for lossless tagged values. The typed
packet keeps the observed identity, witness origin, mandatory inventory,
cache status, raw exit and unexamined requests. Quotation, parsing,
serialization and transport are trusted. The digest must cover the exact
input bytes, never a reserialization of the typed packet.

[Links](../../formal/experimental/f0029/RustSearchLinks.lean) requires
the plain checker, recording pass, production translation, executed
program load, F0020 validation, F0029 producer and initialization, and
an engine-linked `Scope.Bound` on the actual parent options. This slice
admits atom declarations, init, next, an invariant list and disabled
deadlock. It refuses additional obligations. In particular, the two
mandatory entries remain initialization and type checks even with zero
generated predicates.

Each occurrence is aligned by position, before comparing names. Resolve
the written path with the path span. Match the whole expression span and
list entry against the classifier. Match the resolved function ID, file
and declaration span against the Rust request and IR table. Check the
generated prefix against production, F0029 and the source slots. Two
positions may refer to the same unique declaration. The legacy
single-name selector cannot express that case.

## What the endpoint must establish

[Rows](../../formal/experimental/f0029/RustSearchRows.lean) derives
both state representations from the same IR values. F0020's `bk` maps
to the tuple and sum layout. The independent source semantics receives
nominal records, retaining field order, map entries, atom ordinals and
nullary constructor tags. Other nested shapes are refused. `SameRows`
relates all three lists position by position.

| Case | Required by [Evidence](../../formal/experimental/f0029/RustSearch.lean) |
| --- | --- |
| B1 | Require a nonempty, duplicate-free cover with the observed count. Use `CertifiedRun.cover_ok` and `safe` for IR coverage and safety. Apply `checkLowering_sound` to obtain production safety. Sort only the F0029 lookup index, check its traversal is a permutation of the mapped cover and apply `Finite.certify` with `checkTree_sound`. Pass the original source order to `checkSafe` and `source_closure`. |
| B2 | [Direct IR replay](../../formal/experimental/f0029/RustSearchIR.lean) checks initialization, each actual constrained edge, clean prefix expansions and the first false invariant with defined step and predicates. F0020 safety transfer cannot identify a trace. Reverse the core rows once for both production named replay and F0029 replay. Derive the occurrence and physical slot from checked evaluation, require `Binding.reads` and the reported name, then check the chronological source trace with `checkReported` and `source_reported`. Other requests remain open. |

**Failure priority.** Rust can report a false invariant before expanding
the last state. Source replay prioritizes a step fault and then a
predicate fault over a false predicate. B2 checks that the final IR
expansion and every invariant evaluation are defined. It retains the
actual row conversion and requires `checkReported` for the reported
physical slot. CL-531's [engine order](https://github.com/vrai-lang/vrai/blob/24d9897b9412f5c1ec18f6c7c0c1e7f349b2480f/formal/experimental/semantics/SemEngine.lean)
checks slots in physical order before a step fault and then deadlock.
`source_reported` supplies `FiniteViolation` and `EngineNames` for those
same rows, plus the binding agreement and occurrence reading. The two
refusal statements use `checkReported_iff`. `refuse_mismatch` retains
the source replay refusal. `refuse_disagreement` rules out certification
at any slot when the final orders disagree. No fallback may relabel the
failure. Correspondence of `engineDiagnose` to the Rust implementation
is trusted and probe-checked. B3 must still bind the observed report.

The [quotation](../../formal/experimental/f0029/RustSearchQuote.lean)
reads one packet and proposes a result by evaluation. The
[concrete target](../../formal/experimental/f0029/RustSearchVerify.lean)
asks the stock kernel to establish that result on the quoted packet.
An executable success or a generic theorem with an unproved premise
cannot close this gate. The proof composes the production passes with
the packet proof and checks equality to the final quotation. An opaque
operation or exhausted budget leaves the input uncertified.

## Downstream receipt interface

The B3 proof target stays `Run.verified : Established capture.1 capture.2`.
Import [RustSearchReceipt](../../formal/experimental/f0029/RustSearchReceipt.lean)
downstream of that proof. The statement lives in `F0029.RustSearch`.

```lean
theorem Established.receipt {p : Packet} {r : Result} (h : Established p r) :
    ∃ s : _root_.Scope.Receipt SourceSem.Val, ReceiptFor p r s
```

Use `obtain ⟨s, h⟩ := Run.verified.receipt`. Keep the packet and result
indices. The source receipt alone cannot identify a Rust invocation.

* `h.checked` retains the same engine-linked binding, production
  translation, F0020 validation, F0029 producer, ordered inventory and
  original rows. `h.accepted` proves #581's own receipt check succeeds.
  `h.source` gives the finite source claim or the replay, engine diagnosis
  and source reading of the failure. For a fixed packet and receipt,
  `h.result_eq` rules out a different result summary.
* **Effects generation** can use the recorded state, `Links.translated`
  and `Tr.accept_iff` on `Links.accepted` for the selected graph.
  `Links.restrictions` proves the recorded effects table is empty.
  A generated plain model needs its own evidence. Transferring its
  result to an effectful input requires a separate correspondence proof.
* **#576** can also import [RustSearchReading](../../formal/experimental/f0029/RustSearchReading.lean).
  `h.production` gives `ElabSafe` or `ElabUnsafe` on the selected graph
  and model only. A family consumer must identify its exact anchor,
  including options and ordered requests. Every positive size still
  needs the family theorem. A mutant needs its own replay.

**B3 checkpoint 24.** [eaf9880e8](https://github.com/vrai-lang/vrai/blob/eaf9880e8db90a9609b1385e4f6eab9b69958908/docs/research/f0029-rust-capture.md#24-installed-source-verdicts)
pins `50917b9b7`. Keep that endpoint and the [frozen private wire contract](https://github.com/vrai-lang/vrai/blob/b015b197f3c85753f8925c5fbe52e0f41db744ad/docs/research/f0029-rust-evidence.md#semantic-check-by-f0029).
B3 binds the exact packet bytes, nonce and model and compares the
projected result to its observed run. JSON, counts and executable
proposals cannot supply `Established`. The projection adds no verifier
imports and writes no claim. Issuance awaits review and host acceptance.

| Gate | Downstream check on retained captures | Outstanding |
| --- | --- | --- |
| B3-01 | Three-state closure gives `ElabSafe`. Changing the count to two is refused. | Installed acceptance |
| B3-02 | Five-state replay gives `ElabUnsafe`. Changing occurrence or slot alone is refused. | Installed acceptance |
| B3-03 to B3-06 | Both receipts exclude proof-only mode. | B3 owns custody, inventory, refusal, CI and cost checks. |

[Controls](../../formal/experimental/f0029/RustSearchReceiptControls.lean)
run under `experimental-rust-search-receipt` with the arguments of
`experimental-rust-search-controls` and shared `Pipeline.Surface.Tr.Reading`
and `Pipeline.Surface.Verify`. Four guarded invocations with both verifier
proofs cached took 3.42 s total wall, peak RSS 1,027,883,008 bytes.
All seven axiom reports used only the three standard axioms.
Two separate import checks found identical graphs. The receipt and
optional production reader add two downstream modules and 18 library
modules beyond the 318 in the verifier. This does not close the
[#577 statement audit](https://github.com/vrai-lang/vrai/issues/577).

## Fixture boundary

The original #581 firewall covered the staged sources only. At
`78cf29791` the Rust consumer also loaded a Lost Update fixture through
`CertifiedRun.Request`, `Pipeline.Witness` and `Pipeline.WitnessInput`.
The IR path via `Cert.Spock` imported the `SpockIR` umbrella, including
`SpockIR.SymExample`. Those builds cannot establish fixture independence.

[`Pipeline.WitnessCore`](../../formal/Pipeline/Pipeline/WitnessCore.lean)
now contains the unchanged `clean`, `replayNamedInvC` and
`replayNamedInvC_sound`. The Lost Update adapter imports this core.
`CertifiedRun.Request` imports only the core for named replay.
`Cert.Spock` imports the general IR modules directly.

The [consumer firewall](../../formal/experimental/f0029/rust_imports.py)
walks every project import from `RustSearchQuote`, including shared
parents. It requires exact agreement with the [239-module inventory](../../formal/experimental/f0029/rust-search.modules).
Only `Init`, `Lean` and `Std` are treated as toolchain libraries.
`RustSearchProbes` and `SemCorrupt` are allowed separately for controls
and the import audit. Neither is available to the verifier.
The source test plants a Lost Update import in `CertifiedRun.Request` in
memory and requires rejection at that edge. The [compiled audit](../../formal/experimental/f0029/RustSearchImportAudit.lean)
reads Lean's loaded import graph and compares every project edge with
the source graph before running either capture. This detects stale
parents with different imports. It does not attest to the bytes or
semantics of a cached module with unchanged imports. The final proof
adds a [separate inventory](../../formal/experimental/f0029/rust-proof.modules)
of 79 project modules to the 239 generic modules. A second compiled
audit starts at `RustSearchVerify` and checks this entire closure.
The 318 modules exclude both probes and the proof audit itself.

## Guarded build

The requested build of `43994f8e6` with the split source API failed
in IR membership, the contradiction proof and dependent matches.
Packet and row modules compiled. The follow-up uses `SpockCert.memB`
and its membership theorem for structural equality of IR values,
qualifies the source agreement predicate and fixes the probe syntax.

At `1f7804940` with #581 at `35d4f982c`, a clean output directory and archived sources passed
23 sequential invocations of `lane_lean.py` with one worker, a 16 GiB
limit and warnings as errors. The 16 pinned modules took 11.74 summed
wall seconds. The six consumer modules and probe definitions took
4.30 seconds. Peak RSS across both groups was 1,039,400,960 bytes.
These times exclude preparing shared imports. All 13 printed axiom
reports listed only `propext`, `Classical.choice` and `Quot.sound`.
That gate checked this allowlist on seven bridge declarations including
`verify_sound`, `refuse_mismatch` and `matchesResult_sound`.

The `24d9897b9` integration at `13ce9b2a4` added `refuse_disagreement`.
After free space recovered above 14 GiB, all 24 modules compiled.
The new audit rejected that build's cached path through
`CertifiedRun.Request → Pipeline.Witness`. At `196132689` ten shared
and compatibility targets and 25 pinned, consumer and audit targets
passed. The compiled audit rejected a second build with a direct import
of `Pipeline.Surface.GenG.LostUpdate` planted in a private copy of
`CertifiedRun.Request`.

With #581 at `36d3795fa`, the 18 pinned sources matched the Git object
byte for byte. The 26 guarded module checks took 16.26 summed wall
seconds with peak RSS 1,038,614,528 bytes, excluding shared dependencies.
All 19 axiom reports used only the three standard axioms above. The
compiled graph matched the 239 generic modules plus the two control
modules. Repeating the planted shared import still failed at that edge.
Independent review is pending.

The experimental translator still compares the same replay proof bytes
against `Subject.lean`. Its `just test` passed 20 of 21 tests both before
and after extraction. `test_inputs` has the same 16 stale Surface and
Pipeline module pins at both revisions. Only the witness source and
`Cert.Spock` pins and their manifest hashes changed here.

## B2 source receipt exercise

A fresh #273 Rust child on the unchanged `two_procs` selection exited
12 with five tagged states. The rendered rows matched the public trace.
A separate guarded probe decoded the exported graph and executed IR,
used `CertifiedRun.readRows` and `sourceRows`, and derived occurrence
zero and slot zero from the F0029 diagnosis. IR replay, F0020 validation,
production named replay and F0029 replay succeeded. Under an engine-linked
test invocation, the classifier admitted the binding and `checkB2Receipt`
accepted the original receipt for `State::no_lost_update`. It rejected
all 29 mutants. Supplying the wrong slot, wrong occurrence or reversed
trace as the original also failed. The probe took 0.65 seconds with
peak RSS 1,042,841,600 bytes.

This was executable evidence on a child trace. The test supplied the
parent options. No B3 packet was constructed, no custody was established
and no concrete theorem was proved. An alternative legal interleaving
can survive semantic replay. B3 must still check the original bytes.

## Checkpoints 13–16 with B3

The accepted checkpoint-12 consumer is `c5cf35658`. For integration,
m8-driver owns the private directory, installed launcher, packet
rechecks and reporting. F0029 owns the semantic gate. The launcher at
`82ceb790e` uses `RustSearch.Run.verified` with type
`Established capture.1 capture.2`. Keep that type and the byte contract
at `b015b197f`. A proposal or a component proof cannot authorize a reply.

The guarded `spock-cli` search tests at `46a882269` passed both cases
(68 filtered). The independent #273 comparison agreed. The original
capture-only installation returned strict exit 15 on both. Here are the
two private packet SHA-256 values for this run. Nonces vary by run.

| Model | Packet SHA-256 |
| --- | --- |
| one_proc | `6dea217eb3ff7cd7d22eeca2ef87e5d7ccbc3dd3d4c40ceafcb84f13f047026d` |
| two_procs | `b92e9beacc6699f38ac5edbd766649bd481129b94cd1363e672821db40b71fa3` |

| Scenario | Implementation | Verification evidence | Acceptance / remaining work |
| --- | --- | --- | --- |
| B3-01 | B1 cover on original raw rows | Engine 0, three states. Executable checks accepted and each omission with adjusted count failed. | Strict success still blocked. |
| B3-02 | B2 replay on the same chronological rows | Engine 12, five states. Executable checks named `State::no_lost_update`, occurrence 0, slot 0. Skipped edges and all 39 source receipt mutations failed. | Strict violation still blocked. |
| B3-03, B3-04 | Parent custody in B3, occurrence and declaration alignment in Lean | Real packets each have a single invariant. The probes check individual identity changes. | Exercise repeated requests and generated offsets together through the installed path. |
| B3-05 | Full `RustSearchVerify` and axiom gate | Both concrete proofs stopped reducing at `matchesResult`. Neither passed the axiom gate. | No claim. Test every missing link and verifier termination in B3. |
| B3-06 | Installed acceptance and performance | The Rust capture and the Lean checks ran separately. | Installed positive controls, CI and comparative timings remain open. |

On the unchanged one-process input, individual kernel probes for plain
`checkModel`, recording `Front.run` and `Tr.accept` all stopped reducing.
This is a proof gap, not a production refusal. Scope admission, IR loading
and F0029 production reduced. A separate obstruction in the B1 lookup
index reproduced even on the list `[1, 0, 1]`. The standard
`List.mergeSort` call did not reduce. The kernel now uses structural
recursion with a length bound. The proof of `ordered_eq` establishes
equality for every input and keeps the original runtime sort via
`csimp`. The small regression and the real three-state F0029 closure
both reduce. The capture order remains unchanged.

The two executable controls together took 0.64 seconds with peak RSS
1,032,912,896 bytes. The import audits counted 239 generic modules
and 241 with probes. In the #581 update only `SemCorrupt` changed
among the 18 staged Lean files. Check that one separately under
`--consumer` when updating the m8-driver staging pin.

## Kernel evidence on the private captures

The [component gate](../../formal/experimental/f0029/RustSearchKernel.lean)
reads each packet once and quotes the packet, proposed model and result.
`Inputs` checks the observation, scope binding in engine-linked mode,
IR load, lowering against that model, F0029 production and initialization.
`Components` requires slot and deadlock agreement. Both the diagnostic
and the full consumer run the same `validateRows`. The resulting
`RowEvidence` includes the following unconditional conclusions.

| Packet | What the kernel proved |
| --- | --- |
| one_proc | The three raw states cover every reachable IR state. IR safety transfers to the quoted model by F0020. The F0029 tree certifies, and the same ordered rows establish independent source safety. |
| two_procs | The five raw states replay in the executed IR. The converted trace has a clean named failure in the quoted model and a certified F0029 failure. Independent source replay and the modeled engine name the same diagnosis. The reported name is checked at occurrence 0 and physical slot 0. |

For each packet the kernel also proved refusal after dropping row 1
(zero based, adjusting the closure count) and after deleting the
candidate's predicates. Both controls require the checker to return
an error even if allowed to propose a different result.

`Components.establish` proves exactly how to finish. Supply plain
acceptance, recording, production acceptance, equality of its model
to the quoted model, and inventory alignment for the admitted binding
and produced core. The last two witnesses exist by `Inputs`. Only
then does `attach` use `source_closure` or `source_reported` to add
the full source domain claims. In particular the
[plain checker issue](https://github.com/vrai-lang/vrai/issues/273)
alone does not account for the recording and translation obligations.

With fresh #581 and consumer outputs and cached production dependencies,
29 sequential `lane_lean.py` invocations passed, 27.98 summed wall
seconds and 1,643,216,896 bytes maximum sampled RSS. The two diagnostic
proofs including controls took 2.24 and 2.54 seconds respectively.
All 23 axiom reports listed only `propext`, `Classical.choice` and
`Quot.sound`. The source and compiled import audits passed. The two
additional full verification attempts failed in 0.64 and 0.66 seconds
at `matchesResult` and the axiom gate rejected the incomplete proofs.
There was no resource stop and no claim. The installed launcher still
requires the original `Established` theorem. It cannot import this
diagnostic entry point under the 239-module policy.

## Where full verification stops

At `84f8c620c`, I tested the Lean entry points generated by
[m8-driver at d033be719](https://github.com/vrai-lang/vrai/tree/d033be719f456e9030c15d37576a7ce1c38b05b7/formal/experimental/f0029)
on both checkpoint-12 captures. Both readiness proposals matched,
and both import graphs matched before and after the failure. The
kernel rejected both full targets. Lean continued after the failed
declaration and emitted intermediate `verified.json` files equal to
the proposals. These files alone have no evidentiary value. The launcher
must require successful exit, the axiom audit and every other gate.
These were direct guarded checks of the two templates, separate from
the installed parent test.

The checkpoint-16 diagnostic packets have the same graph, requests,
executed program and raw states as the earlier captures. Their capture
and invocation identities differ. The first obstruction in the
one-process packet is in `prepare` before row checking. The production
selector in `Surface.Check.checkModelInfo` branches on
`model.splitOn "["`. The expression alone fails `decide +kernel`.
The selected model exists in the tree, so either branch selects the
original name with no substitutions. Reading, resolving that name and
building units reduce separately.

The next obstruction is the first type declaration. In
`declareTypes`, `declareTypeName` tests `st.names.contains "Proc"`.
Even an empty `Std.HashMap String TypeName` gets stuck selecting a
bucket with `mkIdx … (hash "Proc")`. The diagnostic used the stock
`cbv` tactic with `String.hash` opaque. Its proof-producing map
rewrites checked the recording pass through `declareSpecs`. That
prefix is insufficient to conclude checker acceptance. Neither an
evaluated hash nor a replacement map is an authorized premise.

An exploratory attempt to continue through all bodies with repeated
normalization reached the lane CPU limit at 900.07 seconds, with
1,546,649,600 bytes peak RSS. It produced no proof. The following
four checkpoints left whole-checker reduction alone.

## Four checkpoints on the checkpoint-16 packets

The [diagnostic leaf](../../formal/experimental/f0029/RustSearchFront.lean)
imports only the packet-specific `RustSearchKernel`. It keeps
`String.hash` and `Std.HashMap.toList` opaque to `cbv`. None of the
following changes the consumer, issuer, production checker or axiom policy.

1. `Selected.enter` proves the production entry equation by cases on
   the split result, using a checked direct model hit. Both modes retain
   the pure read, effects passes, model resolution and unit assembly.
2. `entered` proves that the actual production run resumes after
   `defineConsts` with no errors. The kernel checks the starting state's
   definitional equality to the state obtained in the first checkpoint.
3. `recursion` proves `markRecursion` succeeds in any traversal order
   when every action calls only leaves, never itself, and has room for
   the final empty round. `fork` covers two siblings. `rejectCycle`
   excludes a direct self-call. These are sufficient conditions. The
   actual reference table after checking bodies remains to be proved.
4. `order` checks the six production headers in order in both modes.
   `Bodies.pass` connects per-body proofs to the real diagnostic
   collector and pending-work drain. `finish` composes the conditional
   proof with the existing kernel row facts and `Tr.accept_iff`.

At `9e161aea5` the first open goal was `F0029.RustSearch.Kernel.First false`
for each packet. Unfolding it gives

```lean
let (owner, iface, f) := firstHeader false
∃ next, (inUnit 0 (defineCallable owner iface f)).run (atBodies false).2 = .ok ((),next)
```

The header is `State::init`. The exact input state follows the
production `fnItems` pass. The proof needs the callable and owner lookups,
the action context, and `stepBlock` on the `State` literal. The fields
check zero at `Int`, and the two map comprehensions bind `p : Proc`
with values `Read` and zero. Preserve the resulting state for `read`,
`write`, `next`, `no_lost_update` and `terminated`. The recording pass
needs the same sequence with all writes. Each pass also needs settings,
drains and the recursion premise. Then prove `trFull`, handle discipline,
equality with the candidate and complete `align` for the admitted
binding and produced core. `first_required` shows why the first goal
is necessary for this proof route. There is no evidence here that
the checker rejects the body.

I compared both private copies byte for byte with the checkpoint-16
inputs. With fresh #581 and consumer outputs and cached production
dependencies, all 31 sequential guarded Lean invocations passed in
32.16 summed wall seconds with 1,643,315,200 bytes maximum RSS. The
two front leaves took 5.78 and 5.65 seconds. All 31 axiom reports
listed only the three standard axioms above. The 239/241 import checks,
39 source receipt mutations and both packet controls passed. These
results carry no full-verification credit. Neither packet has a claim.

## Checking the scheduled initializer

[Advance](../../formal/experimental/f0029/RustSearchPlain.lean) retains
the actual result state of the production call, indexed by recording
mode. `Advance.resume` composes it with a proof for the remaining
schedule. The plain-mode proof asks for equality with the complete
input state. This is stronger than the existential `First false`.

On `one_proc`, reducing only this call first stopped at `exprBodyAt`.
Registering its stock equation exposed the scoped map comprehension.
Adding `mapOfAt.eq_def` closed the goal in 2.69 seconds. Both equations
are local to the proof module. No new literal rule was needed.
The guarded module build including the continuation and axiom checks
took 4.66 seconds and peaked at 1,271,742,464 bytes. Both reports used
only the three standard axioms. These measurements exclude imports.

The [recording bridge](../../formal/experimental/f0029/InstanceRustInit.lean)
closes `First r` for either value of `r` on both checkpoint-16 captures.
The first four checkpoints established the two equation registrations,
the plain continuation, the match to the production declaration state
and schedule, and the reusable `visitOne` rule. This last rule lifts
one checked body visit through `defineCallable` and `inUnit` with the
actual installed signature. It restores the caller's environment and
retains precisely the resulting log. No shared #587 file changed.

The remaining four checkpoints checked the recording result, applied
the same proofs to the second packet, checked the controls and measured
the marginal build cost. [InstanceRecord.initialPart](../../formal/experimental/f0029/InstanceRecord.lean)
reads the initializer from the selected graph. It uses the existing
[assignInteger and integerMap rules](../../formal/experimental/f0029/InstanceIntFields.lean),
including `mapValue` for the binder and signed literal result. Their
`Root.record` premise requires recording, which is why plain mode uses
the stock equations instead. A direct comparison of the restored state
exhausted 1.4 million heartbeats. Rewriting with `put_capture` closed
that equality at the same limit.

`Recorded` keeps the subject identity, exact production transition,
type, resolution and pattern notes, freshness outside the written
sites and an empty outgoing reference list for every key. Its state
is the actual declaration state updated by `putLog`. `recordedTail`
can resume at that state with a postcondition on the final state.
`rejectUnchanged` rules out using the plain result in recording mode
by reading the returned expression's type at its own source span.
The [crossed-input control](../../formal/experimental/f0029/InstanceRustSwap.lean)
loads the first packet with the second instance. The kernel proved
the graphs equal and the graph-selector pairs unequal. A separate
attempt to prove `sameInput` on that pair failed at kernel type checking.

The second application required **zero new or edited proofs**.
Both captures share a graph, so this measures reuse across selectors
in one source file. The batch adds 17 theorems including the controls
and edits no existing proof bodies. Fresh initializer outputs used
the same cached production, numeric, packet and schedule dependencies.
The table sums guarded wall and CPU seconds and takes the maximum
single-process RSS. It excludes dependency builds and failed attempts.

| Input | Plain wall | Instance input, dispatch and record wall | Recording bridge wall | Total wall | CPU | Peak RSS in bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `one_proc` | 9.55 | 3.30 | 1.33 | 14.17 | 9.39 | 1,272,299,520 |
| `two_procs` | 5.44 | 3.19 | 1.13 | 9.76 | 8.92 | 1,271,906,304 |

The crossed-input control added 1.35 seconds. All 11 sequential
invocations passed in 25.28 summed wall seconds. The 13 printed
axiom reports used only the three standard axioms. These are
diagnostic imports outside the 239-module generic consumer. The
consumer source and compiled import checks still passed at 239/241.

## Checking the remaining bodies

Four checkpoints extend `98a32b144`. The stock kernel proved
`F0029.RustSearch.Kernel.callables r` on both captures for either
value of `r`. It gives a state `t` such that
`defineCallables.run (baseState r) = .ok ([],t)` and `bodyPost r t`.
`swept` retains the corresponding `Bodies` proof for `Residual`.

1. [Actions](../../formal/experimental/f0029/RustSearchActions.lean)
   checks `read` and `write` after the initializer. The generic `calls`
   function invokes each actual scoped header in order, passing the
   returned state to the next call. The first error gives `none`.
   `callsContinue` requires success and a proof of the remaining list.
   In plain mode the two actions together preserve the entire state.
   The first reduction stopped at `binaryAt`, then `defaultBinaryAt`.
   Local checker equations suffice for the guards and map updates.
2. [Dispatch](../../formal/experimental/f0029/RustSearchDispatch.lean)
   reads the owner ID and method keys from the production tables and
   schedule. The kernel checks the result of `next` against the state
   obtained by applying the existing `Log.ensure` and `Log.edge` operations
   for both targets. The plan must exist. Plain mode still records calls
   in `refs` and `stepped`. `emittedEdges` describes the reference list
   for arbitrary targets. `rejectDroppedEdges` rules out claiming that
   the whole plain sweep returned the untouched state.
3. [Predicates](../../formal/experimental/f0029/RustSearchPredicates.lean)
   checks the entire remaining list, including the unused `terminated`.
   A definitional equation handles `fnBlock` for any Boolean body.
   Both predicates together preserve the dispatch result. The proof
   checks that the queue is empty and applies `drain_empty` to the
   actual production operation.
4. [Recording and composition](../../formal/experimental/f0029/InstanceRustBodies.lean)
   starts with the recorded initializer's log. `InstanceMembers` and
   `InstanceDispatch` supply the segments for the remaining declarations.
   `splitMethods` checks exact order and coverage. `separated` checks
   distinct type sites across the entire list. `callsOfVisits` lifts
   these visits to the same `calls` used in plain mode. `recordedPost`
   keeps the declaration state updated by the resulting log, the
   composed annotation summary and the outgoing edges at every key.
   Both modes use `Bodies.pass` for the production collector and drain.

The batch adds 19 theorems and edits one existing proof, `visitOne`.
It now applies `Family.Decl.visit_one` under the existing `run_root`
rule. Its statement is unchanged. No family or production source
changed. The second capture needed zero proof edits.

| Capture | Plain actions, dispatch, predicates (s) | Init bridge, members, composition (s) | Total wall (s) | CPU (s) | Peak RSS in bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| `one_proc` | 6.75, 5.46, 7.69 | 0.86, 2.89, 1.10 | 24.74 | 21.91 | 1,411,907,584 |
| `two_procs` | 5.73, 4.58, 5.47 | 0.65, 2.99, 1.09 | 20.51 | 20.17 | 1,403,994,112 |

These are the 12 successful sequential `lane_lean.py` checks of the
final sources, with cached parents through the plain initializer and
`InstanceRecord`. They exclude exploratory failures and staging. All
22 printed axiom reports used only the three standard axioms. The
239/241 consumer checks passed again. The diagnostic modules remain
outside that generic import closure.

## Production acceptance and translation inputs

Checkpoints 13–16 extend `b577d6d53`. On each original checkpoint-16
packet the kernel proves that `checkModel` accepts for either value of
the recording flag. It also proves that the recording state supplied
to the translator is the one returned by `Front.run`.

13. [Plain settings](../../formal/experimental/f0029/InstanceRustSettings.lean)
    runs `lowerModel false` in the root unit after dispatch and both
    predicates. It checks the selected state type, invariant keys in
    order and deadlock policy. `settings_ok` checks the first error,
    uses the actual post-lowering queue to discharge the second
    `drainPending` and checks its diagnostic result.
14. Recording uses `resolve_all` from the numeric family proofs on the
    actual final log. `lowerFrame` preserves the current unit, pending
    queue, callable and definition tables and reference graph.
    `configured` applies the same drain rule for either recording mode.
15. [Recursion](../../formal/experimental/f0029/InstanceRustGraph.lean)
    checks every outgoing edge of the final graph. Plain dispatch
    emits a star with distinct caller and targets. Recording checks the
    visits' outgoing lists against all declared headers and uses table
    absence outside them. Both proofs establish `Shallow`, so the
    existing `recursion` proof handles the production map traversal
    without computing hashes or assuming an iteration order. Adding
    a self-edge to the selected action falsifies this sufficient
    condition. `plainResidual` and `recordingResidual` close the two
    checker premises of `finish`.
16. [Readers](../../formal/experimental/f0029/InstanceRustReaders.lean)
    uses input identity and checker determinism to transfer the
    existing `Instance.Run.annotated` result to that recording state.
    This gives the state layout, selected actions and ordinary
    annotation lookups, including absent conversions. `requestRead`
    follows each invariant position through the written path's
    resolution to its definition and checks the packet name, occurrence,
    position, file and declaration span. A translator name fallback
    cannot supply the required resolution. Incrementing just the
    occurrence fails `declarationsMatch` on both packets.

An initial reader proof timed out on definitional equality across
effect clearing. `modelAfterClear` and `resolvedAfterClear` reason
about the preserved projections on abstract states. The final reader
module checks with a 500,000 heartbeat limit. The batch adds 28
theorems, edits zero existing proof bodies and changes no production
or family source. The second capture required zero proof edits.

| Capture | Bodies, settings, graph, derivation, readers (wall s) | Total wall (s) | CPU (s) | Peak RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| `one_proc` | 1.11, 16.36, 27.27, 9.03, 1.03 | 54.80 | 35.26 | 1,262,911,488 |
| `two_procs` | 5.04, 23.84, 17.15, 3.02, 1.01 | 50.05 | 39.76 | 1,270,497,280 |

These are ten successful sequential guarded checks on final sources,
including emitting `InstanceRustBodies.olean` and building the existing
`InstanceProgram` as `InstanceDerivation` for each packet. Earlier
dependencies were cached. Exploratory failures and staging are excluded.
All 32 printed axiom reports used only the standard three axioms.
Source and compiled import checks passed again at 239/241.

## Translating actions and invariant bodies

Checkpoints 17 through 20 use the same two checkpoint-16 packets.
All three production translations succeed on the state returned by
the recording checker. Their erased outputs match the corresponding
fields of the F0020 candidate in each packet.

17. [Inputs](../../formal/experimental/f0029/InstanceRustInputs.lean)
    fixes a witness from `readyForTranslation`. The empty effect
    bindings close `disciplineOf`. The actual state layout and start
    unit give `typeOkOf = .ok none`, so `CertifiedRun.generated` returns
    an empty list and the request offset is zero. The reader proof
    supplies type, resolution, pattern and absent conversion lookups
    at unit zero. The local reduction procedures propose closed
    annotations and supply only reflexivity. The kernel must check
    definitional equality at each use. It also checks the quoted
    layout and function inputs against their originals.
18. [Parts](../../formal/experimental/f0029/InstanceRustParts.lean)
    proves `initEq` with the production `stepActOf` in the empty local
    context. Generating the dependent equation for `Tr.Tm.inject`
    timed out even in isolation. Two definitional equations for
    `Tr.nullary` handle the last tag and a Boolean head followed by
    any nonempty tail, with the latter split on the ordinal.
19. `nextEq` uses the self context and action dispatch. `lookupKey`
    proves the body and signature lookups for every key using the
    declaration table's installation and absence facts. Translation
    can now inline calls without computing hashes or enumerating the
    physical maps.
20. `resolvedPredicates` proves the ordered traversal uses the
    resolved functions for the written invariant references.
    `invEq` compares the resulting list with the candidate.
    `parts` recovers the typed witnesses from the three successful
    comparisons. A translation error cannot supply a witness.
    `rejectSwapped` and `rejectSkipped` prove this same relation fails
    after exchanging the actions or deleting the invariant list.

| Capture | Inputs, parts (wall s) | Total wall (s) | CPU (s) | Peak RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| `one_proc` | 2.19, 6.58 | 8.77 | 7.88 | 1,337,098,240 |
| `two_procs` | 1.55, 8.83 | 10.37 | 10.12 | 1,330,331,648 |

These are four successful sequential guarded builds of the final
sources with cached checker dependencies. They exclude staging and
exploratory failures. All 20 printed axiom reports used only the
standard three axioms. The source and compiled import checks passed
at 239/241, including rejection of the planted fixture import. The
batch adds 34 theorems and edits zero existing proof bodies. The
second packet needed zero proof edits.

## Full verification of both captures

At checkpoints 21 through 24 the stock Lean kernel accepted
`F0029.RustSearch.Run.verified : Established capture.1 capture.2`
on each unchanged checkpoint-16 packet. These are concrete proofs
with no outstanding premises. Their scope is the quoted packets.

| Selection | Result | Obligations joined in `Established` |
| --- | --- | --- |
| `one_proc` | `closure 3` | IR cover and safety, F0020 transfer to the production model, F0029 finite certificate and independent source safety |
| `two_procs` | `invariant "State::no_lost_update" 0 0 5` | Direct IR replay, production named failure, F0029 replay and independent source violation with engine diagnosis agreement on the same five chronological rows |

21. [Production](../../formal/experimental/f0029/InstanceRustProduction.lean)
    assembles `trModel` from typed witnesses, resolved settings and
    the empty generated prefix. Equality to the candidate includes
    the complete configuration, deadlock flag and empty auxiliary
    inventories. Flipping only the flag contradicts the translation.
22. `completeModel` uses that same model in `trFull`. It preserves
    the ordered declaration names, state name and layout and checks
    that the result is stateful with no ignored settings, temporal
    properties or property errors.
23. [Inventory](../../formal/experimental/f0029/InstanceRustInventory.lean)
    proves `CertifiedRun.claims` gives one claim per written reference
    with its resolution, path span, position and predicate. The proof
    of equal lengths rules out truncation in the zip. `alignment`
    checks the original `align` and `alignOne`, using the recorded
    resolution table and the declaration directory. It compares IR
    action and declaration sites, source expression occurrences, slot
    readings, offsets, counts, predicates and exclusions. It requires
    specific refusals for a shifted occurrence, missing action sites,
    missing function sites, a generated slot substituted for a request
    and a doubled request list. Both actual packets have one request
    and zero generated predicates. Doubling one list in isolation is
    a corruption control. Valid repeated references and a nonzero
    generated offset still need integrated examples.
24. Uniqueness of admission and production identifies the binding and
    core with the witnesses in the component proof. `finish` combines
    both checker passes, full translation, discipline, model equality
    and inventory alignment with those components. The unchanged
    target statement in [RustSearchVerify](../../formal/experimental/f0029/RustSearchVerify.lean)
    now checks the freshly quoted packet and result against the proved
    pair. Loading the one-process derivation with the two-process
    input failed at that equality and the endpoint audit (0.71 s).
    This equality concerns decoded values. B3 retains responsibility
    for byte identity, physical observation, custody and the nonce.

| Capture | Production, inventory, verifier, proof audit (wall s) | Total wall (s) | CPU (s) | Peak RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| `one_proc` | 1.23, 1.66, 0.83, 0.62 | 4.34 | 3.90 | 1,277,001,728 |
| `two_procs` | 1.12, 1.66, 0.62, 0.60 | 4.00 | 3.74 | 1,277,804,544 |

These are eight sequential guarded checks on the final sources with
parents through `InstanceRustParts` cached. They exclude staging and
exploratory attempts. An early inventory proof spent about 33 seconds
checking equality of resolved models. Projecting the preserved entries
through effect clearing avoided that cost. All 16 printed axiom
reports used only `propext`, `Classical.choice` and `Quot.sound`.
The batch adds 17 theorems including the result control and edits one
existing proof body, `Run.verified`. The second capture needed no proof
edits. The executable controls passed again in 0.91 s, including
rejection of all 39 B2 receipt mutants. The two compiled proof graphs
were identical. Separate negative checks rejected a planted fixture
through `FamilyLookups`, a repeated compiled module and an extra
`SemCorrupt` edge.

**B3 integration.** [Checkpoint 24](#downstream-receipt-interface)
extends the front build from `InstanceRustReaders` at `c98ada23a`
through `InstanceRustInventory`, emitting oleans for the readers and
every following proof module.
The four additional local modules are `InstanceRustInputs`,
`InstanceRustParts`, `InstanceRustProduction` and `InstanceRustInventory`.
This gives 58 shared and 20 local modules beyond the generic base,
before `RustSearchVerify`. The launcher's graph check must account
for the whole imported proof.
Keep the separate executable proposal, fresh quotation and byte
rechecks. No installed run or issuance is claimed here.

## Exact #581 fixture

The packet graph has entry `lost_update.spock`. The pinned #581 graph
has entry `specs/lost_update.spock` and a different root. The production
checker stores the path in a source unit. We check the latter graph
directly, without assuming path independence.

1. [Fixture staging](../../formal/experimental/f0029/rust_fixture.py)
   reuses the production checker derivation for both selectors.
   It specializes the graph and selector in private copies of
   `RustSearchFront` (the checker part through `Residual.accepts`),
   `InstanceRustInit` and `InstanceRustGraph`. Ten more modules are
   reused verbatim. The finite reader independently quotes the input.
   `sameInput` checks equality to `SourceSem.Fixtures.lostUpdate` and
   the exact selection. For each, `accepted r` proves checker success
   for either recording flag.
2. Applying `accepted false` discharges the remaining plain checker
   premise in #581's `one_proc_claim` and `two_procs_reported`.
   [One process](../../formal/experimental/f0029/RustSearchFixtureOne.lean)
   proves the finite claim and binding agreement.
   [Two processes](../../formal/experimental/f0029/RustSearchFixtureTwo.lean)
   proves the finite violation, agreement with the engine diagnosis,
   binding agreement and the mapping of physical slot zero to the
   written invariant occurrence. The trace and bindings are #581's
   fixture values. This test has no Rust packet or issuance authority.

Use `experimental-rust-search-fixture` with the same three arguments
as `experimental-rust-search-modules` and the shared checker dependencies
from `experimental-rust-search-checker`. The five fixture dependencies
are pinned to the same #581 revision as the generic consumer. The
packet proofs continue to import neither fixture nor test modules.

With the generic modules and shared parents cached, 33 sequential
guarded Lean invocations passed in 161.47 s total wall, 152.32 s CPU,
peak RSS 1,421,705,216 bytes. The five fixture modules took 8.84 s,
then the checker and endpoint took 77.75 s and 74.88 s respectively.
Of 80 axiom reports, three required no axioms and the rest used only
`propext`, `Classical.choice` and `Quot.sound` or a subset. This adds
two endpoint proofs and one entry-path control, with zero edits to
the checker proofs. As a separate negative check, compiling the
one-process endpoint against the two-process derivation failed at
the selector in the checker premise and in the axiom audit (1.24 s).
The timings exclude exploratory attempts and that negative check.

## Reproduction

Use the [F0029 recipes](../../formal/experimental/f0029/justfile)
sequentially under the lane guard. `experimental-rust-search-generic`
stages the 18 fixture-free scope and semantics modules from
[#581 at 410e3dfee](https://github.com/vrai-lang/vrai/blob/410e3dfee0046c8acf743ef3fde315e20a55596e/formal/experimental/semantics/SemCorrupt.lean).
It runs the source firewall on the core and on `SemVerdict`, `SemEngine`,
`SemDomain`, `SemOutcome` and `SemCorrupt`. The generic firewall rejected the previous API at
`3ca4e5b4a`, including both fixture imports. It accepts the split API.
It then checks the full consumer source closure and the planted import.

`experimental-rust-search-modules` takes the lane runner, shared
dependencies including `CertifiedRun.Driver`, `FiniteVerdict`,
`SurfaceQuote` and `Surface.Check.Model`, and a fresh output directory.
Rebuild shared parents from this revision, including `Cert.Spock`,
`Pipeline.WitnessCore` and the `CertifiedRun.Driver` dependency chain.
The recipe includes staging, rebuilding #581 and the consumer, and
checking the compiled import graph.
The repository must have the pinned Git object locally.

`experimental-rust-search-components` includes the module build and takes
a private B3 capture directory with `one_proc/rust-run.json` and
`two_procs/rust-run.json`. The [probes](../../formal/experimental/f0029/RustSearchProbes.lean)
expect a three-state closure and a five-state replay of
`State::no_lost_update` at occurrence and slot zero. Remove each cover
row with the count adjusted and skip each interior trace row, testing
individual checkers as well as the whole consumer. Mutate the origin,
declaration, occurrence, position, slot, mandatory checks and outcome.
Require agreement at the last row and check that the engine order
names slot zero and rejects slot one. Reject a step or predicate fault
substituted for the false invariant. Require the original B2 receipt
to pass with its actual binding, physical slot and source occurrence.
Require exactly 39 mutants and an empty `Corrupt.refusals` list. Any
survivor is reported by name. The component proofs and their kernel
controls run after those probes. The two original failure times above
come from running the former full targets individually.
`experimental-rust-search-front` takes the same four arguments and
extends the component gate with the two diagnostic prefix checks.
The `experimental-rust-search-plain` recipe adds the first plain call
for each model using the same arguments.
`experimental-rust-search-init` takes those four arguments and extends
the plain gate with recording and the crossed-input control. Include
`InstanceBodies`, `InstanceIntFields`, `FamilyTableControls` and
`FiniteFiles` in the shared dependencies, using the numeric family
revision `14b535981` pinned by `experimental-instance-numeric`.
The finite reader uses a private projection of the packet. The kernel
checks its quoted graph and selector against the original packet.
`experimental-rust-search-bodies` extends the initializer recipe with
the six checks per packet above. It takes the same four arguments.
Include `FamilyInvoke`, `FamilyQuant` and `InstanceArithmetic` from the
same numeric build in the shared directory.
`experimental-rust-search-checker` takes the same four arguments,
requires `FamilyLookups` from that build and extends the bodies recipe
through `readyForTranslation`. `experimental-rust-search-parts` takes
the same four arguments and extends the checker gate through `parts`
and both rejection controls. `experimental-rust-search-controls`
extends that gate through both full verification targets, the
[result and import audit](../../formal/experimental/f0029/RustSearchProofAudit.lean)
and the crossed-packet rejection. It takes the same four arguments
and needs the pinned numeric Git object for the source audit.
The lane ran staging and individual guarded commands directly.
The outer front, plain, init, bodies, checker, parts and updated
controls recipes were dry-run only.

Still required for issuance are duplicate and generated-offset
fixtures, installed B3 integration, a reviewed dependency and
endpoint audit, and the success-only reply bound to
the input bytes, nonce and model.
