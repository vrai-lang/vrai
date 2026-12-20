# F0029 keyed read-back preflight and receipt proposal

## CP1–4 result

The existing Rust collector, production checker, typed translation and F0020
validator represent both selections. **No general lowering work is needed for
this pair.** At CP4 neither packet could issue a receipt. The CP1–4 results
are executable observations. CP11–14 add the production checker proofs.

The [fixture](../../formal/experimental/semantics/fixtures/write_read.spock)
is byte-identical to `claude/effects-pilot` at `330c15b86`, SHA-256
`5eff86bdec57b9f83a933730fd50151bb5c07107e49695217487685c81644502`.
Both runs use the same file, including the unselected `Mem` implementation.
Each step appends the next integer at one of two keys, reads through the
returned handle and writes it back at that key. The user invariant compares
the observed and expected values. `Zero.last` always returns zero.

| Selection | Engine exit and retained evidence | Recorded binding | Written request span | Packet SHA-256 |
| --- | --- | --- | --- | --- |
| `tail` | 0, 13 distinct cover rows | `Log = Tail` | [2179,2195) | `a08694fe903d719bd8809a101ab2c4c4649e55d1bd0f9ed5e9e43d0fb6c63649` |
| `zero` | 12, two chronological states, final `got=0, want=1` | `Log = Zero` | [2347,2363) | `c27e3ed20e9f47f3760758da85e2c4a3dbfa0c9842e811361478f306e19f1174` |

The [custody test](../../spock/crates/spock/src/certified_strict/search/packet/tests.rs)
calls the production collector with the installed B3 child and exporter.
Each search runs once. It checks the parent's retained observation, staging
and revalidation, and saves the child streams and packet privately. The
[probe](../../formal/experimental/readback/Preflight.lean) imports the installed
modules and reads those two packets without running the issuer. Reproduce
with the `cp4` recipe in [the read-back justfile](../../formal/experimental/readback/justfile),
passing the absolute B3 installation directory from `94bcd76a5`, a new
absolute output directory and the directory containing both build guards.
The original checker manifest SHA-256 was
`03184ecc614607ce750a5dc5bae4c946160d1743d20083caf6c033fb923591e9`.
Fresh nonces change packet digests.

* Both packets passed `decode`, `Observed`, `checkModel false`, `Front.run`,
  `Tr.accept`, IR load and `Lowering.checkLowering`. Each translated model
  has `M.plain = true` and one predicate. `State::read_back` has declaration
  span [1821,1885), model entry 4, occurrence 0, physical slot 0, no
  generated range slot and explicit deadlock checking off. Initialization
  and type checks remain mandatory.
* `CertifiedRun.cover` passed on the 13 rows. `replayB` and
  `replayNamedInvC` passed on the two-state counterexample. Both refused
  slot 1. IR replay refused reversed states.
* Crossing the IR and translation in either direction failed F0020 on
  `next` alone. The two nominally different initial states become equal
  under `Lowering.bk`. Check identity before that projection.

## Why the current verifier stops

1. `prepare` first returns `scope admission` on both packets.
   `Scope.classifyInput` reports `declaration "Log"` at [266,385). The
   classifier also excludes the handler implementations and model type
   binding. A keyed extension must account for every declaration and
   occurrence on the original graph, including the written and resolved
   spans, engine-linked options, generated checks and deadlock policy.
2. `Frame.selectInput` fails at the type binding between the atom domain and
   `init` (`ModelInputs.parseInput`). `Machine.produce` returns none. The
   subsequent atom resolver also needs the interface, handler structs and
   implementations, selected specialization, keyed field shape, linear
   calls and destructuring. Preserve indices and spans in its typed evidence.
   Prove readiness and finite checking on the produced core.
3. The installed source semantics stops at `gap (frame "declaration")`.
   The old source row decoder rejects every row because map values are
   records. The plain production translation succeeds, but
   `Tr.carrierOf` reports `the field logs holds a handler per key`.
   [`disciplineOf`](../../formal/Pipeline/Pipeline/Surface/Tr/Fx.lean)
   skips that layout. Production acceptance alone cannot establish keyed
   handle discipline.
4. [`align`](../../formal/experimental/f0029/RustSearchLinks.lean) requires
   an empty effects table and excludes the model type binding. The recorded
   table contains one binding and the operations `new`, `append`, `last`.
   The installed proof plans cover Lost Update and fixed tcommit only.

## Proposed receipt boundary for #577

Keep [`Links.restrictions`](../../formal/experimental/f0029/RustSearchReceipt.lean#L35-L48)
literally, with its existing `Links`, `align`, `Established` and plain
`ReceiptFor` path. It proves both `a.recorded.effects.isEmpty = true` and
`a.translation.model.M.plain = true`. The second fact holds for these
keyed translations too. It does not imply the first.

Proposed statement shape, pending review, with `Run.verified` as the sole
issuance gate on the exact quoted packet and rendered result:

```lean
def Verified (p : Packet) (r : Result) : Prop :=
  match route p.graph p.id.model with
  | some .plain => Established p r
  | some (.keyed i h) => KeyedEstablished p i h r
  | none => False

theorem Run.verified : Verified capture.1 capture.2
```

Classify deterministically from the selected original graph and checked
binding. Prove disjointness, fail closed on missing, ambiguous or unsupported
bindings, and give no caller or failed proof a fallback selector. Require
the plain projection to recover the existing `Established` for each old
receipt. The keyed branch must prove the same shared premises and conclusions
on its packet, plus an independent check of all four facts below.

| Required fact | Evidence on this pair |
| --- | --- |
| Handler identity | Resolve the selected interface, implementation, operation declarations and IR calls. Both programs contain all handlers. Check the nominal record tag and field layout before erasure, including `Tail.last` (type 2) versus `Zero.writes` (type 3). |
| Instance placement | Prove which field owns instances, here `State.logs` at index 3 of state type 4. Check initialization, every row and each update. Other keys and ordinary fields must follow the source action. |
| Key correspondence | Relate both atom ordinals of `Node = {a,b}` to the source keys and map cells. Require complete, unique, correctly typed keys and preserve the selected key through both calls and the final update. |
| Operation discipline | Check fresh initialization, consuming the selected handle in `append`, passing its returned handle to `last`, destructuring its pair and reinstalling that returned handle exactly once. Reject aliasing, dropped handles and cross-key substitution. |

## CP5–10 admission and statement boundary for #577

The isolated [boundary](../../formal/experimental/readback/ReadBackBoundary.lean)
has two disjoint stages. Only the plain stage carries a result. The keyed
stage carries **admission only**. The proposed `Verified` above remains
future work. The installed dispatcher and `Run.verified` are unchanged.

* [Routing](../../formal/experimental/readback/ReadBackRoute.lean) uses the
  original single-file graph and selected model, before inspecting the
  answer. One effect, one type binding, one handler declaration and one
  implementing block are required for this fragment. Ambiguity refuses.
  `plain_iff`, `keyed_iff`, `no_retry` and `disjoint` preclude a fallback.
  The three prior captures select plain. On this route `preserve` recovers
  exactly `Established` and `plain_receipt` retains both conclusions of
  `Links.restrictions`, the original evidence and receipt. This tests
  selection on those packets without issuing them again.
* [Source admission](../../formal/experimental/readback/ReadBackSource.lean)
  consumes si05's checked frame, including linear use and placement, from
  the actual packet. The bounded shape is one atom domain and one keyed
  field among integer fields, with a single signed integer per handler.
  The [IR check](../../formal/experimental/readback/ReadBackIR.lean)
  follows the field's map type to the nominal definition. TyId 4 points to
  definition 2 for `tail` and 3 for `zero`. Both programs contain both
  definitions. It checks the invoked implementation actions, qualified
  names, arities, definition sites, key flow, handle chain, projections and
  unique write-back. It accepts the shape of this guarded write/read action
  with integer literals at initialization and ordinary updates from the
  written and read locals. CP11 also checks their scalar inputs. Workload
  guards and initializers may use ordinary integer fields and literals.
  The handler may use its payload and, when writing, its integer argument.
  Arithmetic has one binary level. The constructor needs a literal and the
  reader must return its receiver alongside its scalar answer. Evaluation,
  fault behaviour and full typing remain separate obligations.
* [Row admission](../../formal/experimental/readback/ReadBackRows.lean)
  checks both independent and IR initializations against the first row.
  The fragment requires a singleton start in position zero. Every supplied
  row must preserve the state and handler tags, signed bounds, column
  placement, and every atom key in declaration order. `Admission.aligned`
  relates the 13 cover rows or two chronological witness rows positionally
  to both projections. The kernel confirms that the tagged starts differ
  and their `Lowering.bk` images coincide.
* The kernel rejects an ambiguous binding, a dropped or misdirected source
  handle, swapped programs or definition names, redirected constructor
  calls, exchanged initial rows, a reversed trace, and malformed later cells
  (crossed, missing, repeated or foreign keys and wrong handler tags).
  Dropping the IR write-back and changing its key also fail. An extra copy
  of the handle into an ordinary column initially passed the IR check.
  The reader now checks every update destination and restricts ordinary
  values to the integer locals. Review found that an initializer could
  still put a handle in one of those locals. With four unique destinations,
  the CP10 dispatcher refused a direct escape but admitted a handle in the
  initializer (original or forged annotation), guard, read answer or write
  payload for each packet. CP11 refuses all twelve cases at dispatch.
  The control checks the destination list in addition to refusal.
* Both executable `Front.run` tables agree with the independent operation
  inventory. CP14 below proves both runs in the kernel.
  `Recorded.excludes_links` proves a matching nonempty production table
  excludes plain links. `Admission.transfer` consumes CL-531's
  `transfer_safe` for a cover, with the packet's actual loaded context and
  initial value. It still requires the Composed proof, initialization,
  closure, successor correspondence and diagnosis premises. It provides
  no negative inference. This milestone proves neither concrete verdict.

### Reproduction and trust

The [cp10 recipe](../../formal/experimental/readback/justfile) takes the
CP4 installation, the two retained capture directories' parent, the three
plain capture directories' parent, a new work directory and the guard
directory, all absolute. It verifies the original manifest and hashes, then
builds a private overlay from si05 `29c384707` (SemFrame, SemEval, SemSystem),
CL-531 `4908d68d4` (SemEffectTransfer), and the unchanged shared and plain
sources. Both research commits must be available locally. It rebuilds
the imported dependents, checks the generic environment before introducing
test packets, and audits 17 endpoints and 19 control declarations. The
input log records the SHA-256 of each staged source and packet. It uses the
existing B3 JSON decoder and quotation at elaboration time. The kernel
checks the quoted inputs. This procedure assumes retained input custody,
the pinned build and quotation, and does no new search or issuance.

The fresh local overlay passed all 25 sequential guarded Lean invocations.
Summed guard wall time was 30.90 s and the largest single-process peak was
1,330,298,880 bytes (1.24 GiB). These measurements exclude staging, process
launch overhead outside the guard and the original Rust searches. All 36
audit targets use at most propext, Classical.choice and Quot.sound.

## CP11–14 production checker agreement

The kernel checks both modes of `Surface.Check.checkModel` for the two
retained packets. [Agreement](../../formal/experimental/readback/ReadBackAgreement.lean)
stores the successful non-recording result, the successful recording
result and the corresponding `Recorded` witness. In particular,
`tailAgreement.recorded` and `zeroAgreement.recorded` supply both
`produced` and `exactTable` without assumptions. The recorded tables have
one binding each, respectively `Log = Tail` and `Log = Zero`, with exactly
`new`, `append`, `last` in that order. `excludeCrossedTables` rules out
exchanging them for **any** successful production front result on these
inputs. `neitherPlain` rules out existing plain links for either packet.
No receipt or behavioural verdict follows from checker acceptance.

### Evidence and cost

1. The overlay compares the single `writeRead` graph declaration and its
   quotation code at both CP10 research pins. It builds that declaration
   alone. [Identity](../../formal/experimental/readback/ReadBackIdentity.lean)
   checks the entire graph including source sites and unselected declarations,
   entry, selector, independent reader and load, binding, declaration name and
   nominal IR tag. The B3 decoder and both quotations retain their previous
   trust requirements. The Rust request inventory is a separate input.
2. [Production](../../formal/experimental/readback/ReadBackProduction.lean)
   proves a split of the production pass at declarations and recursion.
   The selector keeps the effect bindings. The same direct selection rule
   checks both packets. The [plan](../../formal/experimental/readback/ReadBackPlan.lean)
   quotes a compact proposed input and a proposed call graph. The proofs
   check equality with the resolved units, model and substitution, and the
   complete ordered reference map in **each** mode. The unchanged generic
   part of `RustSearchEdges` and `Family.Decl.mark` discharge recursion.
3. Two templates cover all four runs. They produce proof terms for the
   actual declarations, scheduled callable bodies, error handling, settings
   and pending-work drains using Lean's `cbv`. The full post-state remains
   available for translation. A single recorded proof exceeded the 64 MiB
   object guard during development. The split keeps both objects under
   that limit. Larger graphs may need a further split at callable boundaries.

Use `cp14` in the [read-back justfile](../../formal/experimental/readback/justfile)
with the same arguments as `cp10`. It includes the admission replay and
19 additional axiom audits. The cost below sums the sequential guard wall
times for elaboration, proof generation, kernel checking and object output.
Peak is the maximum individual process RSS. The four runs include their
declarations and sweep. The production total adds the shared modules and
audits. Staging, the original searches and the installed dependencies are
excluded.

| Guarded work | Modules | Wall seconds | Peak RSS bytes | Largest object bytes |
| --- | ---: | ---: | ---: | ---: |
| `tail` recording off | 2 | 14.10 | 1,606,991,872 | 37,749,048 |
| `tail` recording on | 2 | 29.33 | 1,959,444,480 | 63,525,072 |
| `zero` recording off | 2 | 16.38 | 1,632,174,080 | 37,756,024 |
| `zero` recording on | 2 | 30.51 | 1,969,684,480 | 63,532,048 |
| Production total | 16 | 100.40 | 1,969,684,480 | 63,532,048 |
| With the admission replay | 41 | 126.33 | 1,969,684,480 | 63,532,048 |

The fresh local overlay used the recipe's staged inputs and all 41
guarded invocations in order. The sandbox denied the nested recipe access
to the guard slot file before the first build, so each invocation ran
through the guard directly. The recipe's post-checks passed. All five
packet digests matched and all 55 audit targets used at most propext,
Classical.choice and Quot.sound. The 41 objects totalled 315,778,192 bytes.
These costs concern retained inputs only. The plain installed path is
unchanged and the keyed route has no issuer.

The model-specific checker inputs are the pinned graph, packet names,
selectors, expected handler identities and tags, and the operation
expectations in the tests. Moving from `tail` to `zero` required a second
plan and instantiation, with zero additional body or operation proof rules.
This is evidence for these inputs only. There is no general completeness
claim for effects.

## CP15–17 production translation and F0020

The [shared template](../../formal/experimental/readback/ReadBackTranslate.lean.in)
applies `Tr.trFull` to the complete recorded state. The one field quoted
for compact evaluation, the operation table, is checked by equality of the
whole state. Both `Tr.accept` equations include the production discipline
premise on the erased entry. That check skips this keyed layout. The
independent source checks and IR provenance checks stay mandatory.

The executable proposes a model. The kernel proves exact equality of
**the entire model** to the result of the accepted translation, then
[checks F0020](../../formal/experimental/readback/ReadBackLowering.lean)
on the IR loaded from the same packet. The comparison needed two
kernel-proved alias normalizations, at init and next. Rewriting those
subterms preserves all alternatives in `checkLowering`. The resulting
`Translated.fromIR` includes typing and the conditional transfer
`IRSafe a.ir → SafeC m`. No IR safety premise is asserted.

Both crossed translations fail. All six individual operation edits
(replace the scalar result of each selected constructor, write or read
by 7) still load and fail the comparison. The constructor changes the
initial state. Both other edits per program pass admission, isolating
the additional guarantee of F0020. These controls concern the selected
operations. They make no claim about a change to unused code.

The [cp17 recipe](../../formal/experimental/readback/justfile) extends
`cp14` with six modules and 17 audit targets. Those modules passed locally
against the retained CP14 overlay, with identical staged sources and all
five packet digests checked. Sequential guarded wall time was 52.38 s,
including 22.29 s for Tail and 22.21 s for Zero. Peak process RSS was
1,473,036,288 bytes. The largest new object was 32,289,744 bytes. No
checker object was enlarged. The second handler added no proof rules or
body partitions. Each instantiation checks its own state, translation,
discipline, candidate, normalization and lowering equations.

## CP18–20 keyed evidence and original inventory

The unchanged `Frame.selectInput` and `Machine.produce` returned none on
both original inputs. The [keyed producer](../../formal/experimental/readback/ReadBackEvidence.lean)
takes the original graph and selector. It reads the selected handler,
checks a [source specialization](../../formal/experimental/readback/ReadBackProjection.lean)
and passes an integer payload table to the existing F0029 producer.
It requires a literal constructor, one guarded write and read at a single
atom key, a scalar result and the same returned handle. It keeps the
lookup even for a write that ignores the previous payload. The read
destructuring becomes two bindings. Both bodies come from the selected
implementation. The producer has no Rust program or answer argument.

`Keyed.Evidence` retains the original selection, exact projected graph,
typed derivation and `Finite.ready`. The kernel checks equality with the
layout in the independent admission. On both packets the projected
initial state matches the first captured row and the next row is a
fault-free successor. The crossed first edges fail with matching initial
states. This tests the projection on **one edge**. Full behavioral
correspondence and either verdict remain open.

### What the original graph supplies

* The [catalog](../../formal/experimental/readback/ReadBackCatalog.lean)
  checks the atom and four struct declarations, field names and types,
  the three operation signatures against every implementation (including
  unused `Mem`), all 12 actions and the function in order. It checks
  parameter types, arities, local names, local sites including synthetic
  step results, and the predicate result type. IR actions have no separate
  return-type field. Source conformance and production checking establish
  those signatures. This inventory does not prove the semantics of unused
  implementation bodies.
* The installed decoder retains callable sites. A research-only
  [quotation](../../formal/experimental/readback/ReadBackSites.lean)
  reads the extra model, type, field and local sites from the same parse.
  The kernel checks equality of its paired packet to the packet used for
  checking and lowering. JSON decoding and faithful quotation remain
  input assumptions. Interface declarations and model bindings retain
  their spans through full source-graph identity.
* Both [inventory proofs](../../formal/experimental/readback/ReadBackPublish.lean.in)
  use the production state, translated model, resolved init and next,
  `CertifiedRun.claims`, `generated` and the existing `alignOne`. They
  require the recorded effect table, exact predicates and no extra
  obligations. The independent frame and the original `Scope.inventory`
  agree on the occurrence, deadlock policy and slots. The projection
  removes the binding at entry 1. Reading the projected entry number
  would shift the request by one.

| Model | Written expression and resolved path | IR declaration | Original entry | Position, occurrence, physical slot |
| --- | --- | --- | --- | --- |
| `tail` | [2179,2195) | `State::read_back` [1821,1885) | 4 | 0, 0, 0 |
| `zero` | [2347,2363) | `State::read_back` [1821,1885) | 4 | 0, 0, 0 |

The path and expression spans happen to coincide here. The proof checks
each separately. This route requires exactly one written request and
proves absence of a generated prefix. Both engine-linked inventories
read a false slot 0 as that original occurrence. Probing the pinned
`Scope.admitted` still returned none for each input. Agreement on the
inventory alone cannot supply `Scope.Bound`.

### Discrimination and guarded cost

The [controls](../../formal/experimental/readback/ReadBackInventoryControls.lean)
start with passing comparisons. They change the request name, file,
position, occurrence or declaration site, the original entry, expression
or path endpoint, slot kind or claim slot. Each edit fails alignment.
The catalog rejects an omitted interface, selected, unused or IR operation
and shifted callable, model, type, field and local sites. Switching just
the binding still produces typed evidence for the other handler. The old
binding, retained field type, nominal identity and dispatch checks reject
that pairing. No refusal establishes a violation.

The [cp20 recipe](../../formal/experimental/readback/justfile) adds ten
modules and 22 audits to `cp17` (57 modules and 94 audits in a full run).
The ten guarded builds passed locally against the earlier overlay, with
42.28 s total wall time, 1,661,730,816 bytes peak process RSS and a
4,814,488-byte largest new object. An earlier combined proof hit the
16 GiB guard. Separate named proofs for resolution, publication and
alignment in one shared template took 14.90 s and 14.83 s for the two
instantiations. Zero required no new handler proof rules. The recorded
checker objects and the 64 MiB limit are unchanged. The new audit found
only standard axioms. These measurements exclude installation and search.

## CP21–23, keyed scope and transition correspondence

**Reassessment.** The two captured packets need no new classifier framework,
change to the observation types or additional handler-specific proof rules.
The producer still specializes a literal constructor, a single integer
payload per key, and a guarded write followed by a read and replacement at
the same key. It does not support selecting the sequence-backed handler.
These are packet theorems. Issuance remains disabled.

### Original binding and projected request

The unchanged CP20 classifier refused both original inputs. It rejects the
effect declaration and the model type binding even when the inventory is
right. CP23 applied a patch to a hash-checked copy of
[ScopeClassify](../../formal/experimental/scope/ScopeClassify.lean) in a
separate build. Its new
[syntax checks](../../formal/experimental/scope/ScopeKeyed.lean) inspect
the selected model, declaration order, interface, handler layouts,
signatures and additional body forms. A binding outside that shape or
outside engine-linked mode fails. The ordinary catalog still visits the
implementation bodies and checks cuts. The recipe rebuilds the unchanged
coverage, binding and receipt definitions and their consumers. The installed
classifier still refuses these inputs.

[BoundProjection](../../formal/experimental/readback/ReadBackBound.lean)
requires `Scope.Bound` on the **original** graph and invocation, with the
binding used by the inventory. It proves uniqueness and rules out a source
refusal. Classifying the projection with the same options is a separate
comparison, never evidence that Rust ran it. Restoring the removed entry 1
shifts the projected invariant from entry 3 to 4 and the explicit deadlock
setting from 4 to 5. The equality covers the entire binding. Predicate slot
0 still reads occurrence 0 of `State::read_back` with the original written
span for that selection. Swapping the bindings, duplicating a binding,
dropping an operation, selecting `Mem`, changing mode or exhausting the
syntax depth all fail their checks. The three retained plain invocations
still classify. This does not reissue their receipts.

### What the kernel compared

[Anchored](../../formal/experimental/readback/ReadBackPaths.lean) ties
the checked views to the independently quoted graph, the selected packet,
admission, typed production of the projection, both production checker
modes, translation, F0020 lowering and inventory. Nominal identity and
operation discipline remain independent premises. At initialization and
each supplied row, [the comparison](../../formal/experimental/readback/ReadBackObserve.lean)
uses the original independent semantics, the F0029 projected source and
its core, the production candidate and the evaluator of the executed IR.
It compares ordered candidates before deduplication, tagged row images,
constraint decisions, fault status, the single predicate result and both
source diagnosis orders. An IR error or failed mapping cannot pass as an
empty list. A successful collection inverts to exactly the ordered list
of successful outer yields. All observed candidate lists are duplicate-free.
Switching just the production candidate passes initialization and fails
the first step. Reversing the first pair of yields preserves membership
and fails the ordered comparison.

* **Tail.** [Complete](../../formal/experimental/readback/ReadBackReach.lean)
  checks both projections of each zip, every successor and an earlier
  parent for every row after initialization. Every supplied row is
  reachable in all five presentations. Conversely every reachable state
  in each presentation has a matching row. The 13 distinct rows comprise
  seven with two ordered successors each and six with none, giving 14
  transitions. Deadlock checking is off. Every predicate holds.
* **Zero.** The retained answer names `State::read_back`. Its second
  chronological row is the first raw yield from the start in all five
  presentations. The predicate holds initially and fails at the second
  row. The two source diagnoses agree on false slot 0. `zeroTrace` uses
  the final-state-first order of `IsTrace`. Checking both outgoing lists
  (two yields each) is Lean evaluation, including at the failing row.
  The packet does not attest that Rust expanded that row. This witness
  has no closure requirement.

### Fault ordering for lit-research

Both selections use non-tail binds. `init` binds `new`, and `write_read`
binds `append` then `last`. The IR shape check requires a single yield
expression in each of those callees. The key choice is outside the calls.
Each successful outer run here is fault-free. The packet contains state
rows, without a callback log. No theorem here equates the engine's general
per-yield continuation order with the IR evaluator's collection of the
callee before continuing.

`orderLoss` exhibits the distinction. Move a fault from after a yield to
before it. `SourceSem.Run.join` retains the same candidate and fault bit.
IR `collect` returns the error in both orders and loses the prefix.
`firstOk` returns true in the first order and the error in the second.
Separately, source diagnosis prioritizes step faults while engine diagnosis
examines physical predicate slots first. Neither issue can be resolved in
general by matching final state sets. These proofs check the successful
ordered runs and both diagnoses on the actual evidence only.

### Guarded replay

OPS-26 passed CP20 at `1bf0dd08b` with 57 modules, 94 standard-only audits
and a 1.83 GiB peak. The local CP23 build from retained packets checked
67 modules and 136 standard-only audits. The successful guarded processes
totalled 299.90 s wall time, including 30.25 s for the ten additional
modules. Peak process RSS was 2,076,999,680 bytes (1.93 GiB). The largest
object remained 63,532,048 bytes under the 64 MiB limit. These sums exclude
load waits, installation, capture and development attempts. There was no
new Rust search. Clean host replay and independent review of this increment
are separate gates.

## CP24–26, two packet verdicts with issuance disabled

CP23 passed independent review at `0363e2e20`. The host replay is tracked
as OPS-32. The following theorems concern the retained inputs in the table
above. They add no result constructor to the keyed branch of `Boundary`.

### Tail safety by two routes

* [Checked closure](../../formal/experimental/readback/ReadBackClosure.lean)
  proves that the 13 raw rows cover every reachable IR state. F0020
  transfers IR safety to the production translation. The projected core
  checks a lookup tree whose contents are a permutation of exactly the
  mapped rows. The independent source checker consumes the keyed images
  in capture order. `byClosure` derives the finite source claim using
  the original checker acceptance and scope.
* [Substitution](../../formal/experimental/readback/ReadBackTransfer.lean)
  reaches that same source claim without using closure of the 13 rows.
  The [reference proof](../../formal/experimental/readback/ReadBackReference.lean)
  establishes read-back over arbitrary list histories by induction on
  reachable states. CL-531's `tail_sim` relates the integer instance to
  the last list element, defaulting to zero. `Prog.hsim_keyed` lifts that
  simulation to both keys. `EModel.obs_subst_safety` transfers the reference
  invariant to every behavior of the Tail workload. `tail_source_safe`
  uses `EffectTransfer.transfer_safe` to obtain the independent source
  result. `bySubstitution` transports it by equality of the original graph
  and selection and supplies the same scope and checker premises.
* `tailSafety` binds the claims to the same packet, nominal handler
  `Tail` (type 2), production tables and complete transition comparison.
  `matched` additionally checks every retained source image against the
  CL-531 codec and the ordered Composed results at that world. The general
  transfer requires inclusion of source steps. Exact ordered equality
  here concerns these captured worlds only.

**Handwritten scope.** The producer still requires a literal constructor,
one integer payload per key, and the guarded write, read and replacement
shape from CP23. The two-key workload, handlers, simulation, codec and
finite domain come from CL-531. The domain ranges over round, got and
both payloads from 0 through 3, with want equal to round. Its 256 worlds
include violations. Closure and source correspondence are checked on all
256, without another reachability search. This experiment adds a
workload-specific reference invariant proof, the packet comparison and
the selection transport. It adds no new domain, encoder or per-handler
lowering rule. A new workload still needs its reference property and
justified transfer premises.

The CP26 recipe at `8f3e595fe` used the CP23
isolated classifier and admission sources at `29c384707`. It checks the
quoted graph and transfer module against CL-531 at `1cf3f9ca1`, including
byte equality of the transfer module at `4908d68d4`. It extracts pinned
definitions and proofs without importing fixture exploration. The
[partition](../../formal/experimental/readback/ReadBackSubstitute.lean.in) of
`tailCorresponds_true` proves the original conjunction in four equal
pieces. This changed the substitution module from 21.46 s and 5.77 GiB
to 31.40 s and 2.29 GiB on the same inputs.

### Zero by direct replay

[zeroViolation](../../formal/experimental/readback/ReadBackReplay.lean)
uses the retained initial state and the first yield, with `got = 0` and
`want = 1` in the final row. Both the IR path and independent source replay
consume chronological rows. The production and projected core witnesses
share the once-reversed mapped trace. The declaration [1821,1885) and
written occurrence [2347,2363) identify `State::read_back`, request 0,
physical slot 0 on the original zero binding. The named production failure,
projected verdict and `checkReported` establish the violation directly.
The independent source and engine diagnoses agree on `predicateFalse 0`.
This proof imports no substitution module. Failure of a simulation supplies
no violation. The fault-order limits in CP23 remain.

### Controls and cost

The [controls](../../formal/experimental/readback/ReadBackRefusals.lean)
reject crossed bindings and destination keys. Substituting the Zero
operations while retaining the Tail codec changes the first outcomes.
Changing only the executed last operation preserves admission, starts
and all row pairs, yet changes the actual successors for both packets.
The old cover fails closure and the old trace fails replay. Dropping a
successor separately fails IR, projected and independent source closure.
Reversing or truncating the trace fails replay. Wrong slots, occurrence,
predicate name, predicate fault, step fault and deadlock are refused.

Each retained packet has **one** request. At the shared `alignOne`
boundary a two-occurrence control repeats the resolved predicate with
distinct request ordinals, positions and slots. Both positions pass in
order and both fail after reversing only the request list. This tests
ordering at alignment, without claiming a two-request keyed capture.

The eight new guarded modules took 57.07 s in total, including 4.94 s
for replay and 10.11 s for the controls. Across the incremental CP23–26
builds, the successful processes checked 75 modules and 172 standard-only
axiom reports in 356.97 s. Peak RSS was 2,458,927,104 bytes (2.29 GiB).
The largest object remained 63,532,048 bytes. These sums exclude earlier
attempts, load waits, capture and installation. Restaging reproduced the
75 sources and five packets. Clean host replay and independent review
of CP26 are separate gates.

## CP27, a checkout-only source snapshot

OPS-38 and OPS-39 passed at `0363e2e20` and `8f3e595fe` with the original
input pins. Both increments passed independent review. Locale collation had
reordered two IR module names in the first two host manifests. The replacement
scripts verified identical bytes for all 72 and 80 inputs, respectively.
Each replay now gets a new directory and bytewise manifest order.

The [snapshot](../../formal/experimental/readback/snapshot.py) resolves every
project import against this checkout. The [module manifest](../../formal/experimental/readback/snapshot.sha256)
pins the resulting Lean sources including template instantiations. Only the
five Rust inputs and stock compiler are external. The `stage` and `cp29`
recipes in the read-back justfile use no Git history, patched copies,
installed modules or alternate source directory.

* `ScopeClassify` and `ScopeKeyed` are the reviewed CP23 files. `SemFrame`,
  `SemEval` and `SemSystem` are the CP26 admission snapshot at `29c384707`.
  `SemEffectTransfer` is byte-identical at `4908d68d4` and `1cf3f9ca1`.
  The independent quoted input, keyed workload, simulation, partition
  and proof are now ordinary source files. `Composed.EffectKeyed` is
  imported under its original module name.
* Later admission work through `1c357e94c` is outside these reviewed
  bytes. In particular, this replay does not establish admission on
  arbitrary binder domains, arguments, shadowing or unselected handlers.
  Reconcile intervening changes with the admission owner before landing.
* `RustSearchTraversal` shares the acyclicity proof with the plain family
  without importing the edge proposal. The original checker source
  seal is updated for the classifier, semantics and this split. The
  installed binary and its plain issuance entry point remain untouched.

**Generalization obligations.** A new workload needs a justified reference
invariant over its own histories and a simulation for the selected handler.
The box, encoding and correspondence to source operations must be justified
for the new domain. Derive or check them against the same captured graph,
handler, keys, initialization, transitions and diagnoses. The handwritten
two-key proof supplies none of those facts for another workload.

The local cold build at `722741aaa` checked 352 modules and 172 axiom
inventories (170 standard-only, two axiom-free) in 655.64 s of summed
guarded wall time. Maximum per-process RSS was 2,458,386,432 bytes.
The largest object was 63,532,048 bytes (`ReadBackSweepZeroRecorded`).
A Git-free source export reproduced the staged manifest. A one-line
change to the exported `SemEval` caused staging to refuse it.

## CP28, proposed read-back receipt

The [receipt interface](../../formal/experimental/readback/ReadBackReceipt.lean)
takes one packet, optional declaration sites from that packet and a result.
`Verified.receipt` yields a receipt over the original graph, selection,
invocation and source rows. Its [production reading](../../formal/experimental/readback/ReadBackReading.lean)
uses the accepted frontend translation on the original input.

* Without sites the path requires an independent plain selection. On it,
  `verified_plain` is an equivalence with `Established`.
  `verified_restrictions` retains the empty recorded effects table and
  the prior `ReceiptFor`. Neither `Links.restrictions` nor the installed
  gate has changed.
* With sites, [Linked](../../formal/experimental/readback/ReadBackContract.lean)
  requires keyed admission, checked nominal identity before erasure, exact
  placement, key and operation checks, both checker modes, the recorded
  table, exact translation and F0020 lowering, produced evidence, original
  catalog and projection binding. An effectful checker table excludes plain
  links. The translated core's `Model.plain` concerns constraints, step
  properties and terminal settings only.
* Tail safety requires the checked cover, all reachable row and transition
  agreements, the projected and production results, and CL-531 transfer
  on this graph and handler. `KeyedReceipt.both` exposes the source check
  and the safety proof derived from substitution independently.
* Zero requires a named chronological two-state replay with first yield,
  a clean production trace, physical slot and occurrence agreement and
  the independent engine diagnosis. A failed simulation cannot supply it.
  The CP23 restriction on fault ordering still applies.

The standalone statement imports 278 project modules. The static check
rejects a planted edge to `ReadBackIndependent` through `ReadBackChecked`.
Lean also checks the [module list](../../formal/experimental/readback/receipt.modules)
against the loaded environment before any packet or negative control
is introduced. The 19 new axiom checks cover the shared endpoints.

## CP29, retained instantiations and #577 review intake

[ReadBackOutcomes](../../formal/experimental/readback/ReadBackOutcomes.lean)
proves the two instances without premises. Both use the decoded packet and
the extra sites from a single parse. Neither issues an installed claim.

| Packet | Exact proposed result | Additional check |
| --- | --- | --- |
| `tail` | `.closure 13` | Same handler and source under checked closure and CL-531 substitution |
| `zero` | `.invariant "State::read_back" 0 0 2` | Chronological replay, request 0, physical slot 0, two states |

The [controls](../../formal/experimental/readback/ReadBackOutcomeChecks.lean)
reject both swapped outcomes, an alternative receipt claiming slot 1 and
plain fallback for either keyed packet. On `one_proc`, `two_procs` and
`three_rms` the proposed statement reduces to the existing plain proof
obligation for every result. Fresh issuance of those receipts is a later
installed test. This run rechecks the CP26 corruptions, including
substituted handlers, crossed keys, changed transitions, missing rows,
request reordering and fabricated diagnoses. It never launches a search.

### Review handoff

The audit-only copy of [StatementAudit](../../formal/experimental/f0029/StatementAudit.lean)
is byte-identical to `816ce333aaa1cdb0216a75dbce94114b789cee10`.
[ReadBackStatementAudit](../../formal/experimental/readback/ReadBackStatementAudit.lean)
compares the two instances and ten shared endpoints to
[shared reference types](../../formal/experimental/readback/ReadBackReferences.lean)
and [packet references](../../formal/experimental/readback/ReadBackExpected.lean)
with `referenceOK`. It rejects a changed slot in the replay reference.
The read-back justfile's `cp29` recipe emits `keyed-inventory.tsv` for
[#577](https://github.com/vrai-lang/vrai/issues/577). The local inventory
had 12 statements, 46 hypotheses, 951 conditionals and 3,754 obligations.
No opaque or vacuous findings appeared. Local SHA-256 was
`eac6cf95a81286755754e49c577e3c9203a7ce1ccb26f89cd2d2d57ab055907c`.

The statement owner must review the definitions reached by these
statements, the findings, obligations and module policy, and later the
installed `Run.verified` endpoint and rendering. This intake supplies no
approved ledger or human sign-off. The dependent input checks are
specialized to the literal constructor and guarded keyed write/read shape.
The reference history invariant, simulation, finite box, encoding and
ordered source correspondence remain handwritten generalization work.

### Local verification

After the CP27 cold build, CP28 rechecked 32 new or affected modules.
CP29 added five. Each reused module had unchanged source and unchanged
transitive inputs, with the same five packet bytes. The final inventory
covers 365 modules, 204 axiom checks (202 standard-only and two axiom-free)
and 684.02 s summed over the individual guarded checks. The largest
per-process peak was 2,450,620,416 bytes. The largest object remained
63,532,048 bytes. These are incremental verification figures. A separate
cold replay from a detached checkout is the host gate.

OPS-46 reproduced the CP29 retained baseline at `d8424e0cd` from a
clean checkout, with 365 modules, 204 audits and 2.28 GiB peak RSS.

## CP30–32, isolated installation

Only the read-back justfile's `install32` profile stages the keyed
dispatcher. Ordinary B3 installation keeps its plain routes. Each installed
run starts with a fresh Rust search under the existing experimental flags.
There is one private packet, one selection and one claim writer. No kernel
process starts another search. The five old packets used by the research
suite are outside the installation.

* `ReadBackSelect` reads the original graph. A positive plain selection
  continues to the existing Lost Update or three-manager proof of
  `Established`, including `Links.restrictions`. Keyed inputs must pass
  the independent admission check. An ambiguous route, mismatched handler,
  unsupported shape or proof failure withholds the answer.
* For keyed inputs, `rustCapture%[keyedReadBack]` parses the same private
  packet via `decode`, preserving the extra declaration sites via
  `withSites`. As with the plain path, compiled JSON decoding, quotation
  and rendering are trusted, alongside Rust custody, the sealed build
  and the Lean kernel. The decoder now includes the model, type, field
  and local sites. The kernel rechecks equality of the quoted pair
  with the earlier proof input. The executable proposal supplies no
  proof of the result.
* The selected proof shares the declaration, body, translation, F0020
  and publication rules with the retained proofs. It instantiates the
  existing `Verified` statement using `some sites`. Tail supplies both a
  13-row closure and CL-531 substitution against the same graph and
  handler. Zero supplies a two-state chronological replay, with the
  reverse order used only by the core witness checker. The diagnosis
  is `State::read_back`, occurrence 0, physical slot 0. No failure of
  substitution can discharge that obligation.
* `ReadBackLiveAudit` imports the verification theorem. Dependencies
  go in that direction only. The audit checks the ten common reference
  types, `Run.verified` and the concrete result derived from it. A changed
  slot for zero or a changed count for tail must fail reference comparison.
  The parent checks the compiled import graphs and axiom inventory,
  rechecks the original bytes and compares the rendered proved result with
  the proposal before returning the same B3 claim schema.
* The builder pins the ordinary verifier inputs and then the complete
  isolated extension, including its route graph, proof plans and local
  sources. The CLI seal covers the installed bytes, including compiled
  objects. There are 374 shared modules. Each transaction checks its
  selector and compiles only the chosen packet modules, 14 for tail or
  13 for zero. Both exclude the independent input fixture, test proofs,
  other selection and corruption controls. Compiler and object limits
  are unchanged.

### CP32 local evidence and acceptance gate

The guarded Rust custody test `capture_read_back` collected two fresh
packets from the unchanged fixture. The local runs checked the isolated
profile's actual selector and proof sources with stock Lean. The table
sums the successful guarded compiler calls for the selector and chosen
packet modules. Peak RSS is the largest individual process. Shared builds,
Rust search, queueing and CLI overhead are excluded.

| Selection | Kernel result | Calls | Wall | Peak RSS | Largest object |
| --- | --- | ---: | ---: | ---: | ---: |
| `tail` | Closure of 13 states and handler substitution | 15 | 157.68 s | 2.75 GiB | 63,522,576 B |
| `zero` | `State::read_back`, occurrence 0, slot 0, two states | 14 | 131.67 s | 1.83 GiB | 63,529,552 B |

The packet digests were
`9eebfb10c6888f29d0537fe02d8ca41526544d175c2b9ee49992274a71b2ed57`
and `2e1e7398be904c1785327358f6f7c38532fed8cf0ce91b035b2029acf4fa542e`,
respectively. The second trace writes 1 at key `a`, reads 0 and expects 1.
Each audit checked 12 statements in 4,763 inventory rows. The compiled
import graphs matched the source plans, with 335 and 334 audited parents.
Both `Run.verified` proofs used only `propext`, `Classical.choice` and
`Quot.sound`.

All five retained inputs selected their intended routes. Thirteen distinct
corruptions failed at the selector, covering handler substitution, a
missing binding with no plain fallback, three altered sites, request
position and physical slot, the append body, a missing successor, reversed
trace, false diagnosis, duplicate row and invalid schema.

Plain readiness also reproduced the three-state closure proposal,
five-state named replay proposal and 34-state closure proposal. Each
loaded the expected 240 parents. The retained suite rechecked 49 modules
after extracting common rules, reusing only unchanged transitive inputs.
All 204 audits across the resulting 370 modules passed. The retained
statement inventory remained byte-identical to CP29. The build-free
`preflight32` recipe checked the import firewall, 133 existing refusal
controls and the isolated source pin
`23ac8124dffd20f9fd30ef437a40b4b414eb6a05357b00fd1bd489a59a9ca3d1`.

The separate cold CLI gate is `cp32` in the [read-back justfile](../../formal/experimental/readback/justfile).
It takes an independently pinned packet directory for controls, a new
absolute output path and the build guard directory. It requires five
fresh searches with distinct receipt digests, all thirteen checker
refusals and three pre-search failures on damaged installations. Those
remove and reseal the dispatcher, replace a verifier source or replace a
compiled parent. Only this gate exercises issued CLI receipts.

### Admission reconciliation, provisional comparison

The isolated CP32 profile at `d7835e706` still uses `29c384707`. This
comparison takes one revision of si05's `codex/effects-admission`,
`4ac3ef48e`, while corrections are pending. Only `SemFrame` changes in
the retained semantic imports. It gains `SemActionTypes`, which imports
only `Surface.Syntax`. The fields of `Frame` and the signatures of
`readFrame` and `load` are stable. The conditions for returning a frame
change. Neither `SemEval` nor `SemSystem` changed bytes.

The new reader checks declarations, concrete implementation lookup,
receiver and action signatures, fixed-width name precedence and storage.
It inventories bodies at their declaration sites before selecting a
handler. `actionIssue` runs `BodyChecks.effectIssue` on effect units and
then `BodyChecks.binderIssue` on both plain and effect units. A separate
stock-kernel check on the five retained packets established a successful
frame, no reported issue from either pass and nonempty initial states.
For each keyed selection it also checked that `Node` is finite with labels
`[a,b]` and that the concrete inventory covers all 13 bodies, three
each on `Mem`, `Tail` and `Zero` and four on `State`.

| Pending si05 correction | Dependency at `4ac3ef48e` | Exposure in the retained inputs |
| --- | --- | --- |
| Local annotation bounds | `BinderAdmission.block` visits initializer expressions and takes type facts from annotations. `accepts` applies its bounds walk to parameters and results. Require the same scrutiny for bounds inside local annotations. | The shared read-back graph has four unannotated lets. The other two graphs have no lets. |
| Finite `Result` domains | `Context.domain` requires a finite result from `Types.resolve`. That resolver has no `Result` case. Check the two payload domains and owner resolution in the admission suite. | No `Result` occurs in these graphs. The read-back choice and map bind over `Node`. |
| Map-key correspondence | `ActionTypes.mapKey` checks effect expressions. The shared `BinderAdmission.check` visits the key and value under the binders. Check key correspondence on plain graphs too, including ordering and shadowing. | Every map has one name used directly as key. Read-back uses `k`, Lost Update uses `p` twice and tcommit uses `rm`. None exercises a tuple or reordered key. |

These observations cannot settle the three disputes. In particular the
existing crossed-key control checks where a handle is put back. It
does not test arbitrary comprehension keys. Keep the independent
`startAction`, `worker` and `commit` checks and the IR key and nominal
tag checks even after the binder corrections.

### What must be checked again

**No read-back theorem needed editing.** Within the semantic imports,
only si05's `stored_interfaces_bound` proof unfolds the changed reader.
It now eliminates the additional storage and action failures. The
read-back proofs use the public successes of `readFrame` and `load`.

| Stable proof | Computation to repeat when admission changes |
| --- | --- |
| `source_checked`, `Identity.pinned`, `Admission.aligned` | Obtain the original frame, selected handler, operation discipline, typed table and exact initial row via `source` and `admit`. |
| `Evidence.complete`, `produced`, `restoreRequest` | Run `Keyed.produce` with that layout, then check the original graph's `Scope.Bound` and the projected request, including span, occurrence and physical slot. |
| `EffectTransfer.transfer_safe`, simulation and history invariant | Recompute `tailCorresponds_true` on the same graph and 256-world domain and separately establish closure and correspondence on every captured row. |
| `checkReported_sound`, `replay_violation` | Recheck zero's chronological rows, first yield, source failure, engine order and slot 0 against the selected original. A substitution failure supplies none of these facts. |

Two independent checks rejected the additional import before the scratch
comparison admitted exactly `SemActionTypes` in `receipt.modules` and
`ReadBackAudit.lean`. For integration, update the semantics firewall and
its invocation list, `rust-search.modules`, the source census in
`ci/experimental/f0029/gate.py`, and the B3 and keyed staging plans.
At this revision the generic closure gains one shared parent (240 to
241). The retained receipt environment grows from 278 to 279. Static
inspection of the keyed plans gives 255 selector parents and 336 and
335 audit parents for tail and zero. The packet module counts stay at
14 and 13. Recompute these counts from the accepted sources.

The scratch comparison ran the read-back justfile's `check` on the same
five retained packets. Of 371 modules, 286 reused byte-identical
objects with unchanged transitive sources. The other 85 took 334.91 s
of summed guarded compiler time, peaking at 2.34 GiB. The largest object
was 63,532,048 bytes. The unchanged proofs checked original binding and
projection, tail closure and substitution, and zero's direct named
replay. All 204 axiom audit lines matched CP32.

**The #577 review inventory changes.** The 4,763 endpoint, kind and
key triples matched in order. Each of the 12 endpoints reached 311
additional non-core constants. The 1,935 changed digests comprised 12
definition summaries, 12 statements, 46 hypotheses, 951 conditionals
and 914 other obligations. For those 914 only the dependency digest
changed. Printed details outside the definition summaries were identical.
Revisit the affected dependencies with the statement owner, including
the plain projections. Matching reference types do not carry approval
across reader changes.

### Before integration

Wait for review and host acceptance of the corrected reader. Reconcile
the following with the admission owner before landing.

1. Bring in `SemActionTypes` and the corresponding `SemFrame` together.
   Require the corrected declaration scopes and unique lookup, action
   signatures and receiver, owner and fixed-width result resolution,
   supported storage and handler selection. Check types, argument and
   result positions, fields and guard contexts of all concrete bodies,
   including Mem and the non-selected handler. Preserve exclusion of
   templates from concrete lookup.
2. Use the original declaration-site `bodyInventory` and `concreteBodies`
   coverage. Preserve the effect pass followed by the common binder
   pass in `actionIssue`. Recheck constants, finite domains, tuple
   dependencies and shadowing, choices and quantified positions under
   the declaring owner. Run the binder controls on plain models too.
   Keep the generated `SemAdmission` and fixture controls outside the
   issuer closure.
3. Recheck the selected source frame, original binding and load,
   projection agreement, substitution correspondence and reported
   replay against that reader. Keep the independent nominal and flow
   checks. Reconcile source and compiled import inventories, allowlists
   and both source pins. Repeat the admission differential, retained
   controls, all five fresh installed outcomes and statement and axiom
   checks before integration. Refusal by the new reader blocks that
   input until reconciled.
4. Route the installed statements, decoder and rendering to human
   review under [#577](https://github.com/vrai-lang/vrai/issues/577).
   Graduation remains separate. The literal constructor and guarded
   write/read producer are specialized. The history invariant, simulation,
   two-key encoding, box and correspondence still require handwritten
   arguments for a new workload. There is no general fault-ordering
   result for non-tail calls.
