# B1/B2 consumption of a Rust search

Experimental consumer for [#585](https://github.com/vrai-lang/vrai/issues/585).
The generic modules and corruption probes build at `1f7804940`.
The two concrete kernel checks and execution of the probes await private
B3 captures. No command here writes `claim.json` or changes strict reporting.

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
| B2 | [Direct IR replay](../../formal/experimental/f0029/RustSearchIR.lean) checks initialization, each actual constrained edge, clean prefix expansions and the first false invariant with defined step and predicates. F0020 safety transfer cannot identify a trace. Reverse the core rows once for both production named replay and F0029 replay. Derive the occurrence and physical slot from checked evaluation, require `Binding.reads` and the reported name, then check the chronological source trace with `checkReplay` and `source_replay`. Other requests remain open. |

**Failure priority.** Rust can report a false invariant before expanding
the last state. Source replay prioritizes a step fault and then a
predicate fault over a false predicate. B2 checks that the final IR
expansion and every invariant evaluation are defined. It retains the
actual source row conversion and the successful source replay check for
the same physical slot. `refuse_mismatch` proves that if source replay
rejects this diagnosis on those rows, the consumer cannot certify it.
CL-531 owns the general agreement theorem and its checked conditions.
Its integration remains open. No fallback may relabel a disagreement.

The [quotation](../../formal/experimental/f0029/RustSearchQuote.lean)
reads one packet and proposes a result by evaluation. The
[concrete target](../../formal/experimental/f0029/RustSearchVerify.lean)
asks the stock kernel to establish that result on the quoted packet.
An executable success or a generic theorem with an unproved premise
cannot close this gate. Kernel reduction of the whole production pass
and its cost are open questions. An opaque operation or exhausted
budget leaves the input uncertified.

## Guarded build

The requested build of `43994f8e6` with the split source API failed
in IR membership, the contradiction proof and dependent matches.
Packet and row modules compiled. The follow-up uses `SpockCert.memB`
and its membership theorem for structural equality of IR values,
qualifies the source agreement predicate and fixes the probe syntax.

At `1f7804940` a clean output directory and archived sources passed
23 sequential invocations of `lane_lean.py` with one worker, a 16 GiB
limit and warnings as errors. The 16 pinned modules took 11.74 summed
wall seconds. The six consumer modules and probe definitions took
4.30 seconds. Peak RSS across both groups was 1,039,400,960 bytes.
These times exclude preparing shared imports. All 13 printed axiom
reports listed only `propext`, `Classical.choice` and `Quot.sound`.
The gate checks this allowlist on seven bridge declarations including
`verify_sound`, `refuse_mismatch` and `matchesResult_sound`.

## Reproduction

Use the [F0029 recipes](../../formal/experimental/f0029/justfile)
sequentially under the lane guard. `experimental-rust-search-generic`
stages the 16 generic scope and semantics modules from
[#581 at 35d4f982c](https://github.com/vrai-lang/vrai/blob/35d4f982ce8fde852b3dfe9e1c98128a0f38c226/formal/experimental/semantics/SemOutcome.lean).
It runs the source firewall on the core and on `SemVerdict`, `SemDomain`
and `SemOutcome`. The generic firewall rejected the previous API at
`3ca4e5b4a`, including both fixture imports. It accepts the split API.
No Lost Update proof module enters the staged sources.

`experimental-rust-search-modules` takes the lane runner, shared
dependencies including `CertifiedRun.Driver`, `FiniteVerdict`,
`SurfaceQuote` and `Surface.Check.Model`, and a fresh output directory.
It includes the staging step and rebuilds #581 before the consumer.
The repository must have the pinned Git object locally.

`experimental-rust-search-controls` includes the module build and takes
a private B3 capture directory with `one_proc/rust-run.json` and
`two_procs/rust-run.json`. The [probes](../../formal/experimental/f0029/RustSearchProbes.lean)
expect a three-state closure and a five-state replay of
`State::no_lost_update` at occurrence and slot zero. Remove each cover
row with the count adjusted and skip each interior trace row, testing
individual checkers as well as the whole consumer. Mutate the origin,
declaration, occurrence, position, slot, mandatory checks and outcome.
Reject a step or predicate fault substituted for the false invariant.
Run both concrete kernel checks and audit the axioms independently of
these executable controls.

Still required for issuance are the duplicate and generated-offset
fixtures, B3 custody and substitution tests, a reviewed dependency and
endpoint audit, and the success-only reply bound to the input bytes,
nonce and model. No claims about either search or production equivalence
follow from this draft.
