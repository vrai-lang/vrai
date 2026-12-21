# F0029 private scalar replay, Block 11 CP2

This is an unsigned experiment for #602, based on 437e7ee06. Its intended
consumer is the engine-linked strict search verifier. The only proposed
B1 outcome here is a named invariant violation. No installation or
receipt writer uses these modules.

## What a successful check entails

* `B1V1Binding` defines `Bound` by projecting the complete layout from
  `V1.classify`. Only lexical resolution sees the schedule. The graph,
  invocation, declarations, model entries, policy and sites stay in
  original order. `Bound.unique` fixes every site as well as the binding.
  `Bound.identity` recovers the written policy and restored entries.
* `B1V1Admission.select` uses `classify_iff` and `Production.starts` to
  obtain the actual produced core, readiness, enabled policy, crossing
  and `Agreement` on that input. `Admission.unique` rules out another
  core. The old textual scope appears in the regression comparison only.
* `B1V1Named.required` keeps the independent #608 refusal, the fixed
  comparison with emitted-depth fuel and pointwise `ModelEquiv`, and
  `Named.four` on one chronological trace. Its translated arm checks
  final expansion explicitly. Each other arm checks its own result.
  The source row conversion remains `RustSearch.sourceRows`.
* `B1V1Statement.Certifies` (namespace `B1.V1.Scheduled`) is a private
  public-data statement. It requires ordinary acceptance of the same
  original graph, engine mode, the scalar binding, exact physical and
  written request identity, `Outcome.Agrees`, source evidence, replay,
  engine naming, violation and refutation of source safety. The slot is
  the generated prefix length (zero or one) plus the written ordinal.
  It never takes an IR or an output of the producer as a public premise.
* `B1V1Inventory` checks the model and its span, the record and typed
  fields, both actions and their indices, the entire function table
  (including unused methods), then the ordered request list and each
  target. Action and function spans come from the executed IR. Request
  position and occurrence are source list indices. The declaration span
  in the key and the expression and path spans in the layout are distinct.
  The first Die Hard probe failed an empty-constant-table check. Its
  lowered IR interns range endpoints 0, 5 and 3. The check now verifies
  both references on each range, literal values, names, integer types,
  empty locals and the distinct endpoint count. A changed endpoint fails.
* `B1V1Packet.components` computes the report from the last core state
  and checks the engine answer. `B1V1Answer.attach` preserves the exact
  IR rows, reversed core trace, chronological source projection and
  length. `validate` compares the entire proposed report and runs
  `Surface.Check.checkModel` on the original input. `Checked.source`
  projects the source statement for the same answer. The module fixes
  `vrai.b1-source/1`. There is no profile argument or retry.

## Observations and limits

Ordinary one-worker VM captures with the OPS-96 tools produced the
following results. `observations.py` checks the executed IR, engine and
public outcome variants, names, rows, settings, model and files. The
inventory export reproduces the ordinary graph after removing its
inventory. All five IR, row and settings files matched across two runs.

| Input | Engine exit | Rows | Distinct | Typed component |
|---|---:|---:|---:|---|
| Unchanged Die Hard | 12 | 7 | 14 | State::not_solved, occurrence 0, slot 1 |
| Original impl-first Meter | 12 | 3 | 3 | Meter::limit, occurrence 1, slot 1 |
| False and stuck | 12 | 2 | 2 | S::inv, occurrence 0, slot 0 |
| Named accusation with expansion fault | 12 | 1 | 1 | No final invariant diagnosis |
| Deadlock alone | 11 | 2 | 2 | No named result, relabelled trace also refused |

Meter has requests stable, limit, stable, an unused method, and a free
helper declared after the impl. The old scope rejects it. The new path
accepts its actual failing occurrence and rejects the first occurrence.
The two stuck cases have zero successors. The conflict case has a
successor error. The original translated replay by itself passes that
conflict in the retained controls.

`seven`, `three`, `falseAndStuck`, `finalStates` and `refused` reduce in
the kernel. `project` gives the conditional source statement.
All three positive full validators passed at runtime. Direct kernel
reduction of full validation stopped at the ordinary checker. A separate
reduction of that checker alone also got stuck. The worklist proof of
ordinary acceptance remains open here. No execution supplies that proof.

`B1V1Controls` rejects the wrong ordinal and physical slot, swaps of
repeated uses (including a copied-span graph mutation), both directions
of absent versus explicit true, and a substituted bind via #608 in the
kernel. Runtime controls exercise 29 observation, site, inventory, row
and name mutations plus two crossed reports. The copied graph is used
only to test binding.

## Shared boundary handoff

The interface target is the single `vrai.rust-search/3` and
`vrai.rust-search-claim/3` reservation on `codex/p1-combined`
(`Boundary.lean` at b36733e5b). This directory has no wire decoder,
serializer or alternative version. `Retained` is an in-memory projection
of existing data erased by the older typed packet. The common reader
would need to preserve the model span, files, inventory, settings,
capture digest, schema and issuer alongside `RustSearch.Packet`.
The parent must fix the expected identity and issuer independently.
The current combined probe has no B1 issuer. Its enabled named outcome
is unavailable even with the expected mandatory checks. Keep that route
closed pending joint review of the enabled named arm. Deadlock-only
remains a different outcome.

The VM supplied the actual program, sites, files, original graph,
inventory, rows, result and settings. There was no sealed strict packet.
`B1V1Fixtures` supplies test strict options, envelope, digest markers,
nonce, identity copies, origin and mandatory list, and builds typed
request keys from observed declaration locations. These fixtures prove
no custody. Exact JSON shape, lossless decoding, byte identity, digest
recomputation, executed-program binding and the second read still belong
to the shared boundary and parent. There is no claim of closure, combined
deployment, issuance, signature or independent review here.

## Reproduction

Use the Block 10 production and start libraries (including its pinned
start overlay), a separate merged base library and a fresh output copy.
The local justfile's `captures` takes the accepted tool directory and a
fresh captures directory under that output. `replay-base`, `scheduled`
and `packet` take the lane guard, Lean executable, base and output, in
order. `freeze` takes the OPS-96 output root and this output. Block 10's
`retained` uses a separate copy of the Block 1 replay library.

The author ran captures and freeze via just and the individual guarded
Lean commands of the probe recipe with warnings as errors. The OPS-96
manifest matched byte for byte. No changes outside Block 11. Selected
axiom checks reported only propext, Classical.choice and Quot.sound.
Full dependency and installed evidence audits remain separate.

| Final incremental checks | Modules | Wall seconds | Largest process MiB |
|---|---:|---:|---:|
| Generic proof and validation | 7 | 3.08 | 976 |
| Applications and controls | 5 | 9.78 | 1552 |
| Earlier replay and audit rerun | 3 | 7.42 | 1451 |
