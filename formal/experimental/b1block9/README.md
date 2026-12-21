# F0029 scalar actions, Block 9 CP4

The intended consumer is the B1 action reader in the experimental
certification driver. The generic proof at 0d79ff57d predates the
Reservoir export. Both exports now reach `Machine.runBlock` for
both actions. No driver behavior changes.

## CP3 result

`Actions.roots` in `ActionPair.lean` starts from formation, independent
bounds, ready source load, state equality and `SetupProof.Aligned`.
It derives the selected original declarations and `BuiltPair`. For
any common method and helper tables, the two reads return helpers
with the original keys and empty parameters. Each step has
`Machine.Body` evidence. The same step agrees with the source at
every machine depth, for every matching pre-state for next. The
observation preserves candidate order, duplicates and the fault bit.
It cannot recover a first fault's position.

* `ActionAssembly.lean` consumes the nine generic record modules
  through `B1RecordRun` at 6917014ae1b8e5874e9e923e634257dbef937ac4.
  This commit and the setup pin have the same setup tree.
  Formation supplies field spelling through `Assembly.legal`.
  `Assembly.shape` recovers the literal. The world and runtime give
  `Input` and `Visible` in the two modes. The current method-mode
  `Receiver.compile` provides scalar children, and the receiver-free
  initializer has only literal fields. The adapter projects
  `Plan.read`, `Plan.check` and both cases of `Outcome` from
  `Assembly.agreement`. It discharges the whole `Records` interface.
* `ActionMethods.lean` inverts the scheduled lexical traversal.
  The impl sees the complete reverse signature table from free
  declarations in relative order. All original methods are read,
  including unused Boolean methods.
* `ActionSelect.lean` derives each lookup, declaration guards, lexical
  body reading and cost membership. The charge comes from the method
  list in the original bounded total. There are no extra site roots.
  Every other method is a parameterless Boolean function with a
  receiver. Request occurrences stay separate from declarations.
* `ActionRunBlock.lean` connects the body proof to the actual producer,
  passing the unscoped layout. Empty parameters yield empty arguments,
  so the producer applies `scope [] []` exactly once.

## Remaining interfaces

| Interface | Evidence and boundary |
|---|---|
| Load | `SourceSem.load = .ready` remains a hypothesis. Both examples compute it on the unchanged graph. A pre-load proof needs independent literal-init success from the raw frame and scalar fields. Using this action theorem to prove load would be circular. The separate `readFrame` scan checks `recordGap state 256` across all impl bodies, free functions and bindings, even when unused. |
| Frame and input | `roots` takes state equality and aligned names, domains and given values. `Aligned` has no input selection witness. `fromFrame` additionally takes `Crossed`, which records the actual `Frame.selectInput` result, method list equality and both header lookups equaling the loaded actions. The examples check these facts and the original request, physical slot and written policy crossing. |
| Selectors and costs | No extra lexical selection or charge premise. The loaded-frame identities above remain separate from finding declarations in the header. |
| Methods | `Pass.Finished` covers free helpers. The unscoped layout allows any method table and any action helpers. Direct execution instantiates both with empty lists. Neither successful construction of the method table nor its agreement with request selection follows. |
| Driver | `resolveInline = Pass.remaining` is still an equation to a computation that may fail. No `Machine.produce`, `Finite.ready`, safety, violation, or issuance theorem. The order-sensitive `Named.check` integration gap remains. |

## CP4 evidence

`ActionExports.lean` applies one theorem indexed by the export.
`Exports.emitted` identifies both steps using the actual first pass
and `runBlock`, without any arm-specific translation witness. The
Die Hard graph reproduced byte for byte. `reservoir.spock` puts the
impl first, calls an earlier helper from a later helper, interleaves
a Boolean field between the two bounded fields and changes write order.
Its unused predicate has no occurrence. Its repeated predicate has two
distinct written paths and physical slots 1 and 2.

`ActionReplay.lean` checks literal starts and, separately, all 144
ordered positions for the 24 distinct Die Hard inputs using both
evaluators. This includes self-loops, both pours, shorthand and spreads.
The guarded Reservoir arm skips a live overflow when disabled. When
enabled it faults on a positive tank with three successful candidates
including duplicate self-loops. At zero the same addition reaches
the signed maximum and all four candidates survive.
`ActionReject.lean` checks wrong receiver, function kind, specification
flag and insufficient fuel. A gap cannot witness agreement.

`ActionPairAudit` inspects exported types and result definitions for
leaked record premises and checks the actual proof dependencies.
The recursive compiler still uses the generic base lemmas
`Derives.flat` and `Derives.project`. The old record adapter, manual
arithmetic trees and earlier site traversal are excluded.
`ActionExportAudit` requires the shared derivation and excludes the
finite replay from it. All eight new dependency walks were clean.
The emitted theorem reached 11,043 constants and 1,443 modules.
All sixteen new axiom reports contained only propext,
Classical.choice and Quot.sound.

## CP4 reproduction

Use the Block 8 base and CP2 setup, statements and walk recipes
described below. Follow with `records`, `pair`, `exports`, `examples`
and `frozen-pair` in this directory. `exports` takes the pinned
installation and output directory. `frozen-pair` takes the OPS-96
root and output directory. The author used the separate overlay and
export recipes and direct guarded compiler invocations as at CP2.
The retained seven-case named replay suite, kernel replay and Block 1
audit passed again. They keep the executed-IR continuation exclusion
and all four replay checks on the same rows.

| Increment beyond CP2 | Modules | Seconds | Peak MiB |
|---|---:|---:|---:|
| Record overlay | 9 | 3.88 | 386 |
| Reusable proofs | 5 | 1.82 | 364 |
| Generic proof audit | 1 | 3.51 | 700 |
| Shared export application | 1 | 2.96 | 723 |
| Replay and rejection controls | 2 | 11.34 | 1137 |
| Application audit | 1 | 1.85 | 704 |
| Retained replay and audit rerun | 3 | 8.88 | 1452 |

## CP1 and CP2 body lemmas at 14315ba24

* `Actions.production` in `ActionScope.lean` uses the reviewed
  setup tree at ddd98b99b0371a346d52057c674f6b764d724c34. It passes
  `Free.entries` for the same original source and base to
  `SetupProof.production`. Formation, independent bounds, a ready source
  load, frame state equality and aligned input yield `Prepared`, the
  original ordered entries, `Pass.Finished`, their semantic `Free.All`,
  and the equality to the remaining pass. Every action layout after
  parameterless scoping has the schema, lexical fields and owner,
  clean tables and semantic prefix. The remaining pass can still fail.
* `Actions.sequence` inverts the lexical loop and feeds one
  `statements` induction with an arbitrary tail. A scalar charge rules
  out the record branch of `actionValue` and `localRecord`. A lexical
  call resolves to a recorded declaration whose name cannot be
  `one_of`. The scalar compiler supplies code under the old environment.
  `Runtime.seed` supplies a typed environment for compiling the entire
  suffix, even if a guard blocks or an initializer faults. At execution,
  `Runtime.enter` binds the actual value. Both preserve the original
  receiver, local types, allowed missing hints and helper prefix.
* `Actions.walk` derives block, nonempty choice and record cases from
  lexical resolution and measurement. `Emits` fixes a single step with
  `Machine.Body` evidence for each valid context, then quantifies over
  **all** matching inputs, sufficient source fuel and machine depths.
  `Agrees` uses a single ordered list of related rows for both results.
  A singleton has no extra target node. A longer list concatenates
  candidates including duplicates and combines fault bits by disjunction.
  A fault permits successful siblings. There is no first-fault or
  fault-position claim, and a source gap has no witness.
* `Actions.nextBody` and `initBody` specialize to the real statement
  invocation and `SourceSem.runBody`. They take a clean world with
  empty locals and the appropriate receiver, original body shape,
  lexical reading (127), outer block measurement (241) and membership
  of that charge in a bounded total. Init has no statements and uses
  `Lex.writes` with no receiver. The method proof seeds compilation
  from schema inhabitation and exports one step for every related state.
  There is no input success, chosen step or individual arm premise.

`Room` separates the scalar reader bound of 256 from walker depth and
source evaluation. The root has at most 128 action levels and
`2 * expanded + 12 ≤ 512`. Each inner action block or choice consumes
one walker level. The outer block consumes none. Its source execution
still spends one tick, leaving 511. Child maxima pay for statements
and tail separately. A record reserves a tick for the call from
`run` to `eval`. Empty statements reduce at symbolic depth to avoid
normalizing the concrete 128 and 512 recursions during kernel checking.

## Record interface at CP2

`ActionRecord.lean` defines `Actions.Records` for fixed columns, source
context, prices and helper entries. For **every** consistent world,
mode and related input with a lexical write, action measurement and
height at most 256, it asks for a successful `Machine.record` read
of a give step, body evidence, and correspondence of the record
evaluation at every sufficient fuel and target depth. Init additionally
has empty locals and absent self. At CP2 this was a theorem parameter. The CP3 adapter now supplies it.

`fallback` proves that on the flat schema each such read yields the
same term via the actual `walk` fallback through `stateValue`.
Complete literals and receiver spreads both use the same assignments.
`literal` uses determinism of the reader to share the term across
all inputs. The interface imposes no obligation on assembly to
implement choices, statements, or this fallback.

## CP2 controls and verification

`ActionControls` uses synthetic action syntax on the exported Gauge
frame. Both direct evaluators and the actual step checker run without
the record premise. A local named amount shadows twice, loses its
addition hint and still reads the old field. Nested choice produces
7, 15, 7 in order. Masked overflow leaves the fault bit clear. A
reached guard or unused initializer fault sets it while a sibling
succeeds. Both readers reject empty choice and a missing name after
a false guard or a fault. Walker depth three fails where four works.
Low source fuel yields a gap. A full literal initializes without a
receiver and a self spread is refused there.

`Actions.Controls.composed` in `ActionExercise.lean` uses the same setup and walker proofs on
the mixed test expression in that frame, conditional on assembly.
It does not replace the exported method or claim a new source export.
`ActionAudit` checks six constant and import closures, requires
the production, scalar, statement, choice and fallback dependencies
where applicable, and excludes earlier site projections. All six
walks had zero forbidden dependencies. The twelve axiom reports
contain only propext, Classical.choice and Quot.sound.

For reproduction use a fresh external output directory. Follow
Block 8's input and base recipes, then build GaugeExport and
GaugeControls with the feasibility `probe` recipe or use Block 8's
`checks`. Use this directory's `setup`, `statements`, `walk` and
`checks` with the same absolute guard, Lean, library and output
arguments. The setup recipe extracts the pinned overlay outside the
checkout. Run `freeze` on the accepted OPS-96 output and build directory.
Block 1's `inventory`, `scope`, `replay` and `audit` use a separate
directory with their captured inputs.

The author check used the Block 8 compiled base, freshly re-exported
Gauge (byte-identical), the overlay recipe and the individual
`lane_lean.py` invocations from `probe`. The local sandbox allows the
guard directly but denies its slot files when invoked under nested
recipes. Guarded times below are sums of module wall times. Memory is
the largest individual peak. These are incremental measurements.

| Group | Modules | Seconds | MiB |
|---|---:|---:|---:|
| Gauge export and prior controls | 2 | 4.33 | 723 |
| Setup overlay | 9 | 3.73 | 684 |
| Scope and statements | 4 | 1.93 | 394 |
| Walker and body roots | 4 | 1.73 | 373 |
| New controls and composition | 2 | 5.47 | 688 |
| Dependency audit | 1 | 3.57 | 702 |
| Separate retained replay and inventory checks | 16 | 16.56 | 1450 |
