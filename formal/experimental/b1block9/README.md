# F0029 scalar action bodies, Block 9 CP2

The intended consumer is the B1 action reader inside the experimental
certification driver. The generic proof is frozen at 14315ba24. It stops
at the body read inside `Machine.runBlock`. No driver behavior changes.

## What the compiler establishes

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

## Single open record interface

`ActionRecord.lean` defines `Actions.Records` for fixed columns, source
context, prices and helper entries. For **every** consistent world,
mode and related input with a lexical write, action measurement and
height at most 256, it asks for a successful `Machine.record` read
of a give step, body evidence, and correspondence of the record
evaluation at every sufficient fuel and target depth. Init additionally
has empty locals and absent self. This is a theorem parameter.
No record assembly module or proof has been imported.

`fallback` proves that on the flat schema each such read yields the
same term via the actual `walk` fallback through `stateValue`.
Complete literals and receiver spreads both use the same assignments.
`literal` uses determinism of the reader to share the term across
all inputs. The interface imposes no obligation on assembly to
implement choices, statements, or this fallback.

The inspected assembly interface at ffd5dfaaf suggests the following
adapter after independent review.

1. Use `Assembly.legal` on formation for field spelling, then
   `Assembly.shape` on the lexical write. Build `Input` and `Visible`
   from the world, runtime and context in the two receiver modes.
2. Instantiate `Children` from `Receiver.compile` with the method
   prefix and field alignment. Init has no such obligations. The
   earlier `B1RecordScalar` adapter takes the older column-indexed
   `ReadAt` interface and needs the mode-indexed connection.
3. Project `Plan.read` and `Plan.check` from `Assembly.agreement`.
   Convert its `Outcome` cases to a singleton row or empty fault list.

Other outstanding work includes extracting the exact readings and
root membership from formation, the declaration checks around
`runBlock`, the remaining methods, and the original graph crossings.
There is no whole-model conclusion for Die Hard or the order-sensitive
`Named.check` path. The four replay checks and continuation exclusion
remain independent requirements. Installation and policy are unchanged.

## Controls and verification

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
