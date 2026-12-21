# F0029 private B1 cover proof

The intended consumer is a separate safe arm of the scheduled B1 packet
validator. This directory adds no arm, statement, packet schema or issuer.
It overlays the projection at `14db4ff9b` with Block 11 at `574c8095f`.
The proof and dependency audit were frozen at `5f21b2c9e` before the model
and observations were added.

## Interface for the packet owner

`B1.V1.Scheduled.Cover.check a ir xs n` consumes the admission, loaded IR,
the one list of executed IR values and the observed distinct count.
`Cover.checked` takes the original program's load equation and a successful
check. Its `Evidence` retains the executed program equality, #608, model and
policy agreement, the fixed B1 comparison with `ModelEquiv`, IR cover and
safety, transferred core safety, finite certification and independent
source closure and safety. `RowAdapter.project` fixes the source list
position by position. Only the lookup tree is sorted. Its contents must
equal the sorted projection and be a permutation of the original core
rows. The explicit permutation and duplicate checks can be quadratic.

The count is the number of distinct cover entries. Every reachable IR
state occurs. A clean closed superset can also pass at its own size.
The packet owner must bind the executed program, graph, selection, cover
and count to the same run, require exit 0 and no failure in a separate
arm, check the complete inventory including endpoint literals and request
sites, and supply ordinary checker acceptance and the statement and kernel
wrapper. Row alignment checks field shapes and leaves range satisfaction
to the mandatory checks. The pinned packet validator stays named-only.

## Reproduction and evidence

Use the local justfile with absolute paths. `observe` takes the OPS-96
install and a fresh output directory. `verify` takes the lane guard, stock
Lean, the library path and that output. The library needs the pinned
`B1V1Binding` and `B1V1Admission`, the three projection modules through
`B1RowList`, their B1 prerequisites including `B1Fuel`, and the frozen
checker modules. `freeze` takes the OPS-96 output root and the test output.
The author ran the guarded Lean commands individually.

The ordinary VM returned success with three distinct states and four
generated states, including the return to the empty buffer. The two
observations agreed byte for byte on the graph, IR, cover and settings.
The fixture reads the real frontier values with `CertifiedRun.readRows`.
Its strict invocation options are synthetic. No strict execution or
installation acceptance is claimed.

The kernel accepted the captured and reversed covers. The controls check
a clean extra row at its own count, omitted successor with adjusted count,
empty, duplicated and miscounted covers, enabled deadlock, generated and
named failures, overflow beside a successful sibling, crossed field names,
a changed transition and a continuation in an unused action. The last
three edits retain a valid IR cover in isolation.

The fresh guarded run of the four modules took 6.095 s total wall time
including elaboration and audit, with 1.316 GiB peak RSS. The examples
took 1.500 s and the controls 2.428 s. Eight axiom reports used only
standard axioms. The generic theorem reached 15,148 constants and 2,542
imports with no banned dependencies. The audit excludes the old
`RustSearch.Inputs`, `validateRows`, raw `checkLowering` and source search
from the theorem's constant dependencies. Shared types still bring in
some of their modules transitively.
