# Tuple induction for #557

Run the [generic-induction recipe](../justfile) with a fresh output directory,
lane guard, Lean binary and AST dumper. It builds the previous pilots and then
ten tuple modules. The [finite map extension](finite-maps.md) adds a separate
proof strategy for quantified pair exclusions. The intended consumer is the certification driver's
experimental safety strategy. Integration would require checked input and
certificate handling, automatic selection, and corpus evidence including
distinguishable unsupported inputs, unresolved proofs and replayed violations.
This experiment changes no issuance path.

## Proof boundary

* `TupleRead` resolves source field names to positions in declaration order.
  The reader accepts 1–32 records after source loading and deduplication.
  This cap bounds the proof input only. It does not bound the cost of loading.
  Fields can mix plain integers, direct integer ranges and finite atoms.
  Each referenced atom domain needs a unique binding with 1–32 distinct
  labels. Domains are expanded only for a single typed action binder with
  a statement-free record body. A preceding guard can disable the entire
  choice. Binding uses an explicit name or field shorthand. Unwritten
  fields retain their old values through spread.
  Integer writes support constants, copies, offsets, literal minus field
  and an offset followed by remainder with nonnegative dividend and
  positive divisor. A field may select
  between two such writes with one statement-free if/else. Only the selected
  arm must be defined. All writes read the old tuple. Integer predicates
  include comparisons with constants, sum equality,
  finite literal membership and conjunction (reader depth limit 32).
* Extraction alone gives no verdict. `TupleProof.Bridge` checks the exact
  field schema, list of initial records, deadlock setting, raw step,
  predicate slots and assembled records against the source semantics.
  The open equations quantify over
  arbitrary integers, one per field. This also checks spread and field order.
* `prove_tuple` uses the requested slots. `prove_tuple_with` accepts a separate
  candidate indexed from zero. The invariant includes arity and checked
  integer bounds. The tactic splits guards and proves initialization
  for every start, enabled arithmetic (including intermediate sums),
  simultaneous preservation, implication and deadlock progress where
  required. Splitting many independent
  guards can be expensive. The proof does not traverse reachable states.
* `TuplePilot` reuses the scalar and inline ledger inputs. `TupleHandshake`
  uses the unchanged phase 3 export and supplies no strengthening. Its
  conclusion is source safety for the quoted graph. The AST exporter remains
  outside Lean. There is no refinement or liveness claim.
* [TupleClock](TupleClock.lean) checks the exact starts 1 through 12 and
  generated range slot of the unchanged hour clock. The same tactic proves
  [pulse](pulse.spock) with two initial rows. When level is INT64_MAX the
  inactive addition would overflow. The selected arm resets level while
  previous receives the old value. Neither proof supplies strengthening.
* [TupleControls](TupleControls.lean) separates failed induction from replayed
  violations. A shortened clock start list contradicts the bridge. Scratch
  mutations wrap hour 12 to 0 or select the overflowing pulse arm after one
  transition. Both traces are rejected on the originals. A wrong wrap to a
  different in-range hour would require a step property beyond this target.
* [TupleAtoms](TupleAtoms.lean) proves source safety for the unchanged
  asynchronous interface. The three atom ordinals and both bounded fields
  are symbolic in the induction step. The reader checks the domain tag
  and ordinal on input. The invariant excludes negative and out-of-domain
  ordinals independently of any supplied strengthening. The generated slot
  checks all bounded fields in declaration order. It mirrors the single
  physical source slot, including the true mark for each unbounded field.
* The kernel compares the entire guarded batch with the raw source step
  before deduplication. Omitting one send choice breaks this equality.
  Other controls reject invalid atoms and replay an initial deadlock and
  a false generated slot after changing only the second bound. The latter
  two mutations still admit exact bridges but cannot satisfy induction.
  `TupleAudit` checks transitive dependencies including all ten controls.
* This extends only the induction pilot. The pending private proof contract
  has a separate integer-only binding. No atom receipt is issued.

## Selection for the scatter and timer rules

[TupleSymbolic](TupleSymbolic.lean) lets the
[experimental CLI](../frontend/cli/README.md) choose the two
[Wave 6 rules](../frontend/census/induction/README.md#wave-6-symbolic-rules).
`Scatter.select` and `Timer.select` first compare a proposed layout with the
source step and requests on a few sample rows, including rows outside the
invariant. A lookalike model then goes to the finite engine. Agreement on
samples is no evidence. The bridge still states every equation at arbitrary
rows.

`kernel_eq` closes an equation with `Eq.refl` and performs no evaluation in
the elaborator. The kernel evaluates it while checking the enclosing
theorem, so a false equation fails there. `tuple_kernel`, `scatter_kernel`
and `timer_kernel` prove the same bridges as the original tactics this way.
The original tactics remain for the census, whose controls match their
error messages.
