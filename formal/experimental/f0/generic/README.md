# Tuple induction for #557

Run the [generic-induction recipe](../justfile) with a fresh output directory,
lane guard, Lean binary and AST dumper. It builds the previous pilots and then
nine tuple modules. The intended consumer is the certification driver's
experimental safety strategy. Integration would require checked input and
certificate handling, automatic selection, and corpus evidence including
distinguishable unsupported inputs, unresolved proofs and replayed violations.
This experiment changes no issuance path.

## Proof boundary

* `TupleRead` resolves source field names to positions in declaration order.
  The reader accepts 1–32 integer records after source loading and deduplication.
  This cap bounds the proof input only. It does not bound the cost of loading.
  The fragment supports scalar ranges or plain Int fields, a single action
  or a list of alternatives, and simple guards.
  Writes support constants, copies, offsets and an offset followed by
  remainder with nonnegative dividend and positive divisor. A field may select
  between two such writes with one statement-free if/else. Only the selected
  arm must be defined. All writes read the old tuple. Predicates include comparisons with constants, sum equality,
  finite literal membership and conjunction (reader depth limit 32).
* Extraction alone gives no verdict. `TupleProof.Bridge` checks the exact
  list of initial records, deadlock setting, exact raw step, predicate slots and assembled
  records against the source semantics. The open equations quantify over
  arbitrary integers, one per field. This also checks spread and field order.
* `prove_tuple` uses the requested slots. `prove_tuple_with` accepts a separate
  candidate indexed from zero. The invariant includes arity and checked
  integer bounds. The tactic splits guards and proves initialization
  for every start, enabled
  arithmetic (including intermediate sums), simultaneous preservation,
  implication and deadlock progress where required. Splitting many independent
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
  `TupleAudit` checks transitive dependencies including all six controls.
