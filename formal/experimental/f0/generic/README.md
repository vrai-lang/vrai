# Tuple induction for #557

Run the [generic-induction recipe](../justfile) with a fresh output directory,
lane guard, Lean binary and AST dumper. It builds the previous pilots and then
eight tuple modules. The intended consumer is the certification driver's
experimental safety strategy. Integration would require checked input and
certificate handling, automatic selection, and corpus evidence including
distinguishable unsupported inputs, unresolved proofs and replayed violations.
This experiment changes no issuance path.

## Proof boundary

* `TupleRead` resolves source field names to positions in declaration order.
  The fragment has one initial integer record, scalar ranges or plain Int
  fields, a single action or a list of alternatives, and simple guards.
  Writes support constants, copies, offsets and an offset followed by
  remainder with nonnegative dividend and positive divisor. All writes read
  the old tuple. Predicates include comparisons with constants, sum equality,
  finite literal membership and conjunction (reader depth limit 32).
* Extraction alone gives no verdict. `TupleProof.Bridge` checks the initial
  record, deadlock setting, exact raw step, predicate slots and assembled
  records against the source semantics. The open equations quantify over
  arbitrary integers, one per field. This also checks spread and field order.
* `prove_tuple` uses the requested slots. `prove_tuple_with` accepts a separate
  candidate indexed from zero. The invariant includes arity and checked
  integer bounds. The tactic splits guards and proves initialization, enabled
  arithmetic (including intermediate sums), simultaneous preservation,
  implication and deadlock progress where required. Splitting many independent
  guards can be expensive. The proof does not traverse reachable states.
* `TuplePilot` reuses the scalar and inline ledger inputs. `TupleHandshake`
  uses the unchanged phase 3 export and supplies no strengthening. Its
  conclusion is source safety for the quoted graph. The AST exporter remains
  outside Lean. There is no refinement or liveness claim.
* `TupleControls` proves failure of the extracted obligations for each control.
  Checked replay separates overflow and a broken producer from the weak
  candidate's unreachable step. Only the scratch copy changes the producer.
  `TupleAudit` checks the transitive dependencies of the new theorem roots.
