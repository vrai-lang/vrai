# Experimental stabilization under constraints

This certificate is for a universally quantified family of
`eventually(always(predicate))` properties. Its intended consumer is
the experimental source driver's constrained path after review and
approval. No CLI or ledger result is produced.

The untrusted proposer repeatedly removes leaves from the graph of
admitted **changing** steps. A number records the longest distance to
a leaf. The kernel checks the following conditions on the safety table.

- Every admitted change strictly lowers the number. Stuttering can
  happen forever even when step constraints reject reflexive pairs.
- A state without an admitted change must allow a fair stutter. By
  induction on the number, every reachable state therefore admits
  a fair continuation.
- All fairness actions and predicates answer wherever reachable.
  Every state where all raw actions of the fairness clauses are
  disabled must satisfy every instance, even if other moves are possible.

Every behavior eventually becomes constant. On a fair behavior all
the raw fairness actions must be disabled there, so all predicates
hold from that point on. A changing cycle can defeat the proposed
certificate even for a true property. Failure to prove stays open.

Use the f0 `cache-build` recipe with layer `cli`. The local
`just prove BUILD LEAN DUMP ENTRY MODEL...` recipe takes absolute paths
to the build, Lean executable, surface exporter and requested source.
`just controls BUILD LEAN DUMP SPOCK` compares the kernel results with
the ordinary Spock binary and checks malformed evidence. The positive
step-filter case removes a reset edge from the same graph whose
unfiltered cycle refutes the property.
