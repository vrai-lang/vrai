# Experimental representative search

Spock uses a renamed state as the key, then explores a real state with
that key. The explored state need not be the key. In the unreduced Lean
semantics the following facts suffice to justify that choice.

* The declared renamings preserve the reachable graph (`Laws`).
* Whenever two reachable states have equal keys, one is a renaming of
  the other (`Separates`). The key may be **any** renaming of its state.
  Inverting the second state's moves gives a renaming from the first
  state to the second. If each key is the least image in an antisymmetric
  order, the converse holds too (`leastKey`).
* The search keeps real reachable states, covers all initial keys and
  covers every successor key of every retained state (`Complete`).

Given these premises, `represented` transports each step of a concrete
path to an edge out of a retained representative. The next representative
can differ again, so the proof composes the renamings along the path.
`observations` then gives equality of the sets of diagnostic results,
including failures. These two theorems in `RenameRepresentative.lean`
do not assume that the system is safe. The source checker in this
experiment still **uses safety** to establish its `Laws` premise. The
reduction theorem cannot replace that proof.

`RenameKeys.lean` takes a permutation of each declared type and chooses
the first resulting image in the Lean order. It proves this is a separating
key and supplies a small reference exploration. Only a final closure
check licenses the result. The order in which this implementation keeps
states need not match Spock's. This does not verify the Rust implementation,
the effect of resource exhaustion, trace selection or any stricter errors
in the symmetric evaluator.

`just representatives` takes the same arguments as `just controls`.
For the two-type fixture it checks the representative count in Lean,
shows that retaining only the initial layer misses a key, and refutes
using a constant key. Only then does the test compare the count with
Spock. This experiment does not change coverage or the accepted finite
orbit claim.
