# Experimental replay for constrained temporal properties

A finite proof spends much of its time interpreting the same source
expressions at different states. This experiment specializes the
interpreter to the loaded program while leaving the current state open.
It targets the experimental source driver's constrained finite path.
It produces no CLI verdict and no ledger entry.

The [direct response](../v11_direct_response) and
[stabilization](../v11_stabilization) readers select occurrences.
Their writers propose the same witnesses as before. Selection uses the
requested source and its imports. In particular, no extra file supplies
an invariant, a rank, a helper or a choice of strategy.

## What the kernel checks

1. Bind the graph, model, scope and property to the original reader.
2. Prove by conversion that the generated function equals the conjunction
   of the original `FairTable.step` and the property-specific row check.
   This equality holds for **every** tree, state and list of slots,
   including rejected edges and inputs that fault. Only an equality that
   passes the kernel allows the specialized code to be used.
3. Check one conjunction at each node. The existing slicing machinery
   checks the subtrees and their separating states. `Replay.split` recovers
   the two premises required by the original theorem.
4. Apply that theorem, then run the original dependency and axiom audit.

The writer unfolds known calls and substitutes arguments. A recursive
call or a construct it does not specialize stays with the interpreter,
at the remaining fuel. Source filters still act on raw successors,
including checks on excluded destinations. Fairness still considers
all changing outcomes of an action. The continuation proof must use
admitted moves or implicit stutter.

## Reproduce

Use the f0 `cache-build` recipe with layer `cli`. In this directory use
`just prove BUILD LEAN DUMP ENTRY MODEL...` with absolute paths to that
build, Lean, the surface exporter and the entry file. The existing
experimental runner enforces the same process and cumulative budgets.

`just controls BUILD LEAN DUMP SPOCK` compares with ordinary Spock.
The controls include an excluded step that leaves a raw fairness
obligation enabled, a broken invariant just beyond a constraint, a
predicate undefined before stabilization, and incorrect slots. Any
failure to obtain or check evidence leaves the occurrence open.
