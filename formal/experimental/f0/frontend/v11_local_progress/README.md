# Experimental local progress under constraints

This experiment proves the existing [SafeQ](../v11_confined/V11Confined.lean)
statement for all requested properties together. It is intended for
the constrained path of the experimental source driver. Its new
certificate still needs review and approval before integration or credit.

The reader is unchanged. Each request must be selected and every duty
must concern a whole behavior. Two sufficient conditions are supported
for state predicates P and Q.

- For `always(P ==> always(Q))`, check that P implies Q at the same
  state and Q persists over every admitted move. Stutters preserve Q.
- For `leads_to(P, Q)`, at a state with P and without Q require some
  raw fairness clause to be enabled. Every admitted change must reach Q.
  A reply that never arrived would leave a constant tail in conflict
  with either kind of fairness.

There must be an admitted start. From each reachable state either all
raw clauses are disabled or one admitted step reaches such a state.
Stuttering there gives a fair extension. An action can be enabled solely
by an excluded result, which cannot witness that step.

The existing sliced safety check examines raw starts and successors,
including excluded ones. The proposer generates the table solely from
the requested source graph. Replay computes successor slots from it,
then checks each slot and every local condition in the Lean kernel.
The audit rejects any dependence on search. A failed condition or
exhausted budget leaves the request open.

Use the f0 `cache-build` recipe with layer `cli`. In this directory run
`just prove BUILD LEAN DUMP ENTRY MODEL...` with absolute paths to the
build, Lean, `surface_ast_dump` and the source file. The
`just controls BUILD LEAN DUMP SPOCK` recipe also takes the Spock
executable. It compares with ordinary checking, including a state-only
property violated beyond a constraint, a fair stutter that violates progress, broken
persistence and blocked fair actions.
