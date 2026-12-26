# Experimental replay of fair refinement rankings

This is a candidate for the finite route of the [source certification driver](../cli/README.md).
It emits no receipt or ledger row. It needs no model-specific code or supplied proof file.

Use `just prove LIB OUT SPOCK DUMP ENTRY MODEL` in this directory. The recipe opts in with
`--experimental-fair-rank`. Supply absolute paths to the `lib` directory of the f0 `cache-build`
recipe's `cli` layer, a fresh output directory, Spock and `surface_ast_dump`. The source path
is relative to the repository root. `just controls LIB OUT SPOCK DUMP` checks small examples.

## What the kernel checks

* [Propose.lean](Propose.lean) reads the source with `readF`. For each selected request the
  driver asks Spock for an [F0014](../../../../../docs/F0014-effects-and-certificates.md)
  certificate on that source. It converts component ranks to ordered intervals, nesting
  another ordering where a strong helper is disabled. Spock may number states differently
  in different requests. Each numbering is attached to its own decoded states.
* [FairRank.lean](FairRank.lean) checks closure, state and step properties, mapped starts and
  steps, and every fairness action at each state. It checks an actual fair continuation from
  every reachable state. The proposer tries to drain outstanding actions to a fair stutter.
  Failure to find such a continuation is inconclusive.
* For each goal, consider a suffix that never takes it. A weak goal must stay enabled on
  a violating suffix. A strong one must be enabled infinitely often. The checker evaluates
  those conditions on the images, and model fairness on the concrete steps. Every step,
  including stuttering, must either discharge the obligation or pass `Empty.fine`.
  [Its soundness theorem](../v11/V11TemporalSplit.lean) rules out an infinite fair suffix.
* `Result.lean` proves the existing [fair refinement claim](../statement_v11/FairRefineStatementV11.lean)
  about the exported parser graph. `Audit.lean` checks the graph again, requires a nonempty
  selection with no pending refinement and runs `auditFast`. Model temporal properties stay
  open. The kernel proof does not verify the Rust parser or authenticate the source bytes.

The experiment still lists states. It uses the existing finite replay ceiling, the CLI's
per-process budgets and a single kernel process at a time. It does no temporal product
search. It leaves constraints and symmetry to other routes. A failed engine check,
missing ranking, resource refusal or unsuccessful replay yields no proof. No conclusion
from this experiment changes the installed driver's result.
