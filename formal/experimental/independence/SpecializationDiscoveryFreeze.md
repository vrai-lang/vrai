# SI-05 discovery freeze for the independent submission

This is a historical record. The [original protocol](https://github.com/vrai-lang/vrai/blob/731b4be7a487e7bc42bf37e56cd82c7b6d0df124/formal/experimental/independence/SpecializationDiscoveryFreeze.md)
froze implementation `237b733be629e4af650bf9db880712089d5d50ca` and
[AuthorGuide.md](AuthorGuide.md) with SHA-256
`d35cb0ff06e50f393144b4822fec57c569e036eec66b32f75623ff656a46549f`.
See [the result](SpecializationChallenge.md) and
[the portable replay](README.md#reproduction). The following rules governed
the first submission.

## Frozen scope

The coordinator gives a fresh independent author **only AuthorGuide.md**. That file defines the source grammar, the delivery layout and the three required versions. It contains all syntax and instructions the author needs. Keep the implementation, existing examples, prior results and this host protocol separate from the author's brief. Do not choose among candidates, amend the grammar, or adjust the runner after seeing the model. Preserve the first submission and first outcome, including a failure. Label any later diagnosis or revised submission separately.

This is the experimental F0029 provider's SI-05 discovery test. Its input boundary with #580 is the unchanged production parser graph and the selected model name. #580 owns model settings and invocation choices. This test follows generic calls in all loaded ordinary bodies, including uncalled functions. It uses resolved model settings to check coverage of the selected caller. No handwritten catalogs, request lists, expected specialization identities, type tables, model-specific Lean or changes to Vrai may enter the run.

## Acceptance rules

1. **Judge the input independently.** Apply the [source grammar](AuthorGuide.md) to the original bytes, independently of the tool's answer. All three versions must parse and pass Rust lowering and Lean production checking for the selected model. Check that the positives exercise two resolved tuples of one method, repeated allocation identity, an uncalled free function and a caller named by the selected model. The runner compares parsed items without spans, preserving each file's declaration multiset and import order. At least one file must change declaration order.
2. **Require both positives to reconcile.** A valid in-scope production success that fails discovery or reconciliation is a **capability failure**. Do not reclassify it as out of scope. `assess` must accept each version independently. The audited checks cover qualified owners, substitutions, source occurrences and their order per caller, actual allocation origins, queued methods, both drains, installed signatures, recorded reads and conversion placement. Multiple action probes are predicted visits. Each committed source occurrence counts once. An allocation is shared across repeated requests for the same owner and resolved type tuple.
3. **Compare occurrences and bodies.** Compare each caller's ordered occurrences with duplicates retained. Match all queued method translations by qualified owner, resolved arguments and method, allowing allocation numbers, file indices and spans to move. Compare the emitted representations or exact translation errors at common fuel 1000. Equal errors are recorded as errors and supply no successful evaluation. The [independence theorem](SpecializationDiscovery.md) relates the selected recorded body to projected schedules retaining its hit. Its statements about values, faults, refusals and verdicts require a **common environment and enclosing model constructor**. The cross-file comparison is an experiment on these submitted sources. It establishes no universal equality for separately edited whole models.
4. **Report the applicable observations.** For each call, distinguish a provider outside its unary scalar interface, a provider refusal, emitted evidence and a literal evaluation. Whenever evaluated, the F0029 scalar result must match production body evaluation, including faults. The two versions must agree on provider replies and on the Lean model observation. The extra model observer covers initial faults and single integer initial states with stutter, refusal or step fault. For observed verdicts compare Rust safety or violation and, for a safe run, stutter versus refusal. For faults require a Rust undefined outcome. Rust lowering is checked even when this observer does not apply. Report unavailable comparisons, errors and inconclusive results separately. They supply no verification verdict.
5. **Demand the precise refusal control.** Removing one direct generic argument wrapper from `nested` must restore the original parsed declarations, ignoring spans. Production must accept it. Discovery must return `.error (.outside .unsupported)` with no observations. A type error, a different gap, exhaustion or success fails this control.
6. **Preserve failure meanings.** Report a production rejection with its diagnostic and precedence. Keep resource exhaustion, source or syntax gaps, recording disagreement, failed observation, malformed submission and infrastructure failure distinct. Each drain gets 100000 polls independently. For an accepted inventory, the first costs one per method of every distinct specialization plus a final empty poll. The second needs one empty poll. Parser, checker and traversal depth, body translation fuel and host resources are separate limits. An invalid caller can roll back its work. A queued error can be preempted by exhaustion at one poll and recovered with the final poll. Below the production budget an unavailable metered start is a source gap. The baseline exercises these boundaries.

## Rehearsal and later controls

The original rehearsal used the qualified fixture and model `m`. It reused
the two aliased imports, added a second type tuple, moved the uncalled
function and wrapped one argument in a nested generic call.

Before freezing, the rehearsal ran from a clean detached checkout of the pinned implementation. Two host sampling timeouts interrupted the baseline. The affected modules were retried under the same guard before evaluating any of the three versions. The baseline passed 108 graphs, 234 occurrences, 354 predicted visits, 216 jobs and 190 scalar comparisons. The isolated shared-stamp, dropped-conversion and moved-conversion controls detected changes in 16, 32 and 32 models respectively.

| Rehearsal version | Production | Discovery | Allocations | Jobs | Polls by drain |
| --- | --- | --- | ---: | ---: | --- |
| Original | Accepted | Accepted | 3 | 6 | 7 and 1 |
| Reordered | Accepted | Accepted | 3 | 6 | 7 and 1 |
| Nested | Accepted | Unsupported, no evidence | N/A | N/A | N/A |

The two positive versions each had four source occurrences and seven predicted visits. The `Nat` and `Int` allocation slots exchanged positions. The six translated bodies and all four scalar results agreed by identity. Lean observed initial value 4. Both Lean and Rust reported safety with a stuttering transition. These results establish the rehearsal only. The author has supplied no input to this run.

The coordinator obtains the independent submission. The later invalid-caller, budget, allocation and conversion controls use separate inputs. Keep those runs separate from the sealed first result. This freeze makes no claim of graduation or integration with the installed certification driver.
