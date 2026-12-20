# F0029 engineering reuse (#609)

## Production capability

The experimental every-N driver synthesizes proofs of safety and progress
for protocols in its documented grammar. This report measures two distinct
questions. What changed to support more inputs? What could an already frozen
driver handle on its first scored attempt?

### Marginal cost of the #576 rule repairs

The comparison starts at `e5de65c1d`, after the admission survey, and ends
at the accepted `7f27bcb34`. The unit is a distinct proof rule, counted
once even if several inputs exercise it. A proof written or specialized for
one particular model counts as model-specific. A generic alternative in
the production generator counts as shared. Examples, controls and reruns
are recorded separately.

| Capability added | Production module | Shared rules added | Model-specific proof changes |
| --- | --- | ---: | ---: |
| Write an empty set using the target type | FamilyActions | 1 | 0 |
| Initialize a singleton with the recorded element type | FamilyInit | 1 | 0 |
| Derive direct inequality from recorded operands | DerivedTerms | 1 | 0 |
| Choose a common actor across alternative progress guards | RecordStep | 1 | 0 |

**Four shared additions and zero model-specific proof changes.** The first
three alternatives entered at `5e04d4690`. The fourth entered at
`1a7a66592` after a combined development example failed progress.
The three original inputs and the combined example stayed unchanged
through their respective repairs.

**Dependencies.** Four production proof inputs changed. The installed
package moved three derivation templates from `60b8c60a1` to `5e04d4690`.
The progress template uses the revised RecordStep at the measured head.
The four modules changed no import edges. No external dependency lock,
package manifest or toolchain revision changed. A separate control module,
`installed/RuleControls.lean`, added two test-only import edges to
`Induction` and `Pipeline.SymEval`. These counts measure direct inputs
and imports. They make no claim about transitive recompilation.

The host acceptance recorded in #576 (comment 7892526508) reissued the
three repaired certificates, the combined example and seven prior
successes. Six of those seven used production endpoints and one used a
structural endpoint. Both mutants were rejected. Withdrawing each of the three
derivation rules prevented certification. These are development and
regression checks. **No new frozen holdouts were scored for this repair
interval.** Its first-attempt holdout rate is undefined.

### Frozen first attempts

| Trial | First scored result | Attribution |
| --- | --- | --- |
| Round one | Failed | Preserved as scored, including the separate barrier reuse failure |
| Round two at `2dfa38d39` | 2 of 2 passed | Both independently authored protocols passed before the later rule repairs |

Round two used a preregistered grammar and sealed inputs. Both protocols
share a class with an existing development example. Independent comparison
found additional transition or safety obligations in each. The first
author had tool access but made no tool calls. Capture digests were
recorded locally before scoring and published afterward. The result
supports reuse within the tested grammar. Broader protocol diversity and
public feature graduation are separate questions.

The #576 record includes the first-round decision (7888033502), round-two
freeze (7890058410), submissions (7890136149), scoring (7890749676),
novelty review (7890782058) and installed repair acceptance (7892526508).
The source comparison and holdout observations refer to those milestone
revisions, independently of which revisions have landed on main.

For each future milestone, name its production consumer and capability,
record the before and after revisions, list changed proof sites and
dependencies, and give the frozen population and first-attempt outcomes
with disclosures. Keep later repairs and repeats outside that population.
