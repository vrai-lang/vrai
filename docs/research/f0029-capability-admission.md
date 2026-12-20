# F0029 production capability admission

The experimental installed driver at `ff633e585` preserved all seven
certificates and added none. Nine inputs now receive an explicit refusal
before induction. The full development survey took 321.529 fewer seconds
(12.28%). This is a diagnostic and cost improvement. Proof coverage stayed
at 7 of 108.

## Paired outcomes

The [108-row comparison](f0029-capability-admission.tsv) pairs the installed
host run with the [frozen survey](../../formal/experimental/f0029/challenge/GrammarResults.tsv)
at `2dfa38d39`, using its validated outcomes from driver `51f760bf4`.
Every source digest matched in both runs. The comparison records the exit,
classification, diagnostic or endpoint, and CLI wall seconds for each input.
The 99 unchanged classifications also retained their recorded details.

| Outcome | Frozen | Admission |
| --- | ---: | ---: |
| Production certificate | 6 | 6 |
| Structural certificate | 1 | 1 |
| Unsupported | 66 | 75 |
| Inconclusive | 5 | 5 |
| Evidence failure | 30 | 21 |

`reference`, `literal-update`, `duplicate`, `explicit-policy`, `set-copy`
and `set-tag` retained `F0029.Bridge.Generated.everyPositive`.
`bounded` retained its generated predicate and
`F0029.Induction.Run.structuralEverySize`. Each pair preserved its artifact,
ordered requests, mandatory checks and conclusion. Each of the 14 receipt
digests matched its own packet. Different invocations and installations
produced distinct receipts.

Only `plain-int`, `tuple`, `init-not-first`, `actor-dispatch`,
`global-dispatch`, `tree-dispatch`, `two-arguments`, `free-fn` and `no-list`
changed from exit 150 to exit 15. Their new reasons identify unsupported
production proof shapes. The probe inspects source syntax before induction.
The supervisor uses the same endpoint selection for admission and claims.
The original failures remain in the frozen record.

## Time and limits

| Disjoint groups | Probes | Frozen seconds | Admission seconds | Seconds saved |
| --- | ---: | ---: | ---: | ---: |
| Newly refused | 9 | 496.405 | 26.104 | 470.300 |
| Preserved certificates | 7 | 728.616 | 855.625 | −127.010 |
| Other unchanged outcomes | 92 | 1393.278 | 1415.040 | −21.762 |
| Total | 108 | 2618.298 | 2296.769 | 321.529 |

The nine refusals reduced CLI time by 94.74%. Their old attempts spent
349.527 seconds after proposal, measured as attempt wall time minus
proposal time. That interval includes verification and failure handling.
The new refusals never entered verification. The remaining 99 probes took
148.772 seconds longer, including a 17.43% increase for the seven successes.
Each survey ran once per input, so these observations cannot isolate host
load or establish a repeatable change in proof speed. Totals use unrounded
wall times and exclude setup and controls.

## Failure controls and remaining work

- The previous and current structural installations both certified
  `global-dispatch` with identical settings and proof subject. The production
  installation refused that same source and settings in one attempt.
- With direct dispatch and a false initial invariant together, production
  reported unsupported dispatch. Structural reported the false initial
  observation at slot zero.
- Inverting the realization proof on the admitted `reference` input failed
  the `ReceiptRealized` audit in one attempt at exit 150, without evidence,
  artifact, backing or fallback.
- Of the 21 remaining evidence failures, two precede strategy execution.
  `set-empty` still fails proposal in `ParametricStep`. The 18 verifier
  failures comprise two in `FamilyInit`, eleven in `FamilyActions`, three in
  `DerivedMoves` and two in `ReceiptGenerated`. The last two are the open
  `exists` and `set-subset` correspondence failures.

The host used the [installed admission-survey recipe](../../formal/experimental/f0029/installed/justfile)
with private installation copies and the public development captures.
The recorded comparison has SHA-256
`f2fe6d56e68de2d102befff9c23c292ee224ab195937ef95b6930c197d238e2e`.
This report covers development probes only.
