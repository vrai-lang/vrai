# G4 M5 · production safety for tcommit.three_rms

[FamilyCommitSafe](../../formal/experimental/f0029/FamilyCommitSafe.lean) proves
the production verdict for [unchanged tcommit](../../spock/specs/tcommit.spock).

```lean
theorem tcommitElabSafe (n : Nat) (pos : 0 < n) :
    ElabSafe (Tr.Frontend.tr (graphAt n)) "three_rms"
```

The only premise is positivity. [graphAt](../../formal/experimental/f0029/ParametricInput.lean)
changes the selected RM labels. `threeManagers` proves `graphAt 3 = raw.1`,
the original selection, the exact production acceptance result and safety
on the raw graph. `originalRequest` and `commitPolicy` fix the labels
`r1,r2,r3` at the anchor, the single invariant `State::consistent`,
empty auxiliary list and disabled deadlock checking. The invariant excludes
a committed manager paired with an aborted one. It makes no separate
claim about the history of preparation. This statement covers the
one-request model. The strengthened four-request [prepared family](f0029-family-prepared.md)
has a separate production theorem.

## What both production proofs share

The gate compiles identical Lean templates in separate directories for
tcommit and [publish](f0029-family-publish.md). Each directory has one
export, one selection and one set of proof terms. This is source reuse
across two checked instances. Each instance still needs hand-written
translation and evaluation lemmas.

* **Unchanged proofs.** [Selection and freshness](f0029-family-agreement.md),
  [checker acceptance and tables](f0029-family-checker.md), routing,
  annotations, actor domain and choice, inlining and argument binding,
  field reads, map construction, update, guarded return, predicate entry,
  singleton quantification, atom and map ranges, `Body.preserves`,
  `emit_preserves`, `choice_outcomes` and
  [OutcomesAgree.safe_iff](../../formal/experimental/f0029/FamilySafetyTransfer.lean)
  all apply directly. The existing [parametric induction](../../formal/experimental/f0029/ParametricStep.lean)
  discharges three symbolic returns and three quantified preservation
  obligations. Publish continues to use record induction.
* **Generalized proofs.** [findGoal](../../formal/experimental/f0029/FamilyGoal.lean)
  resolves the sole invariant. [FamilyMapField](../../formal/experimental/f0029/FamilyMapField.lean)
  shares the first map field, binder and declaration facts.
  [stepTranslated](../../formal/experimental/f0029/FamilyTranslated.lean)
  consumes each family's `tailTranslated`. [components](../../formal/experimental/f0029/FamilyComponents.lean)
  ties all translations and `noTypeCheck` to a single production checker state.
  [translatedFull](../../formal/experimental/f0029/FamilyFullTr.lean),
  [acceptedFull and requestAgreement](../../formal/experimental/f0029/FamilyAcceptedFull.lean)
  and [familyMeaning](../../formal/experimental/f0029/FamilyFrontend.lean)
  use the selected state, predicate name, anchor size and deadlock policy.
  [familyAgreement](../../formal/experimental/f0029/FamilyOutcomeTransfer.lean)
  and [familyElabSafe](../../formal/experimental/f0029/FamilyElabSafe.lean)
  complete both proofs. The named corollaries identify the selections.

The [gate](../../formal/experimental/f0029/justfile) supplies two varying
imports. `FamilyTail` is `FamilyCommitStep` or `FamilyPublishStep`.
`FamilyInstance` is `FamilyCommitGoal` or `FamilyNoTypeCheck` and imports
the family's remaining component proofs. No extra checker-success,
translation-success or agreement hypotheses appear in the endpoints.

## What tcommit adds

| New reusable rules | Concrete obligations |
|---|---|
| [Single field and four-way sum](../../formal/experimental/f0029/FamilySingle.lean) | Construct one all-working map. Prove that the map, key and four nullary tags generate no range predicate. Check the destination, key and constructor in each of three writes. |
| [Ordered branches and member calls](../../formal/experimental/f0029/FamilyAlternatives.lean) | Resolve `prepare` and `decide` through the checker tables. Preserve the nested alternatives and the caller's choice of manager. |
| [Helper inlining](../../formal/experimental/f0029/FamilyHelper.lean) and [logic](../../formal/experimental/f0029/FamilyLogic.lean) | Translate both quantified helpers with their receiver and scopes. Check equality, inequality, membership in the two-tag literal and short-circuit guards. |
| [Quantifier entry, step and exit](../../formal/experimental/f0029/FamilyAllBinders.lean) | Resolve and translate both ordered binders of `consistent`. Compare the complete singleton observation list at every value. |
| [Shared evaluation](../../formal/experimental/f0029/FamilyTemplate.lean) | Check both action templates under their local bindings and the symbolic manager domain. |

[initialOutcomes](../../formal/experimental/f0029/FamilyCommitControls.lean)
and [observationsAgreement](../../formal/experimental/f0029/FamilyAgreement.lean)
prove one initial map with no fault and exact predicate results.
[allOutcomes](../../formal/experimental/f0029/FamilyAgreement.lean)
equates the entire successor list and fault flag for **every** input
`Val`. Equality preserves order, multiplicity and failures, including
on invariant-violating states and incomplete maps.

## Failure evidence

[Kernel controls](../../formal/experimental/f0029/FamilyCommitControls.lean)
change only the returned model. At two managers, removing the universal
abort guard allows prepares at 0 and 1, a commit at 0 and an abort at 1.
The final state violates `consistent`. The intact action at the penultimate
state returns only the all-committed state. The mutant returns that state
followed by the violation. At one manager, requiring progress fails after
prepare and commit. A partial map separately produces both a valid
successor and a fault, and predicate evaluation faults.

The host recipe `experimental-tcommit-test` depends on the publish and
record tests. It checks the experimental subject, the selection and four
templates, compares the installed finite artifact's graph with the proof
input and reuses [the existing source mutation](../../formal/experimental/f0029/induction_control.py).
It requires an open `ParametricStep` with no receipt, a separately verified
size-two replay, rejection of that path on the original and rejection of
zero-sized witnesses. The kernel control above proves unsafety of the edited
action. The host replay tests the independently edited source file.

## Marginal cost

At `f03db12e7`, the tcommit extension beyond the cached production
dependencies, M2 checker derivations, `FamilyArm` and M3/M4 generic rules
cost **36.19 seconds**. The table sums one successful direct
`lane_lean.py` run per module using Lean 4.37.0, one thread, warnings as
errors. Peak is the largest individual process in decimal MB. These
figures exclude retries, host installation and installed CLI time.

| Work for tcommit | Modules | Seconds | Peak MB |
|---|---:|---:|---:|
| New reusable rules | 6 | 3.65 | 1,029 |
| Shared goal and map facts | 2 | 8.75 | 1,181 |
| Family-specific translation | 7 | 8.35 | 1,182 |
| Family-specific evaluation | 2 | 3.07 | 1,175 |
| Shared step, assembly and transfer | 10 | 8.87 | 1,131 |
| Existing induction templates | 2 | 2.12 | 1,137 |
| Named corollaries and controls | 2 | 1.37 | 1,052 |

The 11 tcommit-specific modules account for **12.79 seconds** and 55
theorem declarations including lookup facts and controls. The six generic
modules add 21 audited rules. After caching those rules, the remaining
25 tcommit instantiations cost 32.53 seconds. The common source still
requires kernel checking on each export. Reusing `noBits` removed a
second layout proof in publish. Its predicate body went from 7.77 to
0.68 seconds. An attempted replacement of the original layout rewrite
exhausted 450,000 heartbeats and was discarded.

The 32 publish modules rebuilt here took 30.65 seconds with the record
induction templates cached. The 49 tcommit and 46 publish axiom reports
used only `propext`, `Classical.choice` and `Quot.sound`. The six reusable
modules also run `Induction.audit` directly. These are local measurements
of the changed paths. The host runs `experimental-family-passes` from
fresh exports before `experimental-tcommit-test`.

## Guarantee boundary

The production theorem starts at the exported graph and uses the
authoritative checker and [production definition of safety](../../formal/Pipeline/Pipeline/Surface/Verify.lean).
The installed driver continues to issue an **experimental parametric
induction receipt**. Parsing, export and supervisor execution are outside
the Lean theorem. The production proof remains a separate gate for the
same input. Receipt integration, [SI-05](https://github.com/vrai-lang/vrai/issues/551)
specialization independence, F0028, the production differential and
human review remain open. No signed claim changes.
