# F0029. Evidence-producing elaboration and compositional verification

## Decision

The [#608 continuation-order restriction](research/f0029-continuation-order.md)
applies before issuing either kind of Rust search receipt. A checked cover
or replay cannot authorize an executed action bind while Rust and the IR
evaluator may observe its continuation in different orders.

The [experimental P2 installation](../formal/experimental/p2/README.md)
selects terminal expansion for the pinned handshake on the recording route.
Both parent and child lower the original helper calls. The parent compares
the full executed program and rechecks source and snapshot before release.
The resulting four-row packet uses the existing recording theorem. Normal
execution retains the two binds and remains ineligible for issuance.

### Experimental integrated issuance (#605)

In `formal/experimental/f0029/b3.just`, `b3-install OUT experimental-b0`
builds a separate sealed installation. Run `b3-source-check OUT/install`
with an absolute output path. The default installation retains the /1 and
/2 readers. The experimental installation accepts only /3 and binds the
issuer to the frozen source graph and selected model before search.
The Lean reader repeats the decision on the captured packet. Rust checks
the reply against its preflight, process output and retained observation.

An eligible Boolean record uses `vrai.b0-source/1`. Only a grammar exclusion
can select recording. A budget refusal or failed source proof ends the
attempt. The existing mandatory deadlock replay retains its scope and
`vrai.deadlock/1` label. The order restriction applies to every issuer.
The installed checks compare ordinary execution with the strict result,
including withheld results and repeated invariant requests.

`B0V1Reading` is a downstream statement for review. The source branch
projects only closure and named invariant results. A blocked path has no
B0 summary. Josh Vera's [fresh #577 sign-off](../formal/experimental/b0dep/b0-v1-source/README.md)
covers the integrated statement and alias-aware inventories at `fbe4a8f26`
only. The signature on `cd26ecc94` remains specific to that revision.

### Elaboration

For [#543](https://github.com/vrai-lang/vrai/issues/543), Lean checks a raw
Surface graph and returns evidence indexed by the expressions and environments
it checked. Lowering consumes those decisions directly. In particular, it
must preserve binding and declaration identity, specialization, inferred
types, the order of checks and conversions, including where no conversion
was recorded. This avoids recovering each decision from a final table that
may no longer distinguish the intermediate steps.

For [match alternatives](../formal/experimental/f0/frontend/v11/PATTERNS.md),
the f0 reader checks each name against its exact type in the first
alternative. It puts values from the first matching alternative into that
order before testing the guard. A false guard skips the rest of the
alternatives in that arm ([#856](https://github.com/vrai-lang/vrai/issues/856)).

The verifier is experimental. Ordinary Rust checking and execution keep
their existing paths. Certification is opt-in and uses the pinned Lean
kernel without Mathlib or SMT. Define the source semantics independently of
the producer and the translation. Existing proofs supply semantic requirements,
reusable results and regression tests. Retire a recovery proof only after
all callers and the claim it supports have been accounted for.

The experimental f0 reader checks exhaustiveness as Spock does. When
every row binds or ignores the first field, it continues with the remaining
fields. Expanding every constructor of that field could unfold a closure
that captures another function of its own type indefinitely ([#855](https://github.com/vrai-lang/vrai/issues/855)).

## Finite Rust evidence

The [#585 foundation](research/f0029-rust-consumer.md) verifies two captured
Rust searches of Lost Update. It includes the producer and its dependencies,
the production checker and translation proof, the independent source
semantics and request classifier, and a downstream receipt projection.
The packet checker has no search entry point.

1. Establish production acceptance for the selected graph and settings,
   including both recording modes. Check the complete translation,
   the executed IR and the ordered requests. Keep
   [F0020 lowering validation](F0020-lowering-validation.md) separate.
2. For safety, check the cover and every successor. For a violation, replay
   the retained trace in order and check the reported occurrence, physical
   slot and failure diagnosis. Check the same states against the independent
   source semantics.
3. Require the kernel proof on the quoted packet before projecting a
   receipt. The caller still owns custody of the invocation and byte strings.
   A proof about an independently proposed witness cannot establish which
   trace an engine actually returned.

The two closed proofs cover a three-state safety certificate and a
five-state replay. They confer no general every-size, liveness or
effect-handler guarantee. The [reproduction gate](research/f0029-rust-consumer.md#reproduction)
checks the statements, axioms, import boundaries and rejection cases from
one checkout. It has no authority to issue a live certificate.

The [experimental installation](research/f0029-rust-capture.md) also
checks the fixed three-manager transaction model. For a closure,
[#553](research/f0029-tcommit-scaling.md) splits the IR and source
scans into kernel proofs over the same packet. Every chunk uses the
whole cover for membership. The final proof covers all remaining rows,
even when the schedule is empty. The issuance theorem, replay checks
and trusted quotation and rendering boundaries stay the same.

The [experimental deadlock checks](research/f0029-rust-evidence.md)
extend the same endpoint to a four-state handshake closure and a
three-state mandatory failure. Enabled policy must agree across the
source, invocation binding, production translation and executed IR.
A successful empty successor list witnesses blocking. A failed expansion
is a fault. A checked mandatory violation refutes only the deadlock check.
These two graph-pinned fixtures confer no broader coverage.

## Scope of every-N certification

The [#576 decision](https://github.com/vrai-lang/vrai/issues/576#issuecomment-7890934860)
recognizes the every-N generator as a demonstrated production-backed
capability within its [documented grammar](https://github.com/vrai-lang/vrai/issues/576#issuecomment-7890058410).
In [round two](https://github.com/vrai-lang/vrai/issues/576#issuecomment-7890749676),
the installed driver automatically certified two independently authored
protocols on the first attempt. For every positive population size, it
established invariant preservation, fault freedom, deadlock freedom and
production correspondence. Both mutants produced the predicted counterexamples.

The procedural disclosures in the round-two report apply. Both protocols
added obligations within [familiar protocol classes](https://github.com/vrai-lang/vrai/issues/576#issuecomment-7890782058).
The [round-one failure](https://github.com/vrai-lang/vrai/issues/576#issuecomment-7885904253)
stands. The generator could not prove deadlock freedom for the safe input.

The public feature remains experimental pending full-corpus CI, human
sign-off on the [statement audit](https://github.com/vrai-lang/vrai/issues/577)
and integration. The priorities now are broader coverage and lower
certification cost.

## Temporal certification

Vrai's temporal semantics remains the specification.
The [consolidation plan](https://github.com/vrai-lang/vrai/issues/599)
makes Lasso the canonical Lean temporal certification backend and keeps
Rust `spock check` as the fast checker. Automatic routing awaits acceptance
of the finite-model adapter and agreement checks.

Before retiring the seven-shape restriction or removing redundant algorithms
from `Props.lean`, require all four checks.

1. **Semantic correspondence.** Prove both Lean checkers establish the same
   property over the same model and reachable states, with identical fairness
   and stuttering semantics. Certified acceptance must rule out certified
   refutation.
2. **Corpus parity.** Compare Rust, `Props.lean` and Lasso on shared cases.
   Account for coverage differences and distinguish violations, evaluation
   errors and unsupported formulas. Testing alone cannot prove Rust correctness.
3. **Performance.** Measure compilation and kernel checking on the corpus.
   Keep specialized optimizations only where measurements justify them.
4. **Downstream migration.** Migrate `Surface/Verify.lean`, `Ledger.lean`
   and `FxLive.lean` before deleting the code they use.

## Conditions for graduation

Users supply models, properties and any necessary strengthening in the
inductive list. Vrai owns strategy selection and generates the initialization,
preservation, safety, required progress and fault-freedom obligations in its
fragment. A failed induction never establishes a violation. General invariant
inference, automatic strengthening and proof-search completeness are out of scope.

A capability needs an installed driver, automatic selection respecting
intent and budgets, independent examples requiring no model-specific Lean,
measured corpus benefit and sound failure handling. A refusal or resource
stop withholds the dependent claim.

Keep the [F0028 completeness and preservation objectives](F0028-translation-completeness-plan.md).
Prove success for every in-scope plain input and independently classify
the first obstruction for other plain successes. Prove agreement in both
directions, including faults, order and indexed requests. A missing proof
does not narrow the source language. Production replacement also requires
specialization independence ([#551](https://github.com/vrai-lang/vrai/issues/551)),
compatibility evidence for every reviewed claim and human review under
[REVIEW.md](../REVIEW.md). This foundation changes no reviewed statement
or default certification policy.

The experimental [SI-05 audit](../formal/experimental/independence/README.md)
checks selector specializations from the production parser graph and
replays the independent submission with `just experimental-si05`. It
distinguishes rejection, unsupported syntax, budget exhaustion and
disagreement. The observation theorem still requires a common environment
and enclosing model constructor. Agreement across source edits that change
that context and universal completeness remain open.

## Shortcuts

Deliberately deferred work. Each has an open issue labeled `shortcut`.

- [#657](https://github.com/vrai-lang/vrai/issues/657): the second v1.1 linker repeats most of the pinned module walk, so the two can drift apart.
