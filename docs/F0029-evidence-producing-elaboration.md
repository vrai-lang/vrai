# F0029. Evidence-producing elaboration and compositional verification

## Decision

The [#608 continuation-order restriction](research/f0029-continuation-order.md)
applies before issuing either kind of Rust search receipt. A checked cover
or replay cannot authorize an executed action bind while Rust and the IR
evaluator may observe its continuation in different orders.

For [#543](https://github.com/vrai-lang/vrai/issues/543), Lean checks a raw
Surface graph and returns evidence indexed by the expressions and environments
it checked. Lowering consumes those decisions directly. In particular, it
must preserve binding and declaration identity, specialization, inferred
types, the order of checks and conversions, including where no conversion
was recorded. This avoids recovering each decision from a final table that
may no longer distinguish the intermediate steps.

The verifier is experimental. Ordinary Rust checking and execution keep
their existing paths. Certification is opt-in and uses the pinned Lean
kernel without Mathlib or SMT. Define the source semantics independently of
the producer and the translation. Existing proofs supply semantic requirements,
reusable results and regression tests. Retire a recovery proof only after
all callers and the claim it supports have been accounted for.

## Experimental Boolean records

The [B0 contract](research/f0029-b0.md) fixes the source language, operational
observations, bounds and first refusals for #543.
[`produce_complete_of_source`](../formal/experimental/f0029/B0Evidence.lean)
proves that every reading satisfying `SpecB0` and `Within language` yields a
checked result from `Machine.produce`. It requires no ordinary checker result.
`OriginAgreement` identifies the fields, frame, packed actions and method
bodies. `RequestAgreement` retains every written reference in order, including
duplicates, and identifies its resolved Boolean term at the same physical slot.

The proof follows the source structure. [Field positions](../formal/experimental/f0029/B0Projection.lean)
select typed paths through the packed state, including the singleton case.
[Expression resolution](../formal/experimental/f0029/B0Resolve.lean) takes
its expected type from the enclosing context or the sibling operand.
[Assignments](../formal/experimental/f0029/B0Assignments.lean) read a shared
receiver and pack in field declaration order. The [method traversal](../formal/experimental/f0029/B0Schedule.lean)
works for any prefix of resolved methods and checks unrequested bodies too.
[Input resolution](../formal/experimental/f0029/B0Input.lean) connects those
passes to the existing resolver for all six top-level orders.

The order discrepancy recorded at the contract freeze is resolved.
The [finite classifier](../formal/experimental/scope/ScopeClassify.lean)
checks the three independent declarations at phase zero in source order
when the unit consists of one nonempty Boolean record, its matching plain
monomorphic implementation and one model. This rule concerns declaration
shape. Other site tests still apply. [`declaration_pass`](../formal/experimental/f0029/B0Order.lean)
covers all B0 declaration sites. The experimental `b0-contract` recipe in
[b3.just](../formal/experimental/f0029/b3.just) now checks 61 modules.
Its [controls](../formal/experimental/f0029/B0EvidenceControls.lean) check
engine-linked binding on the original and reversed orders and rejection of
a duplicate implementation and an invalid member.

Given ordinary acceptance, [the checker proof](../formal/experimental/f0029/B0Tables.lean)
reduces both recording modes to the body pass with the declaration tables
installed. The proof derives reserved type and integer spelling restrictions
from ordinary acceptance. It imposes no additional length limit on owner
names. [The index proof](../formal/experimental/f0029/B0Bindings.lean) identifies
the original declaration of each request by name and span in those tables.

[`body_pass` and `observed`](../formal/experimental/f0029/B0BodyPass.lean)
derive successful recording and the types the translator needs at record
literals and receivers. The [checker](../formal/experimental/f0029/B0BodyExpr.lean)
can flatten left-nested conjunctions and skip intermediate nodes. The
[method loop](../formal/experimental/f0029/B0BodyLoop.lean) preserves these
lookups in both the ordinary and synthetic tables across every later body.

[`Reads.translate`](../formal/experimental/f0029/B0TrBool.lean) covers both
operand contexts and every Boolean field position. The [record proof](../formal/experimental/f0029/B0TrWrites.lean)
evaluates all assignments against the same input state and assembles their
values in declaration order. [`production`](../formal/experimental/f0029/B0Local.lean)
combines these proofs with [assembly](../formal/experimental/f0029/B0Assembly.lean)
and [retention](../formal/experimental/f0029/B0Retention.lean). Ordinary
acceptance, `SpecB0` and `Within language` suffice for `Tr.accept`, exact
request identity and agreement of the translated model with the independent
initial state, transition and ordered observations.

### Language guarantee

[`language_guarantee`](../formal/experimental/f0029/B0Complete.lean) proves
`LanguageGuarantee elaborate` with no remaining proof premises. For each
ordinarily accepted graph and selection, every bounded B0 reading yields a
successful answer with the evidence in [`Built`](../formal/experimental/f0029/B0Guarantee.lean).
Every successful answer has such a reading. Outside eligibility the
[elaborator](../formal/experimental/f0029/B0Elaborate.lean) returns the
unique first exclusion from the frozen catalog.

The [core proof](../formal/experimental/f0029/B0Core.lean) shows that
initialization produces exactly one encoded state without a fault, which
discharges `Finite.ready`. It also proves simultaneous transitions and
ordered observations on every encoded Boolean state. The [source frame
proof](../formal/experimental/f0029/B0SemFrame.lean) checks every method
and identifies each requested body by name and span. [Source evaluation](../formal/experimental/f0029/B0SemWrites.lean)
uses one receiver for all assignments, then assembles the named record in
declaration order. Both core readiness and [source agreement](../formal/experimental/f0029/B0Complete.lean)
follow from the independent specification and bounds alone.

The [safety proof](../formal/experimental/f0029/B0Safety.lean) characterizes
all three reachable sets by the same deterministic sequence. Core `Safe`
and translated `SafeC` are each equivalent to `SourceSem.Safe`.

### Experimental B0 packet proof

The [B0 provider](../formal/experimental/f0029/RustB0Established.lean) uses
the ordinary sweep and the installed classifier on the row theorem's packet.
`productionB0` applies `language_guarantee.complete`. A proof-producing
reduction of the recorded sweep and translation identifies the proposed
model and checks `align` against the admitted binding and produced core.
Determinism identifies these results with the theorem's witnesses.
`Components.establish` consumes the resulting production and row proofs.
The [installed verifier](research/f0029-rust-consumer.md#installed-proof-selection)
checks the packet again at `Run.verified`.

The theorem covers language elaboration under ordinary acceptance. Issuance
also needs a captured search, the installed depth bound, verified lowering,
valid row evidence and successful compilation of the packet proof within
the available resources. The [two swap cases](research/f0029-rust-capture.md)
exercise this connection. They leave independent challenge testing open.

### Proposed source receipt for B0

The experimental [source statement](../formal/experimental/f0029/B0V1Statement.lean)
for #605 is `V1.Certifies tag graph invocation requests result receipt`.
It fixes `vrai.b0-source/1`, ordinary acceptance, installed B0 eligibility
and the engine-linked source binding. Each ordered request keeps its name,
occurrence, position and declaration site. The binding retains the written
site and physical slot. Both verdicts retain the accepted source receipt.
`Certifies.agrees` equates the independently loaded frame's complete slot
sequence and deadlock policy with the binding. This also covers a closure
in which swapping two true predicates would leave safety unchanged.
A closure proves source safety and identifies the
nonempty checked rows. A violation proves a chronological replay, the
reported failure under engine priority, its exact occurrence and slot,
and failure of source safety.

[Structural translation](../formal/experimental/f0029/B0V1Translation.lean)
derives a typed core and request agreement. The
[packet proof](../formal/experimental/f0029/B0V1Packet.lean) supplies that
core to the lowering check and validates the executed rows against it.
It projects those same rows into the source receipt. The
[differential theorem](../formal/experimental/f0029/B0V1Differential.lean)
compares the two source verdicts with the production reading downstream.

The private [source provider](../formal/experimental/f0029/B0V1Kernel.lean)
supplies `V1.CheckedPacket V1.contract` to the same
[`Run.verified` theorem](../formal/experimental/f0029/RustSearchVerify.lean)
as the production providers. Its conclusion includes both `V1.Attached`
and [continuation eligibility](research/f0029-continuation-order.md) on
the actual program. Each provider fixes its conclusion through scoped
notation. The production conclusion still elaborates to `Established`.
The gate reads the packet again and checks equality of the entire
packet and result in the kernel. A failed source proof cannot retry
another provider. No provider selects a contract from a claimed verdict.

Both paths import the same transport and quotation definitions, the same
[lowering inputs](../formal/experimental/f0029/RustSearchInputs.lean) and
[row validator](../formal/experimental/f0029/RustSearchValidation.lean).
The private source proof uses the structural model. The installed proof
continues to establish production checker and translation premises.

The experimental `b0-v1-stage` recipe in [b3.just](../formal/experimental/f0029/b3.just)
stages one retained Rust packet for guarded checks. The
[diagnostic](../formal/experimental/f0029/B0V1Probe.lean) walks compiled
types, bodies and proofs. It separately checks compiled import closures.
Both checks reject `Pipeline.Surface.Tr` and `Pipeline.Surface.Verify`
on the source theorems, the actual gate and its downstream verdict.
The `b0-v1-substitutions` and `b0-v1-rejections` recipes stage substitutions
against both completed proofs and check the guarded gate logs. They cover
the six legacy packet corruptions, nested continuations and fresh nonces.
A [test input](../formal/experimental/f0029/B0V1CopyControl.lean)
copies a renamed definition without that import. A separate exact-body
comparison detects this control and makes no claim about arbitrary rewrites.

The isolated installation uses [source classification](../formal/experimental/f0029/B0V1Route.lean)
once. A grammar exclusion selects `vrai.recording/1`. For a file with one
record, one implementation and one model, the [recording proof](../formal/experimental/f0029/RustRecordingEstablished.lean)
checks the exclusion, handle discipline, ordinary acceptance and the full
production contract. The old B0 proof remains available to the differential
check. Resource exhaustion ends selection. A failed proof ends issuance.
The default installation has not switched.

The [unsigned statement packet](research/f0029-b0-review.md) describes the
new audit subjects and the paired comparison. Activation requires independent
review, a new #577 audit, Josh's signature, clean host acceptance and the
remaining #605 evidence.

### Ordinary checker completeness

The stronger `OrdinaryComplete` question belongs to
[F0028](F0028-translation-completeness-plan.md). In executable checks on
the exported swap fixture, renaming the record and all its uses gave three
counterexamples. Each passed B0 classification under the language bounds.

| Record name | Ordinary checker outcome |
|---|---|
| `Temporal` | Reserved as a built-in type |
| `Fairness` | Reserved as a built-in type |
| `u16` | The return type of `exchange` denotes an integer, so the action lacks a state result |

All three fail the ordinary acceptance premise of `LanguageGuarantee`.
The frozen exclusion catalog and its refusal priority remain unchanged.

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

The experimental Boolean-record work starts with a check on evidence
size. A self-loop can have a one-state cover, and an invariant can fail
in the initial state. The installed kernel challenges every capture
with empty evidence. Deleting a particular row is a separate fixture
test because that row must exist and be indispensable. The
[singleton cases](research/f0029-rust-capture.md) reuse the Lost Update
proof plan. They test the consumer independently of the
structural elaboration theorem.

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
