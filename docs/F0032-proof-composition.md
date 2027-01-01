# F0032. Composing proofs across Spock features

Status: Accepted 2026-12-31. This records the design and exit policy for the experimental checker. Implementation and release checks remain.

**Decision.** Prove once how to assemble independent answers in source order. Prove separately that the questions survived resolution and that each answer follows from evidence checked for this request. Keep separate searches wherever that is simpler. A new independent duty should need one local proof and no edits to earlier proofs or the composition theorem.

“Each decided entry answers its own question on this fixed model at the scope shown.” Keep the F0031 trust notice alongside this sentence.

**What varies | What is proved | Who supplies the invariant**

Supported questions, their order, repetitions, runs and evidence on a fixed instance | each decided entry answers its own question on this fixed model at the scope shown | the author supplies the properties, invariants and any rankings. Parameters, population, topology and data shapes stay fixed. A family proof names its varying parameter and domain separately.

Suppose a model inherits an invariant, repeats a step rule and enables deadlock checking. A counterexample settles the reported step occurrence. A report can contain only correct answers and still mislead the user if the inherited invariant disappeared before checking. Proving the answers match a list supplied by the search would miss that mistake.

## One theorem, three obligations

Reuse the [plain checker](../formal/experimental/f0/frontend/compiled/source/CheckBytes.lean) and the existing per-kind results, including [DutyJoin](../formal/experimental/f0/frontend/compiled/duty_join/DutyJoin.lean). The target theorem starts at the actual acceptance function. For any request and proposal it accepts, resolution succeeded, the combination is supported, at least one interpretation exists, and for **every** such interpretation the following hold.

1. **Inventory.** There is exactly one row per required occurrence, in order, including repeats and enabled defaults (step faults and deadlock). Derive this list before search. Prove agreement with an independent rule over parsed, unflattened declarations, accounting for imports, defining units, bindings, inherited settings, overrides and removals. Two readers calling the same inheritance function can lose the same question.
2. **Evidence.** Thread the same decoded, bounded proposal `p` through acceptance, decomposition, ordered rows and `Row.Checked r p x`. Each pass or failure requires the corresponding evidence from `p` for that occurrence, subject, scope and sign, checked by the responsible checker. Prove this from the actual traversal. Consume entries exactly once in order, allowing shared checked facts. Reject missing, extra, swapped or malformed entries. Require `fromProposal p x.key.kind x.key.site e` for the evidence actually checked. Reusing decided rows against an empty proposal must fail.
3. **Meaning.** A pass establishes the original question. A failure establishes its specified violation. Prove exclusion of opposite answers per occurrence and scope. A translation may preserve passes yet invent failures, so lift or replay negative witnesses separately. Insufficient evidence for a supported question leaves it open with a reason. No other row inherits an answer.

## Common data and delivery

| Record | Required information |
|---|---|
| Request | Reuse `RequestBytes(schemaVersion, requestId, entry, files, graphBytes, model, options, limits)`. Resolve once to the instance, assumptions, fairness, **raw choices per arm with ordered outcomes, multiplicities and applicable weights**, derived raw and admitted moves, and ordered requirements. |
| Requirement | `(key, origin, subject, physicalSlot?, scope)`. Key is kind plus either automatic or written(effective setting position, list index). Origin records the defining file and declaration position for written entries. Subject identifies the resolved question, including arguments. Keep the physical predicate slot separate. |
| Scope | `(domain, omissions[], pending[])`. Domain is plain or filtered(nonempty ordered list of (state or step, setting position, list index, resolved method)). Preserve source order and the language’s state-before-step evaluation rule. Name omitted settings and pending obligations by occurrence and reason. Projection retains its domain. |
| Report | `(schemaVersion, requestId, rows[])`. Each row has the key, physical slot if present, scope and `passed`, `failed(witness)` or `open(reason)`. Retain build identity in the existing release record. |

One route owns the request. Search proposes evidence only. Refuse unsupported combinations up front. Never retry at a weaker scope. Reserve final validation work first, debit shared work once and divide the remaining search and evidence-check budget deterministically among remaining occurrences in order, carrying unused capacity forward. Keep one overall time, space and work limit across searches and replay. If final validation cannot finish, publish no verdict.

Derive `all_decided` from an exact nonempty inventory with no open or pending duty. Scope records what was included. A filtered request can be entirely decided. A request with nothing omitted can still have open checks.

### Installed exit policy

| Validated result | Exit | What the command reports |
|---|---:|---|
| Every required check passed | 0 | Success with `all_decided = true`. |
| At least one checked failure | 1 | Violation. Print any open checks and their reasons. If any remain, set `all_decided = false` and mark the request incomplete. |
| No checked failure and one or more checks open, or a valid refusal | 15 | Refusal with reasons. Preserve any checked rows as diagnostics. Emit no verdict field or coverage record. |

Keep F0031 usage, source and transport errors separate. Derive text, JSON, exit and ledger from the same private validated value. Include `all_decided` in the F0031 coverage record. Test failure plus open and pass plus open through both text and JSON.

Compare ordinary Spock’s typed outcome and `unchecked` list. Use `--ignore-expect` for its raw result and compare meanings across commands, since the exit numbers differ.

Only complete, unprojected requests qualify for whole-request coverage, whether passing or failing, with `full_constrained` separate from `full`. Show working language features in both directions separately. Keep [F0031](F0031-proof-integrity.md) release and eligibility limits, including its initial safety-only scope. This decision changes no published counts.

Preserve [F0030](F0030-proof-direction.md) outcomes explicitly. Stateless assumptions have their own statement. Stateful assumption failures stay open. `empty_init` requires zero generated candidates before filtering and its own proof. All-excluded starts stay open. A checked `refuted-at-excluded-successor` (exit 1) disproves constrained safety without claiming an admitted violating trace. Keep each old route until its distinct result is representable. Apply `GradeStatementV11` only after proof and audit at original scope, with the required first-error checks and independent ordinary agreement including name. Unchecked duties earn no grade. Keep the bare empty-init exception at 15. Expectations supply no evidence and grades change no exit or count.

## Where reuse ends

List induction handles permutations of independent answers. For `m` interacting features, up to `2^m` subsets may still need joint arguments. Separate rows may use different schedulers. Conditions on one witness must hold on **that same run**, through its closing edge. Refuse unsupported interactions, including mixed property lists beyond the existing per-family readers. A new claim for these, filtered branching, filtered past, filtered probability or a new reduction needs critique and Josh’s approval.

- **Steps and time.** Keep the existing clean-step premise for temporal refutation. Step rules never filter behaviors. From 0 the only change is to 2, then the run stutters. TLC checked separately that the rule forbidding the step into 2 and “infinitely often outside 2” both fail. Together TLC and ordinary Spock reported the step first. Ordinary Spock left liveness unchecked and exited 15 under default expectation grading. The same single case maps to 13 under `--ignore-expect` (step property violated). The compiled report must give step failed, temporal open, exit 1. Every temporal counterexample here breaks the rule. A separate clean witness could settle that row. Proving the formula false independently on a run that breaks the step rule is a separate proposal. It and any conditional verdict each require a new proof, critique and approval.
- **Filters and fairness.** Deadlock uses raw moves with terminal exceptions. Check raw enabledness, admitted steps, boundary diagnostics, stuttering and fairness on the same loop. At a hub with returning exits a,b,c, admit a,b, permit b,c by the rule and require strong fairness for a,c. Each pair allows a counterexample to eventually staying away that meets the two selected conditions. All three together allow none. Adding b to the fair action restores the b loop. Use this as a control before enabling that combination.
- **Covers.** Some state or step failures need only a reachable prefix. Branch and probability refutations need a safe closed cover. With deadlock disabled a safe singleton without moves stutters. Align the bounded model with that rule. Keep v8 edge and branch evidence distinct in both directions (`edge_trace` and `branch_closed`), reject crossed tags and give ambiguous legacy labels no extra credit.
- **Choice.** Every probability cache retains arm grouping and weights. Give each outcome probability ½. Compare choices `[s,g] [t,h]` with `[s,t] [g,h]` at `s`, with `t` returning to `s` and goals `g,h`. Only the first grouping guarantees almost-sure arrival under every scheduler. Reject swapped proofs. Flattening loses the scheduler's choices.
- **Other interactions.** Views and symmetry need preservation and witness lifting. Refinement must bind both systems and applicable fairness. Past and deadline checks must carry history and bounds around loops. Reuse only facts whose meaning survives these changes.

## First experiment and migration

1. **Test reuse first.** Extend the bounded Spock model of report composition with one focused slice crossing false or misbound proposals, filters and automatic checks. Catch deadlock computed after filtering and a temporal failure on a forbidden step. Review before implementation. Then combine existing `readS` step and plain `readT` temporal duties with safety and defaults on the resolved input. Try both passing, a clean temporal failure, a step failure with temporal open, and separate valid witnesses. Swap evidence, reorder and repeat occurrences. Compare with separate checks under equal limits. If the second kind forces changes to the first proof or list theorem, revise the interface before expanding.
2. **Before migration**, prove the inventory obligation. Drop an inherited duty before resolution and again during reporting. Replace a same-position subject, change an override and omit a default. Each must fail. Keep source parsing, export and decoding assumptions explicit. A source-byte checker is separate work.
3. **Replace routes by parity.** Shadow versions 1/2/4/5, then 3/6/8/10, 7/9 and 11. Retire each only after matching scope, decisions, witnesses, refusals and limits or documenting an approved change. Exercise the installed command on independent examples and counterexamples. Keep one policy with only source and imports, without model-specific hints or tuning. Compare first and last answer time, peak memory and proof changes. Keep separate searches if sharing loses. Audit the concrete acceptance and soundness roots through inventory, proposal traversal, composition and each enabled checker in F0031's single clean build.

[F0019](F0019-surface-semantics.md), [F0020](F0020-lowering-validation.md), [F0028](F0028-translation-completeness-plan.md) and [F0029](F0029-evidence-producing-elaboration.md) keep their existing results and premises. F0031's trusted translation, compiled execution and delivery remain. The kernel checks general proofs at release. Differential tests cannot prove source correspondence. Every-size claims require separate quantified proofs.

## Lessons from prior work

- [Modular Monadic Meta-Theory](https://skeuchel.org/files/papers/2013-icfp-modular-monadic-metatheory.pdf) separates local proofs from laws about effects. Adopt that separation for observations, without committing to a new framework.
- [Viper to Boogie](https://arxiv.org/abs/2404.03614) illustrates one-way transfer of correctness. Vrai also owes a separate argument for negative answers.
- [CAVA](https://www21.in.tum.de/~nipkow/pubs/cav13.pdf) and [fixed-point certificates](https://arxiv.org/abs/2501.11467) motivate keeping verified search and separate certificate checking available. Vrai should make shared exploration optional.
