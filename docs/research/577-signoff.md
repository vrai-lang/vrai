# #577 statement audit: sign-off packet (draft)

Status: draft from the audit lane, for an independent review against the intended
mathematical claims and then Josh's sign-off. Nothing here is signed.

Revisions audited:

- audit tree `claude/577-audit-2` (this branch)
- M8.2 production families: detached build of `60f366d42`
  (`just experimental-production-check`), the three endpoint modules `production.py`
  selects: `ProductionEndpoints`, `TcommitEndpoints`, `BoundedEndpoints`
- SI-05: detached build of `26314a8c1` (the `codex/f0029-land` state integrated into
  PR 589): the original `SpecializationAudit` inventory plus
  `SpecializationDiscoveryGate`'s `Discovery.independence`

Run it with `just experimental-statement-audit-external runner m82 si05 si05build out`
from `formal/experimental/f0029`.

## What is checked mechanically, and what you are asked to accept

For every endpoint the audit checks, in Lean:

1. The endpoint's statement is `Expr.eqv` to a hand-written reference in
   `statement_expected/` (`m82.lean`, `m82_<family>.lean`, `si05.lean`). The
   references are written apart from the endpoints, but **they are the claim**: sign
   them.
2. Every finding the statement walker reports has a ledger row in
   `StatementAuditLedger.lean` with the same kind, key and digest, and no row is
   stale. Findings are: hypotheses, guarantee-side conditionals and splits, and
   **obligations**. An obligation is a leaf of the guarantee that the walk does
   not open further, such as an equation or `True`, wherever it sits: a conjunct,
   a disjunct, an implication's conclusion, a quantified or existential body, or a
   constructor or structure field. Every implication antecedent (`if`) and every
   term the walk cannot open (`stuck`, such as recursion on a variable) is also an
   obligation, beside its conditional. Its key is its occurrence and head
   (`⊢>…Established∃|…Evidence.closure#7∀→ Membership.mem`). Its digest has two
   parts: the term's own hash, not mixed with the closure digest, then the hash
   of the closure of every definition the term mentions. A change to the body of
   `SourceSem.checkSafe` therefore moves the digest of `closure#13`, though the
   leaf's term and print stay the same. Each endpoint also has one `⊢ definitions`
   obligation: the closure digest of its whole statement, which covers the
   hypotheses, binder fields and conditionals whose digests are classified by key.
   Obligations replace the CP13 premises, which covered constructor fields only
   and were deduplicated by field.
3. Every obligation row must also be pinned in the reviewed table
   `statement_expected/obligations.tsv`, by case, endpoint, key and digest, with
   the SHA-256 of its whole printed term (implicit arguments and universes
   included, nothing elided) and its elided print. Regenerating the ledger
   (`--ledger`) refuses any obligation the table does not pin: a new key, a moved
   digest, a changed print under the same key, or a pinned row no longer stated.
   Only `just experimental-statement-obligations` rewrites the table, and it
   prints each change. **Sign the table's diff.** Every strict audit compares the
   run's own obligations, digests and both prints, with the table, and requires
   the ledger's obligation rows to equal the table's. A change to a pinned leaf,
   or to a definition it mentions, is then refused, or shown by name before and
   after. The SHA-256 of the whole print also covers a deliberate collision of
   the 32-bit term hash, except where two different terms print the same.
   What a pin cannot do is listed in residual gap 1.
4. Opaque, axiom, extern and `implemented_by` code is searched in the
   field-precise form of the statement. In that form predicate definitions are
   unfolded, and each projection of a constructed value is reduced to the field it
   reads. **Each unfolding is one plain delta step (CP13):** the definition's own
   value, instantiated and applied to its arguments. Meta's `unfoldDefinition?`
   is not used, because its smart unfolding reduces matchers and recursors and
   so evaluates constants, such as a matcher's discriminant, without leaving
   them in the form. A matcher, `brecOn` or `ite` and all their arguments now
   stay in the form and are walked. The form is used only if the kernel accepts
   it: `Kernel.check` type-checks it, and `Kernel.isDefEq` confirms it equals
   the statement. Past the unfolding budget (4096 predicate unfoldings) the
   statement itself is searched; plain delta is definitionally exact, so the
   kernel check (`formAgrees`, tested directly on an equal, an unequal and
   an ill-typed form) is a second line. By design the search does not reach
   constants the form discards: projecting a constructed value keeps only the
   field read and drops the constructor's other fields, and beta reduction
   drops arguments a function does not use. Compiled code in those positions
   cannot change what the statement says; it stays pinned by the
   `⊢ definitions` row, which hashes the statement's whole closure. Which binders are predicates is still decided by Meta here
   (`forallTelescopeReducing`); a wrong decision can change only the form, which
   the kernel then checks. Every head the reduction consumed (unfolded predicates,
   projections, constructed values such as a structure-literal function) is
   searched itself, so its compiled replacement is reported. Opaque code that the
   kernel-checked form no longer reaches, even transitively, cannot change what
   the statement says. It can still change what compiled code computes, but only
   through a constant the search reports. The conclusion walk opens a definition
   only where the kernel agrees with Meta's reduct. Elsewhere it reports an
   `unchecked reduction` stuck finding. Whether a hypothesis or field is a
   proposition is confirmed by the kernel, and the audit stops where the kernel
   and Meta disagree. A premise is vacuous if either Meta or the kernel reduces it
   to `False`, or its decision to `false`.
5. The closure digest mixed into every non-obligation row covers each
   constant's compiled replacement as well as its type and value.
6. The statement stays inside the policy (`StatementAllowlist.lean`):
   - Constants are admitted by walking the meaning of the policy's entries, within
     its modules. That walk follows definition values, constructors, mutual
     families, structure fields and recursor rules.
   - **Field-precise admission (CP9, proposed).** The endpoint walk starts from
     the kernel-checked field-precise form of item 4, not the statement, so a
     field of a constructed value the statement never reads is not reached.
     Where the kernel refuses the form, the walk starts from the statement and
     nothing counts as consumed. Each head the reduction consumed (an unfolded
     predicate, a projection, a constructed value) must be core, admitted by
     the entries, a subject's, or listed in the policy's `consumed` list, whose
     names are admitted as heads only: their own meaning is not walked. Every
     `consumed` name must be used, and withholding one is a policy mutant.
     Dependencies are unchanged: the digests and the `⊢ definitions` row still
     hash the closure of the statement itself, so a change to any part of a
     consumed definition, read or not, moves them. Consumed heads are still
     searched for compiled replacements. Lean controls: a statement that reads one
     field of a constructed value whose other field reaches `Pipeline.Exact`
     passes the `Safe` policy; the read field widened to `Pipeline.Exact` is
     refused; the same value outside a subject is refused as an unadmitted
     consumed head; an unused `consumed` name is refused and its mutant
     accepted; a compiled replacement of a consumed head is reported; a form
     the kernel refuses consumes nothing; a listed consumed name that the
     reduced statement still mentions is refused; a core head needs no
     policy; and a read field swapped for another admitted definition passes
     the allowlist while `⊢ definitions` moves. Single mutants of the rule
     (the precise roots replaced by the statement's, the kernel check skipped,
     consumed heads admitted freely, consumed names admitted in the walk,
     core heads refused, consumed mutants not run, opaque search without
     consumed heads, the closure taken over the reduced form without the
     endpoint) each turn a control red.
   - The request's own generated modules are subjects: followed, never admitted.
7. The policy is minimal for its cases, and adding a loaded module is rejected.
   Every policy mutant that withholds one listed module, entry or consumed
   name is run, and
   (new at CP15) each must fail for some case using the policy.
8. Each detached build's own audit list is non-empty and equals the reviewed
   endpoints, apart from the listed extras.

You are asked to accept:

- **(a)** the reference statements;
- **(b)** the obligation table, `statement_expected/obligations.tsv`, and every
  later diff to it. The audit guarantees that a changed obligation appears in
  that diff. It does not judge whether the change weakens the claim: a reviewer
  must read each changed row (residual gap 1);
- **(c)** each `.semantic` and `.domain` discharge below, which is prose;
- **(d)** the policies.

The policies' entries and modules were **derived from the implementation**. First
the walk's frontier, then the smallest entry set the audit accepts. **An
implementation-derived allowlist is a starting inventory, not its own
justification.** Each module group below needs a reason from the intended claim,
and a reviewer should challenge every group that the claim does not need.

## Shared M8.2 policy (`m82Entries`, `m82Consumed`, `m82Modules`)

All three families use the same policy. Under the field-precise admission rule
(item 6, proposed at CP9) it has 18 entries, 4 consumed names and 63 modules.
A probe of each family's real endpoints on the detached build found no
allowlist error and no accepted policy mutant: every entry, consumed name and
module is needed by every family, and listing one more module fails. The CP9
inventory runs of all fourteen cases print the same findings as at CP8, and
every `unneeded.txt` is empty. The generated `Audit.lean` of each external
and installed case, rerun with its strict flag on, passes the allowlist and
refuses the extra module. These are inventory and mutation runs under
`/private/tmp/vrai-577-a3/` (`inv9`, `strict9`, `derive`), not acceptance;
Ops runs the strict modes.

Entries (the smallest accepted set):

- `Pipeline.Safe`, `Pipeline.Model.plain`: what `ElabSafe` says of the model.
- `Tr.accept`, `Tr.TFull.meaning`: the model `Frontend.tr`'s `meaning` field
  returns.
- `Machine.Source.index`, `Source.bind`, `Term.eval`, `produce`, `Shape.core`
- `Family.Decl.selectedBehavior`, `source`, `variableAt`, `actorSet`, `arm?`,
  `guarded?`, `invocation?`
- `Driver.views`
- `Tr.Fragment.headers`

Module groups and their justification:

| Group | Modules | Why the claim needs it |
| --- | --- | --- |
| Source language and checker | `Surface.Syntax`, `Pure`, `Effects`, `Check.*`, `Pipeline.Surface.{Ast, Entries, Erase, Front, Handles, Limits, Meaning, Verify}` | `ElabSafe` is a statement about what the checked source means. |
| Typed translator | `Pipeline.Surface.Tr.{Accept, Base, Cx, Expr, FragmentSignatures, Full, Fx, Model, Pattern, Props, Reading}` | `Frontend.tr`'s `meaning` field is `Tr.accept`. `Tr.Reading` holds `Frontend.tr` itself. |
| Model semantics | `Pipeline.{Model, Fx, Temp, Typing}`, `TypedTLA.{Syntax, Actions, Eval, Inductive, Mode, Order, TypingM}` | `Safe` quantifies over `Reachable` states of the elaborated model. Plain action translation reaches `Pipeline.Fx` (the requirement 3 control). |
| Family plan | `Frame`, `Source`, `Raw`, `Producer`, `Provider`, `Callable`, `Specialization`, `DriverInput`, `Model*`, `Family*` | `slotAgreement` states the plan's slot layout over the family declarations. |

Consumed, not entries: `ElabSafe`, `OfElab`, `Tr.Frontend.tr` and
`Frontend.meaning`. The statements unfold the first two and project `meaning`
out of the third. Their meaning is not walked, so the fields they do not read
are not admitted.

### Old and proposed M8.2 policy

The CP8 policy had `ElabSafe` and `Tr.Frontend.tr` as entries. Walking an
entry walks its whole meaning, so every field of the `Frontend.tr` structure
literal was admitted and its modules were required, though `ElabSafe` reads
only `meaning`. The proposed policy drops those two entries, lists them and
the two heads between them as consumed, and adds as entries what the reduced
statement reaches through `meaning`: `Pipeline.Safe`, `Pipeline.Model.plain`,
`Tr.accept` and `Tr.TFull.meaning`. All other entries are unchanged.

Twelve modules are removed. For each, the shortest path by which the old
entries reached it (the first constant met in it, then back to the entry),
and the `Frontend.tr` field that path goes through. The field names are
checked against the structure literal in `Tr/Reading.lean`. The proposed
policy reaches none of these modules, and the probe found no error without
them.

| Removed module | First constant reached | Through the field |
| --- | --- | --- |
| `Pipeline.Surface.Hoist` | `Surface.Consts` ← `Tr.trModelSym` | `symModel` |
| `Pipeline.Surface.Tr.Sym` | `Tr.trModelSym` | `symModel` |
| `Pipeline.SymModel` | `Pipeline.SymModel` | `symModel` |
| `Pipeline.IR.RefineSymVerify` | `Pipeline.IR.SymRefine` | `symRefined` |
| `Pipeline.Surface.Tr.Refine` | `Tr.TRefined` | `refined` |
| `Pipeline.Surface.Tr.FxRefine` | `Tr.TFxRefined` | `fxRefined` |
| `Pipeline.Surface.Tr.IRDiff` | `Tr.reading` ← `Tr.trReading` | `reading` |
| `Pipeline.Surface.Diff` | `Surface.splitV` ← `Tr.Reading.ofTrFx` ← `Tr.trReading` | `reading` |
| `Pipeline.FxModel` | `Pipeline.FxModel` ← `Tr.trFx` | `fxMeaning` |
| `Pipeline.FxTyping` | `Pipeline.OpTys` ← `Tr.trFx` | `fxMeaning` |
| `Pipeline.FxLink` | `Pipeline.Ops.hidden` ← `Tr.trFx` | `fxMeaning` |
| `Pipeline.FreeVars` | `Pipeline.freeA` ← `Ops.okB` ← `FxModel.wfB` ← `Tr.checkSubstitution` ← `Tr.trFx` | `fxMeaning` |

Three of them had a second route that does not pass through `Frontend.tr`.
`ElabSafe` takes a `fe : Frontend`, and walking an entry walks the types it
mentions, so the `Frontend` structure and its field types were admitted too:
`Pipeline.SymModel` (the `symModel` field's type), `Pipeline.IR.RefineSymVerify`
(`IR.SymRefine`, the `symRefined` field's type) and `Pipeline.FxModel` (through
`FxMeaning`). A rerun of the path probe with `Frontend.tr` withheld from the
old entries shows exactly these three, all from `ElabSafe` through
`Frontend.mk`, and no other. Under the proposed rule `ElabSafe` is consumed, so
its parameter types are not walked, and the reduced statement no longer
mentions `Frontend` once `meaning` is projected out of the literal.

`Pipeline.Fx` was in the old exceptional group but stays: the model semantics
need it without `Frontend.tr`. No module is added.

What a reviewer signs changes with the rule, and less than "consumed" may
suggest. `ElabSafe` and `OfElab` are unfolded, not skipped: their bodies are
the reduced statement, so their logic is the claim, walked by the allowlist
and pinned by the obligation leaf rows (`…ElabSafe∃∧1 Eq` and the rest). What
a consumed name leaves unread is only (i) the fields of a structure value
that the statement does not project, such as `Frontend.tr`'s `symModel`, and
(ii) the types of a predicate's parameters, such as the `Frontend` type of
`ElabSafe`'s `fe`. Those stay pinned by the `⊢ definitions` digest and by the
reach of every leaf that mentions the consumed name, which move when any of
them changes; the policy no longer constrains them. The rule applies to
every policy, not only M8.2: in particular a subject's constructed value is
no longer walked through the fields the statement does not read. No other
policy changed.

The weakening examples below ran before CP9, against the CP4 tool and the old
policy, on the detached builds under `/private/tmp/vrai-577-a2/extmut/`. They
were not rerun under the proposed rule; at CP9 the rule's own mutants and the
policy mutants were rerun instead:

- **`ElabSafe`'s predicate replaced by `M.plain = true ∧ (Safe M ∨ True)`** (mutated
  `Verify.olean`, no statement change). Rejected in all three families by a new
  unclassified `⊢>Pipeline.Surface.ElabSafe Or` conditional and stale `Safe` rows.
  - Replacing `M.plain = true` with `True` in the same predicate changed no key
    at e59668dae. The strict audit rejected it against the committed ledger (12
    digests stale), but a regenerated ledger accepted it with the same keys
    (`/private/tmp/vrai-577-a2/m82mut2inv`). The leaf is now the obligation
    `…ElabSafe∃∧2∧1 Eq`, and regeneration refuses the mutant. See residual gap 1.
- **Disabling the field-precise opaque search.** `opaque Pipeline.Surface.Tr.retype`
  comes back as an unclassified finding in every M8.2 endpoint, and no rule
  discharges it any more.

Still trusted for M8.2:

- that the detached build directory holds the output for `60f366d42`. The audit
  does not check the revision.
- the request-generated family modules (subjects), which are followed but not
  admitted.
- the semantic discharges below.
- the Lean kernel, `lane_lean.py`, and the audit code itself.

### M8.2 publish (`ProductionEndpoints`, model `workers`)

- `checkedExport : ElabSafe (Tr.Frontend.tr raw.1) raw.2`
- `slotAgreement : ∀ n (pos : 0 < n) i v, …`
  - the family's elaboration is `familyFull n`;
  - slot `i` sits at `generatedTm.length + i`;
  - each header invariant agrees with the plan's predicate;
  - the generated predicate is slot 0 when the plan has one.
- `checkedPublish : ∀ n, 0 < n → ElabSafe (Tr.Frontend.tr (graphAt n)) "workers"`

Assumptions:

- `n`, the slot index and the state value are arbitrary (`domain`).
- `0 < n` (`domain`: the family claim covers every positive size).

Discharges:

- `Safe` quantifies over the assumptions, the invariants and the reachable states
  (`semantic`).
- **`NotDead Eq` (exceptional).** The guarantee excludes deadlock only if the
  elaborated model enables its deadlock check, and no publish endpoint states that
  flag. The claim is therefore silent on deadlock unless the flag is on: **a
  weakness to accept or reject**.
- `slotAgreement ⊢ Eq`: the generated-predicate clause applies only when the plan
  has one.

### M8.2 tcommit (`TcommitEndpoints`, model `three_rms`)

- `checkedExport`, `slotAgreement` as above.
- `checkedCommit : ∀ n, 0 < n → ElabSafe (Tr.Frontend.tr (graphAt n)) "three_rms"`
- `checkedManagers : graphAt 3 = raw.1 ∧ raw.2 = "three_rms" ∧ ElabSafe (…raw.1) "three_rms"`
- `commitPolicy : ∀ n pos, ∃ t, Tr.accept (graphAt n) "three_rms" = .ok t ∧ invNames = ["consistent"] ∧ invs = [(goalTm n).e] ∧ deadlock = false ∧ header.deadlock = false`

Discharges:

- **`NotDead Eq` (exceptional).** `commitPolicy` states that the model disables its
  deadlock check, so the claim says nothing about deadlock. This is stated, not
  hidden, but it is a scope limit for sign-off.
- `commitPolicy`'s `Typed.*` conditionals: each listed member is well typed.
- Three typing-rule side conditions (`HasTypeM.var#4`, `sub#6`, `call#6`), now
  obligations of the typing derivation.

### M8.2 bounded publish (`BoundedEndpoints`, model `workers`)

- `checkedExport`, `slotAgreement` as above.
- `checkedBounded : ∀ n, 0 < n → ElabSafe (…graphAt n) "workers"`
- `checkedStamp : ∀ n pos, request.2 = "workers" ∧ … ∧ (familyFull n).inductiveInv = some [stampTest] ∧ (familyFull n).model.M.deadlock = true`
- `stampAnchor : Tr.accept raw.1 "workers" = .ok (familyFull 2) ∧ ElabSafe (…raw.1) "workers"`

Discharges:

- `NotDead Eq`: `checkedStamp` states that the family model enables its deadlock
  check, so here the deadlock clause is meaningful.
- `stampAnchor`'s `Nat.decLt` is reduced by the stock kernel (`kernel`).

## SI-05 (`si05`)

Endpoints:

- `Selector.{source, inferred, originalRecorded, ofReduction, Recorded.stable, heldRecorded, heldObservations, collision, rejectAlias}`
- `Discovery.independence`

Statements are in `statement_expected/si05.lean`.

Entries (smallest accepted set):

- `Batch.code`, `Cases.Family.batch`, `Cases.Family.profiles`
- `Discovery.assess`, `Discovery.schedule`
- `General.Catalog.batch`
- `Selector.{Recorded, aliased, args, mismatch, original, reducePair}`
- `observeCode`

Modules:

- the `Specialization*` and `SpecializationDiscovery*` /
  `SpecializationGeneral*` modules the selector and the discovery gate are defined
  in;
- the shared surface, checker, translator and `TypedTLA` modules;
- **exceptional:** `CallableControls`, `LayoutControls`, `RowControls` and
  `SpecializationControls`. The SI-05 case declarations (`Cases.Family`, `held`,
  `aliased`) are built with `F0029.Raw.Provider.Controls` fixture helpers. Every
  claim about them depends on those helpers. A reviewer should decide whether test
  fixtures belong in a policy for a claim about production assessment.

Assumptions and exceptional discharges:

- Every argument the theorems quantify over is `domain`.
- `ofReduction #2` (the reduction premise) is `construction`: closed by
  `heldRecorded`, which applies `ofReduction`.
- `Recorded.stable #4, #8, #9` are `construction`: closed by `heldObservations`.
- Schedule memberships and subsets are `domain`.
- **`independence #5` (`assess g name n = .ok (.accepted i r)`), exceptional.**
  Discharged as `domain`: independence is claimed only for an assessment the gate
  accepted. No runtime check pins that the production run's assessment was
  accepted. The theorem is conditional on it, and a consumer must establish it.

Weakening example: `p.Present s` changed to `True` inside `Recorded` (mutated
`SpecializationSelector.olean`).

- Rejected in the detached audit (at e59668dae): the CP13 premise rows
  `Profile.Present.source Eq` and `.signature Eq` and the `Present.writes`
  conditional are stale.
- Regenerating the ledger from that inventory also fails, because the
  `Present.writes` rule then matches nothing.
- Evidence is under `/private/tmp/vrai-577-a2/si05mutinv` and
  `/private/tmp/vrai-577-a2/refresh2`.

Still trusted for SI-05:

- that the build directory holds `26314a8c1`;
- the fixture helpers above;
- the prose discharges;
- the kernel instances (`decidable` rows);
- the audit code.

## What the policy, the fingerprints and the trust base each cover (CP13)

**What the policy establishes.** For each endpoint, every constant the
kernel-checked field-precise statement reaches, transitively through
definition values, constructors, structure fields and recursor rules, is
admitted by the entries, is core, or belongs to a request's own generated
module; and every head the reduction consumed is admitted, core, a
subject's, or listed as consumed. The reduction is plain delta, so whatever
selects a branch stays in the form and is walked. It does not establish that
the admitted definitions mean what the claim intends: that is the review of
the entries, consumed names and modules under (d).

**What the definition fingerprints protect.** The `⊢ definitions` row
hashes the closure of the statement itself, not of the reduced form, and
each leaf's reach the closure of the definitions that leaf mentions. Between
them they cover every definition the statement reaches, consumed or not,
including the unread fields of a consumed structure value and the parameter
types of a consumed predicate, with each constant's type, value and compiled
replacement. A change to any of them moves a row, and a moved row makes the
strict run fail and `--ledger` refuse until a reviewer accepts the table
diff. The fingerprints show that something changed; they do not show what
it means (gap 1), and each definition is pinned by a 32-bit hash.

**What remains trusted.**
- The Lean kernel, `lane_lean.py`, and the audit code itself.
- That each detached build holds the output of its recorded revision: only
  the installed checker is verified against a manifest; the M8.2 and SI-05
  builds are not (gap 4).
- That no two different definitions collide in the 32-bit hash the closure
  uses (gap 1).
- The prose discharges (gap 3) and the policies themselves (gap 5).
- The request-generated family modules, which are followed but not admitted.

**Evidence at CP13 (scratch runs under the load gate, not acceptance).**
- Inventories of every fixture, installed and external case at the CP13
  head are byte-identical to CP9, and every `unneeded.txt` is empty. The
  external strict audit (M8.2 three families and SI-05) passes at the head.
- Unread field, on the real M8.2 endpoints: `Frontend.tr`'s `symModel` made
  to depend on `Tr.alphaFairF` (module `Tr.FxAlpha`, in neither policy). The
  allowlist passes for all three families; the CP8 tool refuses it as
  unlisted `Tr.FxAlpha`. The `⊢ definitions` rows (4273 -> 4575 constants)
  and the `ElabSafe` leaf reaches move, so `--ledger` refuses it.
- Consumed field: `Frontend.meaning` made to clear the model's invariants.
  The allowlist passes (the change stays in admitted modules) and the same
  leaf reaches and definitions rows move, so `--ledger` refuses it for
  review.
- Conservative fallback: with the reduction forced to give up, the M8.2
  endpoints are refused (`forbidden Pipeline.Surface.ElabSafe from
  Pipeline.Surface.Verify`), so a failed reduction falls back to the walk of
  the whole statement and fails closed.
- Historical weakenings, all refused by `--ledger` at the head: the
  `checkSafe` body (leaf `Evidence.closure#13 Eq` moves), the cover premise
  to `True` (new `True` leaf, `x ∈ xs` dropped), `plain = true` to `True`,
  `plain = false`, `ElabSafe` to `Safe ∨ True` (unclassified `Or`
  conditional), and the SI-05 `Present` premise to `True` (new `True`
  leaves); the unchanged inputs regenerate. The `checkSafe` premise to `True`
  is refused earlier: the audit's own `RustSearchReceipt` proof needs that
  premise and no longer builds, so its obligation diff is not reached. The
  positivity premise is read as the narrowed `0 < n` domain, which the
  fixture gate's `narrowed domain rejected` case covers.

## Residual gaps (block graduation until closed or accepted)

1. **Leaf obligations had no key outside constructor fields (closed at CP4,
   pending Ops acceptance).** At e59668dae, both weakenings below **succeeded
   after a ledger regeneration**. The keys were unchanged and only digests moved.
   Only the previously committed ledger rejected them.
   - An implication's consequent weakened to `True`: Rust `Evidence.closure#7`,
     `x ∈ xs` changed to `True`, regenerated with 109 digests moved
     (`/private/tmp/vrai-577-a2/refresh4`).
   - A conjunct of a predicate definition: `M.plain = true` in `ElabSafe` changed
     to `True`, regenerated with 12 digests moved.

   Every leaf is now an obligation with an occurrence key and its own digest,
   pinned by the reviewed table (items 2 and 3): 3608 rows over the 14 cases.
   Regenerating from mutant inventories (mutation runs, not acceptance, under
   `/private/tmp/vrai-577-a3/mut/`) is refused for:
   - `closure#7`: `new …closure#7∀→ True`, `dropped …closure#7∀→ Membership.mem`;
   - `M.plain = true` to `True`: `new …ElabSafe∃∧2∧1 True` in every M8.2 endpoint;
   - the same-head mutant `M.plain = false`: `moved …ElabSafe∃∧2∧1 Eq
     6f0205ef -> 4aec9992`, under an unchanged key.

   The unchanged inventories regenerate. The e59668dae tool regenerates its
   ledger from the same `M.plain = false` inventory: exit 0, 46 rows moved, no key
   changed. Lean controls cover the same shapes in every leaf position, an
   antecedent and a stuck recursion (`StatementAuditControls.lean`).
   `statement_audit_test.py` covers the pin, the print columns, the ledger-table
   binding and the strict run's own comparison with the table.

   Closed at CP5 (pending Ops acceptance):
   - **A definition a leaf only mentions.** Weakening the body of
     `SourceSem.checkSafe` (the `.ready` branch reduced to the starts check, its
     soundness proof replaced by `sorry`, downstream modules not rebuilt; a
     mutation run under `/private/tmp/vrai-577-a3/cs/`) leaves the leaf
     `closure#13 … = true`, its own hash and its print unchanged. The 16ff16536
     tool regenerates its ledger from that inventory: exit 0, 218 ledger lines
     changed, no obligation moved. The CP5 tool refuses it, naming
     `⊢ definitions b23f62ac… -> 4e0dd76c…` and `…Evidence.closure#13 Eq
     000000000a1f7f89.6a833a4c… -> 000000000a1f7f89.46c525a1…` in both Rust
     cases. A Lean control does the same for a definition body in a scratch
     environment.
   - **Hypotheses, binder fields and conditionals that unfold a definition**
     are covered by the `⊢ definitions` row of their endpoint, which moves with
     any definition the statement reaches. It names no leaf: the reviewer sees
     that some definition changed, and the closure-mixed ledger rows show where.
   - **The 32-bit hash and the elided print.** The table also pins the SHA-256 of
     the whole print and the elided print itself, and the strict run compares
     both with its own output.
   - **The vacuity check and Meta's `isProp`** are confirmed by the kernel. Lean
     controls cover a smart-unfolding auxiliary that hides a `False` premise, one
     that makes Meta decide a false closed premise `true`, and one that makes a
     false premise look like data. Each is red at 16ff16536, and each turns red
     alone when its own kernel check is removed.

   What remains:
   - The audit shows a changed obligation; it does not judge it. A weakening
     regenerates once a reviewer accepts the table diff, so **every changed row
     must be read**. The format change at CP5 moved all 3608 digests (the
     reach was appended; no term hash changed) and added 54 `⊢ definitions`
     rows.
   - **A moved `⊢ definitions` row does not say which definition changed.**
     Its diff shows the closure hash and the constant count; the leaf rows
     whose reach moved narrow it to the definitions those leaves mention.
     Naming the changed definition needs a per-definition record of each
     closure, about 5,000 constants per endpoint, which the table does not
     keep.
   - Two terms that print identically, with colliding 32-bit hashes and equal
     reaches, would still pass.
   - **Definition bodies are pinned by 32 bits each.** The reach and the
     `⊢ definitions` row fold each definition's `Expr.hash`; the SHA-256 covers
     only the leaf's own print. A body weakened to a colliding hash moves
     nothing. Closing this needs a collision-resistant hash of each definition.
   - Which binders the field-precise form treats as predicates is decided by
     Meta; the kernel then checks the form itself (item 4). The spliced-name
     check (`spliced … is a Prop`, `… is a type`) classifies in Meta and
     requires the kernel to agree, both on the sort the definition returns
     and on whether its type is a proposition (CP9).
   - **Heartbeat budget.** The controls audit block in
     `StatementAuditControls.lean` runs under `set_option maxHeartbeats
     1000000`, five times the default. Hashing the closure of every
     definition an obligation mentions raised one `findings` call there from
     about 3,400 to 7,500 (in `maxHeartbeats` units), and the block makes
     enough calls to pass the default 200,000. The raise is local to that
     block; no generated `Audit.lean` and no shipped module raises the
     budget.
   - Leaf rows are review burden. A change to a widely used definition moves
     the reach of every leaf that mentions it.
2. **The allowlist walk is not field-precise (rule proposed at CP9, pending
   review and Ops acceptance).** The CP9 admission rule (item 6) walks the
   kernel-checked field-precise form, and the M8.2 policy drops the twelve
   unread-field modules (see the old and proposed policy above). The review
   of b3358e4b0 found that the reduction used Meta's smart unfolding, which
   evaluates a matcher's discriminant without recording it: three probes
   (a recursive predicate selected by an unadmitted constant behind a
   predicate, the same in the statement, and a hand-written `_sunfold`) were
   admitted, and the opaque search had the same blind spot since CP4. CP13
   replaces it by plain delta (item 4) in both the predicate and the field
   step, for both consumers. Controls `readsSelA`, `readsSelA3`, `readsSelB`,
   `readsPairSel` (a structure value chosen by recursion on the selector),
   and `readsSelCompiled` and `readsPairCompiledSel` (an `implemented_by` on
   the selector through each step, for the opaque search) are each accepted
   or missed at b3358e4b0 and refused or reported at CP13. Reverting only the
   predicate step makes `readsSelA`, `readsSelA3`, `readsSelB` and
   `readsSelCompiled` red again; reverting only the field step makes
   `readsPairSel` and `readsPairCompiledSel` red. The reviewer's own probes
   `epA`, `epA3` and `epB` are admitted at b3358e4b0 and refused at CP13;
   `epC` and `epS` are refused at both. A mutant whose predicate step returns
   a well-typed term that is not the statement makes the kernel disagree:
   nothing is consumed, every probe is refused, and the unread field of
   `readsPair` is reached again. Removing the kernel check altogether is not
   caught by a control, since plain delta gives no form for it to refuse. The review found that a plain `match` or `if`
   on the selector, which has no smart-unfolding auxiliary, was already
   refused; plain delta keeps such a matcher in the form too.
   The rest of
   this item is the CP7 history. Before the rule the opaque check was
   field-precise, but the M8.2 policy listed the unread `Frontend` field
   modules. Proposed repair: walk the field-precise statement with
   projections reduced, without unfolding the entry predicates.
   CP7 assessment, not done: the endpoint walk is not what keeps those modules.
   `admitted` walks each entry's whole meaning and refuses any unlisted module,
   so while `Tr.Frontend.tr` is an entry, every module its fields reach stays
   required. Dropping them needs a new admission rule, such as admitting a
   structure-valued entry only through the fields the statement reads. That
   changes what (d) asks a reviewer to sign, so it needs a decision first. Done
   that way, the reduced form needs the field-precise kernel check and fallback,
   consumed heads must still be walked, and the three M8.2 inventories and the
   policy mutants must be rerun.
3. **Prose discharges are not mechanically checked.** This covers every
   `.semantic` and `.domain` row, including both `NotDead` and `independence #5`.
   The ledger at CP7 has 764 `.semantic` and 118 `.domain` rows outside the
   obligations, under the 33 reasons below. The 3662 obligation rows also carry
   a `.semantic` tag, but the reviewed table pins them mechanically, so they are
   not counted here. The 54 `statement` rows are compared with the hand-written
   references as well (item 1); their prose covers only the closure digest they
   mix in. Generated from `StatementAuditLedger.lean`:

   | Discharge | Reason | Rows | Cases (kind × rows) |
   | --- | --- | ---: | --- |
   | `domain` (hypothesis) | subject data fixed by the consumer | 44 | elaboration 6, filtered_closure 4, finite_closure 4, finite_failure 4, fixed_induction 8, parametric 9, record 9 |
   | `domain` (hypothesis) | every argument the SI-05 theorem quantifies over | 35 | si05 35 |
   | `domain` (hypothesis) | every family size and slot index | 11 | m82_bounded_publish 4, m82_publish 3, m82_tcommit 4 |
   | `domain` (hypothesis) | the family claim covers every positive size | 10 | m82_bounded_publish 3, m82_publish 2, m82_tcommit 3, parametric 1, record 1 |
   | `domain` (hypothesis) | the claim covers each schedule that retains the site | 9 | si05 9 |
   | `domain` (hypothesis) | every state value | 3 | m82_bounded_publish 1, m82_publish 1, m82_tcommit 1 |
   | `domain` (hypothesis) | the invariant conclude proves, fixed by the consumer | 3 | fixed_induction 1, parametric 1, record 1 |
   | `domain` (hypothesis) | translation is claimed only for a well-typed input | 2 | elaboration 2 |
   | `domain` (hypothesis) | independence is claimed for an assessment the gate accepted | 1 | si05 1 |
   | `semantic` (conditional) | the guarantee quantifies over each listed member | 218 | filtered_closure 20, finite_closure 8, finite_failure 4, fixed_induction 20, m82_bounded_publish 6, m82_publish 4, m82_tcommit 6, parametric 24, record 24, rust_one_proc 51, rust_two_procs 51 |
   | `semantic` (conditional) | each listed member is well typed | 188 | filtered_closure 21, finite_closure 14, finite_failure 14, fixed_induction 35, m82_tcommit 7, parametric 42, record 42, replay 7, rust_one_proc 3, rust_two_procs 3 |
   | `semantic` (conditional) | conditions on the states of the reported trace | 105 | filtered_closure 25, finite_closure 25, finite_failure 35, replay 10, rust_one_proc 5, rust_two_procs 5 |
   | `semantic` (conditional) | the guarantee quantifies over reachable states | 77 | filtered_closure 13, finite_closure 4, finite_failure 2, fixed_induction 10, m82_bounded_publish 3, m82_publish 2, m82_tcommit 3, parametric 12, record 12, rust_one_proc 8, rust_two_procs 8 |
   | `semantic` (statement) | the reviewed statement with its non-core definitions | 54 | elaboration 2, filtered_closure 2, finite_closure 2, finite_failure 2, fixed_induction 5, m82_bounded_publish 5, m82_publish 3, m82_tcommit 5, parametric 7, record 7, replay 2, rust_one_proc 1, rust_two_procs 1, si05 10 |
   | `semantic` (conditional) | a fact about the rows or trace the checker built, proved for that witness | 28 | rust_one_proc 14, rust_two_procs 14 |
   | `semantic` (conditional) | a violation states that the model is not safe | 20 | filtered_closure 4, finite_closure 2, finite_failure 4, replay 2, rust_one_proc 4, rust_two_procs 4 |
   | `semantic` (conditional) | align, through Links.inventory, pins deadlock off for the core, source, translated and loaded IR models (auditDeadlockOff), so the claim says nothing about deadlock | 16 | rust_one_proc 8, rust_two_procs 8 |
   | `semantic` (conditional) | the stated meaning excludes states the model constraints reject | 12 | rust_one_proc 6, rust_two_procs 6 |
   | `semantic` (conditional) | step properties exclude stuttering steps | 8 | filtered_closure 2, rust_one_proc 3, rust_two_procs 3 |
   | `semantic` (conditional) | Recorded quantifies over every fitting schedule and its members | 6 | si05 6 |
   | `semantic` (conditional) | the binding has the quoted model's slots and deadlock policy | 4 | rust_one_proc 2, rust_two_procs 2 |
   | `semantic` (conditional) | the claim states that no witness of a violation exists | 4 | rust_one_proc 2, rust_two_procs 2 |
   | `semantic` (conditional) | Recorded quantifies over each input of the selected profile | 3 | si05 3 |
   | `semantic` (conditional) | checkedStamp states that the family model enables its deadlock check | 3 | m82_bounded_publish 3 |
   | `semantic` (conditional) | commitPolicy states that the family model disables its deadlock check, so the claim says nothing about deadlock | 3 | m82_tcommit 3 |
   | `semantic` (conditional) | the generated-predicate clause applies only when the plan has one | 3 | m82_bounded_publish 1, m82_publish 1, m82_tcommit 1 |
   | `semantic` (conditional) | the recorded writes are Sites.recorded, a recursion over the schedule | 3 | si05 3 |
   | `semantic` (conditional) | the engine observation is the quoted packet's own | 2 | rust_one_proc 1, rust_two_procs 1 |
   | `semantic` (conditional) | the guarantee excludes deadlock only if the elaborated model enables its deadlock check; no publish endpoint states that flag | 2 | m82_publish 2 |
   | `semantic` (conditional) | the quoted model is safe in the source semantics | 2 | rust_one_proc 1, rust_two_procs 1 |
   | `semantic` (conditional) | the alias witness splits on the checker's result for the aliased declaration | 1 | si05 1 |
   | `semantic` (conditional) | the alias witness states that the profile does not read its recorded result | 1 | si05 1 |
   | `semantic` (conditional) | the negative control states that the aliased declaration is not recorded | 1 | si05 1 |
4. **The detached build revisions are not verified.**
   - **Installed Rust checker (verified at CP7, strict mode).** `--installed`
     requires every file of the installation to be listed in its `manifest.json`
     with a matching SHA-256 (`check_manifest`). The checkSafe overlay is refused
     as `changed modules/SemCheck.olean`, the `closure#7` mutant as
     `changed modules/RustSearch.olean`. Before CP7 only the manifest's presence
     was checked, and both were audited without complaint. Inventory runs skip
     the check, which is how the mutation runs above reach the walker. Still
     unverified: the manifest itself is tied to no reviewed source revision, and
     its host paths (toolchain, runner) are not checked.
   - **M8.2 build (recorded, not checked).** `acceptance/report.json` records,
     under `artifact.production`, the SHA-256 of the endpoint *source*
     (`endpoint_sha256`, which equals `endpoints/publish/ProductionEndpoints.lean`),
     of the Lean binary (`lean`), and of the request, source, graph and export.
     The audit reads the compiled `.olean` files under `endpoints/`, `family/`
     and `family/modules`, which nothing records, and it checks none of the
     recorded hashes. No source revision is recorded.
   - **SI-05 (unverified).** The source tree is a git checkout (26314a8c at the
     CP7 runs), but nothing ties the compiled `si05-build/lib` to it.
5. **The policies are implementation-derived.** Review them against the intended
   claims. The minimality check makes each entry list a greedy generating set, so
   the entries that remain are what the walk needs, not what the claim names.
   Besides the policy entries and modules listed above, the audit makes these
   exceptions, each by name in code:
   - **External extras.** `Independence.Discovery.independence` is audited in the
     SI-05 case though the build's own audit list does not name it
     (`EXTERNAL`, `extra`).
   - **Spliced request data.** In both installed Rust cases the values of
     `F0029.Instance.Run.subject`, `F0029.RustSearch.Kernel.{capture,
     predicateFns, startFn, stateTy, stepFn}` and `F0029.RustSearch.Run.capture`
     are left out of every digest; only their types are pinned, and
     `splicedErrors` requires each to be a data definition (a Meta check).
   - **Derived `ctorIdx`.** A toolchain-generated `I.ctorIdx` with its
     `I.ctorIdx._impl` is not reported as `implemented_by` (`generated`).
   - **Withheld policy items.** `unneeded.txt` records any listed module or entry
     a case does not need. It was empty for all 14 cases in the CP7 runs.
