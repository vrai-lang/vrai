# #577 statement audit: exact-head sign-off packet

**Ready for Josh's review.** OPS-62 host acceptance of this head passed
at 2026-12-20 23:22Z (section 6). Each evidence item below says whether it
comes from host acceptance or from a scratch run on the audit lane.
Scratch runs are evidence for review, not acceptance.

- **Head:** `claude/577-audit-2` at `2ec3fc1c5`.
- **Detailed record:** [577-signoff.md](577-signoff.md) at the same head,
  which keeps the history, the removed-module table and the residual gaps.
  This packet is the reading order. Where the two differ, the record holds
  the detail and this packet the summary.
- **Builds audited:**
  - M8.2 production families: a detached build of `60f366d42`. The endpoint
    modules are `ProductionEndpoints`, `TcommitEndpoints` and
    `BoundedEndpoints`.
  - SI-05: a detached build of `26314a8c1`.
  - Installed Rust checker: the installation that `manifest.json` lists,
    together with its recorded runs.
  - Fixtures: built from this tree.

## 1. What you sign

You sign four things. Everything else in this packet is either checked
mechanically (section 3) or assumed (section 4).

| Sign | Where | What a signature means |
| --- | --- | --- |
| **(a) Reference statements** | `formal/experimental/f0029/statement_expected/*.lean`: 13 files, 54 endpoints | Each reference is the claim. The audit proves that the endpoint's type equals it, so the reference says what is proved. It cannot say whether the reference is the right claim. |
| **(b) Obligation table** | `statement_expected/obligations.tsv`: 3662 rows, 54 of them `⊢ definitions` | Each row pins one leaf of a guarantee, or one endpoint's whole definition closure. Signing the table accepts these leaves as the claim. Every later diff to the table must be signed again. |
| **(c) Prose discharges** | `StatementAuditLedger.lean`: 764 `.semantic` and 118 `.domain` rows outside the obligations, under 33 reasons | A prose reason why a premise is part of the claim and not an unproved assumption. The record's gap 3 tabulates them. Read the exceptional ones listed in section 2. |
| **(d) Policies** | `StatementAllowlist.lean`: M8.2 (18 entries, 4 consumed names, 63 modules), SI-05, and the fixture and Rust policies | Which definitions the statements may mean. They were derived from the implementation, so each module group needs a reason from the claim (record, "Shared M8.2 policy"). |

## 2. Claims being signed

The references are short. Read them in full. Here, "accepted" means that
the checker's Boolean verdict on the input is `true`.

| Case | Endpoints | Claim, in one line |
| --- | --- | --- |
| elaboration | `F0029.endToEnd`, `Assignment.endToEnd` | A valid term (or assignment) translates to code that type-checks in the lifted scope and agrees with the source. |
| finite_closure, finite_failure | `Finite.certify`, `Finite.Run.verified` | For a ready checker, an accepted candidate is `Certified`. The recorded run's selection is a model of its graph, and its claim is `Certified`. |
| filtered_closure | `Filtered.certifyFiltered`, `Filtered.Run.verified` | The same, for the filtered (constrained) checker. |
| fixed_induction | `Induction.conclude`, `Driver.projectResult`, `Run.transfer`, `Run.certified`, `Run.verdict` | Initialization, preservation and safety give `Result`. A strong model's `Result` transfers to a target with the same load, assumptions, initial states, successors and deadlock flag, and with prefix-extended observations. The recorded run's target has `Result`. |
| parametric, record | the five above plus `everySize`, `anchor`, `inputExact` | For every `n > 0` there is an exact checked instance of size `n` with `Result`. The anchor instance has `Result`. The audited request is the raw request. |
| replay | `Induction.Run.verified`, `inputExact` | The recorded member has the stated width, is exact, has one invariant with deadlock off, is a model of its graph, and is `Certified` by a failure witness and not a closure. |
| rust_one_proc, rust_two_procs | `RustSearch.Run.verified` | `Established` for the captured packet and result: an evidence derivation exists. For a closure answer, it carries the cover, reachability, IR safety, `SafeC`, the source-model `checkSafe` and the finite claim. For an invariant answer, it carries a named failing invariant replayed on the source. |
| m82_publish | `checkedExport`, `slotAgreement`, `checkedPublish` | `ElabSafe` of the translated front end for the raw export, and for `graphAt n` at every `n > 0`. The slot layout agrees with the plan. |
| m82_tcommit | the two shared endpoints plus `checkedCommit`, `checkedManagers`, `commitPolicy` | `ElabSafe` for `three_rms` at every `n > 0` and for the managers instance. The accepted model has one invariant (`consistent`), the goal term, and deadlock off. |
| m82_bounded_publish | the two shared endpoints plus `checkedBounded`, `checkedStamp`, `stampAnchor` | `ElabSafe` at every `n > 0`. The stamp invariant is the inductive invariant, with deadlock on. The raw anchor elaborates to `familyFull 2` and is `ElabSafe`. |
| si05 | 9 `Selector` endpoints plus `Discovery.independence` | Recorded selection is stable across fitting schedules. The held and aliased controls behave as stated. Independence holds for an assessment the gate accepted. |

**Exceptional discharges to decide explicitly:**

1. **M8.2 publish says nothing about deadlock.** `NotDead` holds only if
   the model enables its deadlock check, and no publish endpoint states that
   flag. Accept this weakness or reject it.
2. **M8.2 tcommit excludes deadlock by statement.** `commitPolicy` states
   that deadlock is off. This is a scope limit, stated rather than hidden.
3. **Rust excludes deadlock as well.** `align` pins deadlock off for every
   model. This covers 16 conditional rows.
4. **SI-05 `independence #5`.** Independence is claimed only for an
   assessment the gate accepted (`assess … = .ok (.accepted …)`), and
   nothing checks that the production run was accepted. See T5.
5. **SI-05 fixture helpers.** The case declarations are built with
   `Raw.Provider.Controls` helpers, so the SI-05 policy lists four `*Controls`
   modules. Decide whether test fixtures belong in a claim about production
   assessment.
6. **`0 < n`.** Every family claim covers positive sizes only (`domain`).

## 3. What the audit checks mechanically

Each item gives the evidence for it. Fixture-gate evidence is the committed
Lean controls and `statement_audit_test.py`, run by
`just experimental-statement-audit` (the fixture gate).

| # | Check | Evidence |
| --- | --- | --- |
| M1 | Each endpoint's type is `Expr.eqv` to its reference, up to local names, with matchers compared by their `casesOn` bodies. | `referenceOK`. Every strict run fails on a mismatch. |
| M2 | Every finding has a ledger row with the same kind, key and digest, and no row is stale. | Strict runs, plus the ledger-table binding tests in `statement_audit_test.py`. |
| M3 | Every leaf of a guarantee is an obligation. This includes conjuncts, disjuncts, consequents, quantified and existential bodies, constructor and structure fields, antecedents and stuck terms. Each leaf is pinned by key, by a digest of its own hash plus the hash of the closure it reaches, by the SHA-256 of its whole print, and by its elided print. `--ledger` refuses any change the table does not pin. | Lean leaf-position controls. Historical weakenings refused at the CP13 Lean content: `checkSafe` body, cover premise to `True`, `plain = true` to `True`, `plain = false`, `ElabSafe` to `Safe ∨ True`, SI-05 `Present` to `True` (record, "Evidence at CP13"). |
| M4 | One `⊢ definitions` row per endpoint hashes the closure of the whole statement. That closure includes types, values and compiled replacements, covering hypotheses, binder fields, conditionals, and fields the statement does not read. | The unread-field mutant on real M8.2 moved the row (4273 to 4575 constants), and `--ledger` refused it. |
| M5 | Opaque, axiom, extern and `implemented_by` code is reported wherever the field-precise form reaches it. Each unfolding in that form is one plain delta step, never smart unfolding. The kernel must type-check the form and confirm it equal to the statement (`formAgrees`), or else the statement itself is searched. Every consumed head is searched too. | Controls `readsSelA`, `readsSelA3`, `readsSelB`, `readsPairSel`, `readsSelCompiled`, `readsPairCompiledSel` and `readsChain` (budget fallback), plus the `formAgrees` control. Each was red-before on b3358e4b0. The reviewer's Probe2 (`epA`, `epA3`, `epB`) was refused. Three `formAgrees` mutants were red. The re-review of df7c996b8 is READY. |
| M6 | The statement stays inside its policy. Admission walks the field-precise form, and consumed heads must be core, admitted, a subject's, or listed. | Policy and rule mutants (record, item 6). The forced fallback refuses M8.2. |
| M7 | Policies are minimal. Every withheld module, entry or consumed name is a mutant that some case must reject, and an extra loaded module is refused. | The mutant runs in each strict audit. Every `unneeded.txt` is empty. |
| M8 | Each detached build's audit list is non-empty and equals the reviewed endpoints, apart from listed extras. | Strict runs. |
| M9 | Vacuity and Prop-ness are confirmed by the kernel. A premise that reduces to `False` is reported. | Smart-unfolding vacuity controls, red-before at 16ff16536. |
| M10 | The installed Rust checker matches its `manifest.json`, by SHA-256 of every file, in strict mode. | The overlays are refused as `changed modules/…olean`. |

## 4. Trust assumptions (not checked by this audit)

| # | Assumption | Notes |
| --- | --- | --- |
| T1 | **The Lean 4 kernel** (v4.37.0, pinned) is sound. | Every check above ends in a kernel judgement or in Lean code run by the same toolchain. |
| T2 | **The stock Lean library** (`Init`, `Std`, `Lean`) is trusted in full: its definitions, its own opaques, externs and `implemented_by` code (GMP `Nat`, `String`, `Array` primitives, `Decidable` implementations), and its axioms `propext`, `Classical.choice` and `Quot.sound`. | `core` stops every closure at these modules. Their compiled code is never reported, and their definitions are never hashed into a digest. A `.kernel` discharge further requires the endpoint's axioms to lie within those three. |
| T3 | **Proofs are covered by the axiom audit** (`Induction.audit`), not here. | This audit reads statements, theorem types and definitions. It reads proof terms only to check a `construction` consumer and to scan for `decide` instances. |
| T4 | **The audit code itself**: `StatementAudit.lean`, `StatementAllowlist.lean`, `statement_audit.py`, the generated `Audit.lean`, and `lane_lean.py`. | Independent reviews (latest: df7c996b8, READY) and the mutants in M5 and M6 are the evidence. They are not a proof. |
| T5 | **Ordinary acceptance.** Each guarantee is conditional on the checker having accepted, in the ordinary way, the input it is about. Generic theorems take `ready`, `accepts … = true`, `assess … = .ok (.accepted …)` or `Established` as premises. Instance theorems (`Run.*`) are about the captured request and result. | The audit checks that these premises are stated and classified. It does not check that any production run was accepted, or that the captured data is what production used. The consumer must establish both. |
| T6 | **Build provenance.** Only the installed checker is tied to a manifest. Nothing ties the M8.2 and SI-05 builds to `60f366d42` or `26314a8c1`. | Record, gap 4. Host acceptance must use the named builds. |
| T7 | **32-bit definition pins.** The reach and the `⊢ definitions` row fold each definition's `Expr.hash`. A body changed to a colliding hash moves nothing. Leaves also carry a SHA-256 of their print. | Record, gap 1. |
| T8 | **Request-generated subjects** (the family modules) are followed but never admitted. | Their meaning is pinned only by digests. |
| T9 | **Meta decides which binders are predicates** in the field-precise form. | The kernel then checks the form (M5), so a wrong decision can change only which form is searched. |

## 5. Intentional exclusions

| # | Excluded | Why it is safe, or what remains |
| --- | --- | --- |
| E1 | The core library, from every closure, digest and opaque report. | T2. |
| E2 | **Positions the field-precise form discards, from the opaque search.** A projection of a constructed value keeps only the field read and drops the constructor's other fields. Beta reduction drops arguments a function does not use. | These positions cannot change what the statement says. Their definitions remain in the `⊢ definitions` closure (M4). |
| E3 | **What consumed names leave unread, from the policy.** The unread fields of a structure value (for example `Frontend.tr`'s `symModel`) and a predicate's parameter types (for example `ElabSafe`'s `fe : Frontend`). | Both stay pinned by `⊢ definitions` and by the reach of every leaf that mentions the consumed name. `ElabSafe` and `OfElab` bodies are unfolded and walked, so their logic is in the claim. |
| E4 | **Spliced request data** in both Rust cases (`Instance.Run.subject`, `Kernel.{capture, predicateFns, startFn, stateTy, stepFn}`, `Run.capture`): only their types are pinned, not their values. | Each must be a data definition, classified by Meta and confirmed by the kernel. |
| E5 | The toolchain-derived `I.ctorIdx` with its `_impl`, from the opaque report. | `generated` matches only the derived shape. |
| E6 | `Discovery.independence`, audited in SI-05 though the build's own list omits it. | Listed in `EXTERNAL.extra`. |
| E7 | **Which definition changed is not named.** A moved `⊢ definitions` row shows the hash and constant count only. | The leaf rows whose reach moved narrow it down. Naming the definition needs per-definition records. |
| E8 | Deadlock in M8.2 publish, M8.2 tcommit and Rust. | Section 2, items 1 to 3. |
| E9 | Removing the `formAgrees` gate is not caught by an endpoint control. | Plain delta always yields a definitionally equal form, so the gate is a second line. `formAgrees` is tested directly instead. |

## 6. Evidence at this head

| Evidence | Where | Status |
| --- | --- | --- |
| Fixture gate at `2ec3fc1c5` | `/private/tmp/vrai-577-a3/gate12.log` | scratch: EXIT 0, 19 Python tests OK |
| Inventories of all 14 cases at `2ec3fc1c5` | `/private/tmp/vrai-577-a3/inv14` | scratch: each byte-identical to CP13 (`inv13`), every `unneeded.txt` empty |
| External strict (M8.2 ×3, SI-05) at `2ec3fc1c5` | `/private/tmp/vrai-577-a3/ext14.log` | scratch: EXIT 0 |
| Mutation and red-before runs | `/private/tmp/vrai-577-a3/{mut4,mut5,red13,probe2,kc}` | scratch, at the CP13 to CP16 Lean content |
| Independent re-review of df7c996b8 | coordinator | READY. Two follow-ups landed in `2ec3fc1c5`. |
| **Host acceptance at this head** | **OPS-62, 2026-12-20 23:22Z** | **PASSED**: 19 unit tests OK; installed 537/537; external m82 publish 51, tcommit 148, bounded 84, si05 139 |

Ops commands, from `formal/experimental/f0029` at `2ec3fc1c5`:

```
just experimental-statement-audit-installed $RUNNER <checker> <runs> <out>
just experimental-statement-audit-external $RUNNER <m82-build> <si05> <si05-build> <out>
```
