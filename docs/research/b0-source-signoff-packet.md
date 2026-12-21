# vrai.b0-source/1 statement audit: exact-revision sign-off packet

**Prepared for Josh's review. Not accepted yet. Do not sign** until all
of these close:

- the dependency check D1 against the full legacy tree (G8, OPS-94);
- review of the dependency inventories (G9);
- Ops host acceptance (G2, OPS-87).

The statement audit had an independent review at `7ab7cbc0e`, with
verdict READY (G1). Every other result here comes from scratch runs on
the audit lane.

- **Target:** `codex/b0` at `cd26ecc945029b9f5f5d86f511768581bd6c6051`.
- **Audit heads:**
  - statement audit: `claude/b0-statement-audit`. The audited files are
    at the commit that adds this text (`c4e90ed6e` added the tool, and
    later commits adjust it);
  - dependency audit: `claude/b0-dep-audit` at `fc94282d8`. Its D1 runs
    below used `b50f5b087`, the parent commit, which `fc94282d8` makes
    stricter (G8).
- **Build audited:** the sealed source installation, built from an empty
  directory with `rust_search_stage.install(out, source=True)`.
  - `reviewed()` enforced pin `aa25795730d5de16…`, and 393 modules were
    built.
  - For each retained packet, the four per-request leaves were then
    compiled exactly as `rust_search_check.versioned` compiles them:
    `B0V1Select`, `B0V1Kernel`, `RustSearchVerify` and `B0V1Audit`.
  - The packets are `b0_safe` (`d67bf5f4…`, a closure of 2 entries) and
    `b0_bad` (`d95aba9e…`, invariant `Lamps::daylight`, occurrence 2,
    slot 2, 2 trace states).
  - Both route to `vrai.b0-source/1`, and for each, `verified.json` is
    byte-identical to `proposal.json`.
- **Framing (direction 6455, awaiting Josh):** `Run.sourceReading` is the
  signed product claim, and `Run.verified` stays the mandatory issuing
  gate. Choice 1 asks Josh to confirm this.
- **Independence:**
  - No coordination with the b0 lane, and no sealed challenge material
    was read.
  - The reference statement was transcribed from `B0V1Reading.lean`
    after I read it. It is not an independent derivation. Its review value
    comes from the obligation table and the ledger, which spell out every
    leaf.

## 1. What you sign

| Sign | Where | What a signature means |
| --- | --- | --- |
| **(a) Reference statement** | `formal/experimental/f0029/statement_expected/b0.lean` (sha256 `8d1cb8f1…`): the endpoint `Run.sourceReading`, plus the generic theorem `b0Reading` | The audit proves that the endpoint's type is `Expr.eqv` to the reference. `b0Reading` proves the same reading for any packet `p` and result `r` with `CheckedPacket "vrai.b0-source/1" p r`. |
| **(b) Obligation table** | `statement_expected/b0_obligations.tsv` (`7af37f96…`): 148 rows, 74 per packet, 2 of them `⊢ definitions` (3854 non-core constants) | Each row pins one leaf of the claim by digest and by the SHA-256 of its print. The two packets' rows are identical, because the capture is spliced and only its type enters the statement. |
| **(c) Prose discharges** | `StatementAuditLedgerB0.lean` (`dc6c9a5f…`): 48 rows outside the obligations, under 13 reasons, all `.semantic` | Why each conditional (a split, quantifier or negation) is part of the claim, and not an unproved assumption. There are no hypotheses and no `.domain` rows, because the endpoint is closed. |
| **(d) Policy** | `StatementAllowlistB0.lean` (`dd069175…`): 7 entries, 38 modules in 6 groups | The definitions the claim may mean. They were derived from the implementation and are checked minimal (M7). No `Pipeline.*` or translator module is admitted. |

## 2. The claim being signed

For the captured packet `p` and checked result `r`, `Run.sourceReading`
states the following.

1. `p`'s program has no nested action continuation (#608).
2. The projection of `r`'s rows is a source receipt `s`.
3. `Certifies "vrai.b0-source/1" p.graph p.call (sites p) (summary r) s`
   holds. Its fields are:
   - `version`;
   - ordinary acceptance, `checkModel g model false = .ok _`;
   - a B0 reading of the source within the installed bounds, whose
     `Layout` fixes the request sites, the invariant slots, no generated
     slots, no assumptions, and deadlock off;
   - `Scope.Bound` at limits ⟨127⟩;
   - engine-linked mode;
   - the scope gate accepted;
   - the verdict.
4. `Outcome.Agrees`: the model loads, and the binding has its slots and
   its deadlock policy.
5. The source verdict: `Safe g model` for a closure, and `¬ Safe g model`
   for an invariant failure.

**Closure.** The rows are non-empty and number `n`. The model loads to a
context and starts, and the rows are a `Closure` of the context, which
means:

- every start is a row;
- every row is clean;
- every successor of a row is a row.

`FiniteClaim` adds:

- the model is in the checker domain;
- the request is admitted by the scope catalog;
- no scope refusal is witnessed;
- `Safe`, the source semantics' reachability invariant.

**Invariant failure (verified independently, not taken from direction's
notes).**

- `B0V1Statement.lean:51-56` ties together:
  - the reported name, which is `requests[i].name`;
  - the occurrence and the slot, `i = slot = j` and `occ.index = i`;
  - the binding's invariant and its failure reading.
- `FiniteViolation` (`SemOutcome.lean:97-102`) requires:
  - the checker domain;
  - admission;
  - no witnessed refusal;
  - `Replay`.
- `Replay` (`SemVerdict.lean:237-240`) requires:
  - `load = .ready`;
  - the trace's first state is a start;
  - every earlier state is diagnosed clean and steps legally;
  - `diagnose` names the failure at the last state.
- `EngineNames` (`SemEngine.lean:280-283`) requires the engine's own
  order to name the same failure there.

So a failure verdict carries a real load and a reachable failure. It is
not just `¬ Safe`, which also holds of an unloadable model.

**Failure priority.**

- At a state, `diagnose` (`SemSystem.lean:278-292`) gives this priority:
  1. a gap;
  2. a step fault;
  3. the first predicate fault in slot order;
  4. the first false predicate;
  5. deadlock.
- A `predicateFalse slot` verdict therefore means that the last state has:
  - no gap;
  - no step fault;
  - no predicate fault in any slot;
  - no false predicate before `slot`.
- `EngineNames` makes the engine's index-order pick (`firstFailing`)
  agree.

**Every issued packet, not only these two.**

- `b0Reading` is generic in `p` and `r`. Its only premise,
  `CheckedPacket "vrai.b0-source/1" p r`, is the type that the issuing
  leaf `B0V1Audit` checks on every request:
  - it states `example : CheckedPacket contract capture.1 capture.2 :=
    verified`;
  - it exports `contract`;
  - the driver refuses a claim whose exported contract or result differs
    (`rust_search_check.versioned`).
- The audit refuses an installed `B0V1Audit.lean` without those two lines,
  and then proves `b0CapturedReading : sourceReading-reference :=
  b0Reading Run.verified` in every run.
- So for any claim with `contract = vrai.b0-source/1`, the reading holds
  of the packet whose SHA-256 is the claim's `input`.

## 3. Choices for Josh (answer each yes or no)

1. **Sign `Run.sourceReading` as the claim**, with `Run.verified` as the
   mandatory gate whose proof is held only to the dependency and axiom
   checks (D1, D2), not to a statement policy.
   - If no, the claim is `Run.verified` itself. Its `Attached` witnesses
     add about 100 modules (Pipeline lowering, model pipeline, Typed TLA,
     certificates) to the meaning, and a new policy and ledger are needed.
2. **Deadlock is excluded.** `Layout` pins `deadlock.enabled = false`, so
   a closure says nothing about deadlock. The sealed challenge cannot
   exercise this either (section 6, G4).
3. **Bounded scope.** The claim is limited to:
   - limits ⟨127⟩;
   - the B0 grammar (`SpecB0`, `Within installed`);
   - continuation-free programs (#608).
4. **Invariants only.** There are no generated slots and no assumptions,
   so the claim covers request invariants alone.
5. **Graph custody rests on the exporter.**
   - The claim is about `p.graph`, the source graph inside the packet. The
     claim's `input` hash pins the packet bytes.
   - `RustSearchPacket.decode` checks only that `id.graph` and
     `id.sources` have the shape of digests. Nothing in Lean recomputes
     them from the graph or from the source files.
   - That the graph is the user's source is the exporter's trust (T7).
6. **Only `vrai.b0-source/1` claims carry this reading.** A claim through
   the recording contract (`versioned`, `RECORDING_CONTRACT`) is not
   covered. A consumer must check `contract`.
7. **`Certifies.unique`, `Certifies.agrees` and `Certifies.source` are
   sanity theorems, not part of the claim.** They are covered by D1 and
   D2 only.
8. **`SpockIR.encodeVal`, the one project opaque, is trusted as proof-side
   code.** The statement audit finds no opaque in the claim's meaning. The
   dependency walk reaches the opaque only through the `Run.verified`
   proof.

## 4. What is checked mechanically

| # | Check | Evidence |
| --- | --- | --- |
| M1 | `Run.sourceReading`'s type is `Expr.eqv` to the reference. | `referenceOK` in both cases. The five mutants in M10 are refused on it. |
| M2-M3 | Every finding has a ledger row with the same kind, key and digest. Every leaf is an obligation pinned by digest, print SHA-256 and elided print. | Strict runs of both cases, and `check_obligation_table`. |
| M4 | `⊢ definitions` hashes the statement's whole closure. | One row per case (3854 constants). |
| M5 | Opaque, axiom, extern and `implemented_by` code is reported wherever the field-precise form reaches it. | No such finding in either case. |
| M6-M7 | The statement stays inside the policy, and the policy is minimal. | The policy mutants of every strict run. Both `unneeded.txt` files are empty. |
| M10 | Weakenings of the shipped reading compile and are refused as statement changes. The weakenings are: drop `Agrees`; drop `continuationFree`; `True ∨ …`; `False → …`; closure branch to `True`. | `ok` five times in each strict run. |
| C1 | Custody of the audited build. In strict mode every installation file matches `manifest.json` (`check_manifest`, as in #577's installed mode), and the audit compiles against the installation's own modules. The installation records pin `aa257957…`, each leaf is the installed leaf byte for byte, `B0V1Reading.lean` is the cd26ecc94 file (`34aba5ca…`), the issuing contract is `vrai.b0-source/1`, verified equals proposed, and both packet quotations are present. | `b0_statement_audit.custody`, on every run. |
| C2 | The generic connection `b0Reading`, with the issuing leaf's two lines. | Compiled in every run, with axioms `propext`, `Classical.choice` and `Quot.sound`. |
| D1 | Across all nine roots, including the whole `Run.verified` proof and its compiled closure, on both packets: no forbidden constant or import, and no copy of a legacy module. | Walk at `b50f5b087`: 0 forbidden, with 12183 constants in 164 modules. Inventories: `b0_safe` `dcc82daa…`, `b0_bad` `4ff84282…`. **The copy check is incomplete.** Those runs fingerprinted only the 23 legacy modules that were compiled, out of the 707 that cd26ecc94 has. The checker now refuses that: `b0-legacy.list` names all 707, and on the installation 685 are missing. Each run also exits 1 on "no reviewed inventory", because there is no per-packet inventory yet (G9). The pass criterion read here is 0 forbidden and 0 copies. |
| D2 | Axioms. | The dependency walk reaches `propext` as the only axiom outside core. `RustSearchVerify` rejects any axiom other than the standard three (`collectAxioms`), and `B0V1Audit` runs `requireClean` on `verified`. |
| D3 | Dependency-audit controls. Each was red on the pre-fix checker where it is new. | At `fc94282d8`: `CONTROLS PASS` (24 ok in `c8.log`) and 23 unit tests. The renamed `Verify` copy and the `pick` twin were each missed by `2ab81d50e` and are caught now. A build that lacks listed legacy modules was accepted by `b50f5b087` (23 of 707 fingerprinted) and is refused now (685 missing). |

## 5. Trust assumptions

| # | Assumption | Notes |
| --- | --- | --- |
| T1 | The Lean 4 kernel, v4.37.0. | As in #577. |
| T2 | The stock library (`Init`, `Std`, `Lean`), its compiled code and its three axioms. | The dependency walk does not enter core, so it does not list `Classical.choice` or `Quot.sound`. Lean's own axiom checks do (D2). |
| T3 | Proofs are covered by D1 and D2, not by the statement audit. | As in #577. |
| T4 | The audit code. | `b0_statement_audit.py`, the shared `statement_audit.py` and `StatementAudit.lean`, and `formal/experimental/b0dep`. No independent review yet (G1). |
| T5 | Ordinary acceptance. | It is a field of `Certifies` and part of the claim. For the captured packet, `Kernel.checked` proves it by `cbv`. It is not a premise. |
| T6 | Build provenance. | The audit reads the pin that the installer recorded in `sources.sha256`; it does not recompute it. Host acceptance must rebuild the installation. |
| T7 | Source custody. | The quotation decoder (`RustSearchPacket.decode`, `quoteCapture`) is a trusted input boundary. The exporter's graph is trusted to be the user's source (choice 5). |
| T8 | 32-bit leaf digests and 64-bit dependency identities. | A colliding body moves nothing. The leaves also carry a SHA-256 of their print. |
| T9 | The legacy modules compiled for D1. | Every legacy module of cd26ecc94, and what it needs beyond the installation (700 modules), compiled by Ops (`ops_g8.sh`) into a fresh clone of the installation's module tree. Only D1's legacy environment loads them. The statement audit uses the installation's own modules. |

## 6. Gaps and limits

- **G1.** The statement audit was reviewed at `7ab7cbc0e`, with verdict
  READY. The reviewer checked the reference statement, the generic
  `b0Reading`, the 148 obligation rows and the 5 weakening controls.
  Neither dependency-audit fix (`b50f5b087`, `fc94282d8`) has had an
  independent review.
- **G2.** No host acceptance yet. OPS-87 is blocked on the census fix (section 7).
- **G3.** The reference statement was transcribed after reading the
  endpoint (header). The table and ledger make every leaf reviewable, but
  only a reader can say that the reference is the right claim.
- **G4.** The sealed challenge cannot exercise deadlock policy inside B0 (direction 6455).
  The grammar forces deadlock off, and every state has a successor.
- **G5.** Only two retained packets were run. The claim's statement is the
  same for every packet, and `b0Reading` is generic, but each packet's
  verdict is only as good as its own issuance run.
- **G6.** `Run.verified`'s meaning is not reviewed, by design (choice 1).
  If Josh answers no to choice 1, this becomes a full statement audit over
  about 140 modules.
- **G7.** `id.graph`, `id.sources` and `id.run` are not verified in Lean
  (choice 5). The claim JSON carries `model`, `run` and `result`, but not
  the graph digests.
- **G8.** D1's copy check needs all 707 legacy modules compiled from
  cd26ecc94. That is 688 builds against the installation. The audit lane
  stopped its run after 88, because the load gate held it most of the
  time. It goes to Ops (section 7). Until then, D1 covers forbidden
  references but not copies.
- **G9.** The dependency inventories are not a sign item. They are per
  packet, about 28000 lines each, and they exist only in scratch. Before
  `Run.verified` is accepted on D1 alone (choice 1), Josh or a reviewer
  needs a committed, reviewed inventory per issued configuration.
  Otherwise D1 stays a forbidden-and-copy check with no body pins under
  review.
- **G10.** The committed `b0-complete.conf` and `b0-v1.conf` (07ae57dfc
  and f4cbf11a7) now fail closed on any build that lacks the 707 legacy
  modules, as every staged build so far does. `b0-v1-source.conf` is the
  cd26ecc94 configuration.

## 7. Evidence at these heads

| Evidence | Where | Status |
| --- | --- | --- |
| Sealed source install and per-packet leaves | `/private/tmp/vrai-577-a3/b0/src/{install,b0_safe,b0_bad}`, script `build.sh` (`98aed3b6…`) | scratch: BUILD OK, pin enforced |
| Statement audit, strict, with manifest check and mutants | `/private/tmp/vrai-577-a3/b0/src/gate3.log`, through `just experimental-statement-audit-b0` | scratch: B0 STATEMENT AUDIT PASS |
| `statement_audit_test.py` | run with `python3 -B -OO -m unittest statement_audit_test` | scratch: OK |
| Dependency audit, nine roots × 2 | `/private/tmp/vrai-577-a3/b0/src/audit-b0_{safe,bad}`, `audit.sh` (`1c0753e7…`), `legacy.sh` (`bde43866…`) | scratch, at `b50f5b087`: 0 forbidden and 0 copies, but only 23 of 707 legacy modules were fingerprinted (superseded by OPS-94) |
| Dependency controls and red-before | `/private/tmp/vrai-577-a3/b0/c5.log`, `/private/tmp/vrai-577-a3/b0/fix2/` | scratch: CONTROLS PASS; red on the pre-fix checker |
| Legacy coverage red | `b50f5b087` accepted the installation with 23 legacy modules (`audit-b0_safe/run/legacy.txt`). The list checker refuses it with 685 missing (`cov-install`). | scratch |
| Full legacy build and D1 | the lane's run stopped at 88 of 688 (`/private/tmp/vrai-577-a3/b0/src/legacy_all.log`); Ops runs `ops/ops_g8.sh` | OPS-94, not run yet (G8) |

Ops commands. The scripts are under `/private/tmp/vrai-577-a3/b0/`: `build.sh` is in `src/`, and `ops_g8.sh` is in `ops/`.
Their SHA-256 prefixes are:

- `build.sh` `98aed3b668bdd1a6`: the sealed install and both packet
  directories;
- `ops_g8.sh` `744c4ac1c4ee964d` (with `ops_g8_order.py`
  `8cb34111805153ca`), queued as OPS-94. It does four things:
  - verifies the cd26ecc94 checkout, `claude/b0-dep-audit` at
    `fc94282d8`, the installation pin and manifest, and both packet
    directories;
  - compiles all 707 legacy modules and their closure (700 modules) into
    a fresh clone of the installation's module tree, stopping on the
    first error;
  - prints `G8 BUILD OK`;
  - runs D1 on both packets with `b0-v1-source.conf`. Pass means that
    each run's only failure is "no reviewed inventory" (G9).

```
cd formal/experimental/f0029   # claude/b0-statement-audit
just experimental-statement-audit-b0 $RUNNER <build> <out>   # expect B0 STATEMENT AUDIT PASS
cd formal/experimental/b0dep   # claude/b0-dep-audit at fc94282d8
python3 -B dep_audit.py audit $RUNNER <packet>:<merged> b0-v1-source.conf <out>   # ops_g8.sh runs this
just experimental-b0-dep-controls $RUNNER <m82-family-modules> <out>   # expect CONTROLS PASS
```
