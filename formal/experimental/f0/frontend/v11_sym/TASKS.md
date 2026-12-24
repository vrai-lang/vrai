# Wave 11A: symbolic induction, handoff 2 (step properties)

Branch `codex/fe-w11-a-sym`. 11B's `e233f1d4e` is merged in `56ce7a861`, and `v11/` and `statement_v11/` are as 11B left
them. **Not independently reviewed.** The new trusted code is `SymEdge.lean`, `Table.steps` and `Move.pin` in
`SymTotal.lean` and `SymFrame.lean`, `covers` and `insideI` in `SymInduct.lean`, and `Hint.steps` in `SymStart.lean`.

## For 11C: the over-cap model with step properties

`spock/specs/coffee_can.spock`, model `thousand_beans`, 501,500 states by arithmetic (all cans with 1 to 1,000 beans, and
all of them are starts). The finite cap is 2,000. No start and no state is listed.

```lean
theorem result : StepStatementV11.Claim graph model (.Projected ("fairness", 5) [("properties", 6)]) []
    (some ⟨4, ["monotonic_decrease", "loop_invariant"]⟩) (pendingOf graph model) (.safe)
```

- **Proof root**: `result` in the generated `Proof.lean`, by `StepStatementV11.claim` of `F0.V11.Sym.safeS`. The audit is
  ``auditSym `result ([...] ++ edgeNeeds) "result"`` in `ProofAudit.lean`.
- **Row of `targets.tsv`**: exclusions `fairness@5,properties@6`, hint `hints/coffee_can.spock::hint_thousand` (one
  predicate, that a can has 1 to 1,000 beans), options `edges=4 pin=1001`, `each` 1.
- **Options**: `edges=N` covers the `step_properties` at entry N of the model, which then is not in the
  exclusions. The coverage that `claim` takes still lists the setting, as 11B's statement asks. `pin=N` lets the
  writer take an integer cell value by value, up to N values.
- **Command**: `just prove-some BUILD OUT LEAN DUMP WRITER coffee_can::thousand_beans`.
- **Cost**: 30.6 CPU s, of which 0.2 s for the writer. Peak 1705 MB in one process, in `Edge0`. 7 theorems, a certificate of 23 KB.
- **Audit output**:

```text
result: 9614 constants (0 banned), 1164 imports (0 banned)
AUDIT result: axioms [propext, Classical.choice, Quot.sound], legacy 0/0, search 0/0
HINTS result: 0/0
SYMBOLIC result: closures 0
```

- **Modules for the cache lists**: `SymEdge` is new and imports `V11StepQuote`. A proof also imports
  `StepStatementV11`. `cli/check.py` and `cache_build.py` do not know them, and they are 11C's files.
- `hundred_beans` (5,150 states) is proved the same way. `three_thousand_beans` is in `open.tsv`: one theorem passes 2 GB.

### Failing mutants

`just edges BUILD OUT LEAN DUMP WRITER`, 25 controls. Four of them break the source of `thousand_beans`:

| Mutant | Property that breaks |
|---|---|
| `monotonic_decrease` asks for two beans less | `monotonic_decrease` is false |
| `loop_invariant` compares the black beans | `loop_invariant` is false |
| `monotonic_decrease` divides by zero | `monotonic_decrease` faults |
| `pick_same_color_white` takes one white bean and adds a black one | `monotonic_decrease` is false |

For each the writer refuses and names the property, and the kernel proves in `Mutant.lean`:

- `starts`, `steps`, `properties`: the starts, the states and the binding of the table still pass.
- `broken`: the check of the steps refuses the certificate of the real source.
- `allowed`, `taken`, `breaks`: a step of the model from a state of the invariant breaks the property.
- `never : ∀ t, edgeCheck context hint judged.properties t = false`: no certificate passes for this hint.

This is not a `.stepViolation` claim, and nothing here says that the model is refuted. The other controls are 11 small models
of `v11/controls/step_props.spock` (4 proved, 7 refused at the property that the engine reports), 7 proof files
that must not compile and 2 roots that the audit must refuse.

## All targets with this checker

| Target | Scope | States | CPU s | Peak MB | Theorems |
|---|---|---|---|---|---|
| `voucher_transaction::redeem` | full | 4199 | 364.7 | 1293 | 198 |
| `voucher_transaction::cancel` | full | 4199 | 385.6 | 1295 | 198 |
| `voucher_transaction::transfer` | full | 4197 | 395.9 | 1292 | 196 |
| `nbacc_ray97::two` | full | 3016 | 177.8 | 1134 | 165 |
| `fifo::three_messages` | full | 3864 | 7.5 | 600 | 5 |
| `coffee_can::thousand_beans` | projected, step properties covered | 501500 | 30.6 | 1705 | 7 |
| `acp_sb::three_participants` | projected | 54944 | 12.7 | 1058 | 4 |
| `acp_sb::decision_reached_no_fault` | projected | 54944 | 13.0 | 1061 | 4 |
| `acp_sb::ac5` | projected | 54944 | 12.8 | 1065 | 4 |
| `stock_ledger::large` | full | 70001 | 6.2 | 557 | 4 |
| `chameneos::four` | full | 34534 | 47.9 | 1177 | 20 |
| `simple::eight` | full | - | 14.4 | 994 | 8 |
| `simple_regular::eight` | full | 277726 | 51.3 | 997 | 42 |
| `ewd998::small` | projected | 1520618 | 69.1 | 1314 | 22 |
| `ewd998::small_live` | projected | 1520618 | 68.8 | 1314 | 22 |
| `ewd998::four` | projected | 219000000 | 247.4 | 1651 | 60 |
| `ewd998::five` | projected | - | 724.1 | 1927 | 162 |
| `bakery::two_procs` | full | 655200 | 176.0 | 1455 | 63 |
| `voucher_transaction::issue` | projected | 4199 | 418.7 | 1310 | 198 |
| `coffee_can::hundred_beans` | projected, step properties covered | 5150 | 9.7 | 799 | 5 |

The first five are the Full restorations. All ran in one pass with `JOBS=5`. The limits are 1,800 CPU seconds for a target
and 2,000 MB for a process, and `ewd998::five` is close to the second one.

## Checks

| Check | Result |
|---|---|
| `just prove` | 20 of 20 `safe` |
| `just edges` | 25 passed |
| `just controls` | 227 passed, 27 of them new, for step properties and `Move.pin` |
| `just toy` | both sizes proved and audited |
| `just weak` | 2 weak hints refused |
| `just diagnose` | 9 as expected |
| Audits | 20 roots: `propext`, `Classical.choice`, `Quot.sound`; 0 banned constants or imports, 0 hints, 0 state sets |
| `v11/pins.py` | 33/33 inputs and 2/2 signed inventories unchanged |
| `git diff e233f1d4e -- v11 statement_v11` | empty |

## Next

- Independent review of the trusted code named above.
- A rule for the remainder of a linear form would replace `pin` on `coffee_can` and might close `three_thousand_beans`.
- Models with `step_constraints` still have no symbolic proof.

---

# Handoff 1

Branch `codex/fe-w11-a-sym`, from `e72a6f24d`. Not rebased onto the Wave 11 base. The independent review of `f8984ec79` said
READY, with no blocking finding.

## Targets

Every one is a `SourceStatementV11.Claim` by `Sym.safe`, with no state listed. The states are the counts of an
engine, for comparison. The limits are 1,800 CPU seconds for a target and 2,000 MB for a process.

| Target | Scope | States | CPU s | Peak MB | Theorems | Certificate KB | Generated Lean lines |
|---|---|---|---|---|---|---|---|
| `voucher_transaction::redeem` | full | 4199 | 426.6 | 1294 | 198 | 465 | 463 |
| `voucher_transaction::cancel` | full | 4199 | 408.6 | 1293 | 198 | 465 | 463 |
| `voucher_transaction::transfer` | full | 4197 | 386.9 | 1290 | 196 | 457 | 461 |
| `nbacc_ray97::two` | full | 3016 | 178.8 | 1133 | 165 | 1573 | 395 |
| `fifo::three_messages` | full | 3864 | 8.4 | 600 | 5 | 24 | 95 |
| `voucher_transaction::issue`, stretch | projected | 4199 | 401.1 | 1308 | 198 | 465 | 463 |

The 12 older targets were proved again with this checker and are still `safe`. The largest is `ewd998::five`, with
793.5 CPU seconds and 1924 MB. `results.tsv` has all 18. `issue` ran by itself, the other 17 in one run.

## Generated and handwritten

- By hand for the vouchers: `templates/two_phase_commit.spock`, 18 lines without comments, once for all four models.
- By hand for `nbacc_ray97::two` and `fifo::three_messages`: no predicate. One option each (`cap=8`, `seq=3`).
- By hand for every target: one row of `targets.tsv`.
- Generated: the hint model, the certificate and the Lean files of the table.

## Hold-out: `voucher_transaction::transfer`

- The checker, writer, runner and template were committed as `96ed057c315f9e1780f8fd239493292c7e5cff87` before `transfer` was tried.
  `targets.tsv` had no row for it, and the commit message says that it had not been run.
- The only change after that was its row in `targets.tsv`. **Checker edits: none.** Template edits: none.
- The first attempt gave `safe`, Full, with one audited root: 371.2 CPU seconds, 1,290 MB.
- The SHA-256 of all `Sym*.lean`, `prove.py`, the template and the compiled writer were the same before and after,
  and again after the full run. For example `SymSound.lean` 8efb561e33fb6fea, `SymEval.lean` 05aea4fd56f0cdeb,
  template b7ee7abc40bdbd76. `git diff 96ed057c3 -- '*.lean' prove.py templates` is empty.
- The template was written with `transfer` in mind: it was known that `before()` survives a commit there. The
  hold-out shows that nothing had to be tuned after a run, not that the target was unknown.

## Checks

| Check | Result |
|---|---|
| `just controls` | 200 passed, 30 of them new, for sets and sequences |
| `just toy` | both sizes proved and audited |
| `just weak` | 2 weak hints refused |
| `just diagnose` | 9 as expected: 2 CTIs of safe models outside the full invariant, 6 template mutations, 1 unsafe model that stays `open` |
| Audits | 18 roots: `propext`, `Classical.choice`, `Quot.sound`; 0 banned constants or imports, 0 hints, 0 state sets |
| `v11/pins.py` | 33/33 inputs and 2/2 signed inventories unchanged |
| `v11/pins.py e72a6f24d formal/experimental/f0/frontend/v11_sym` | only files of this lane differ |

## Next

- Independent review of `Sv.pick` and its rules (`SymValue`, `SymEval`, `SymSound`, `SymFrame`). They are trusted.
- Rebase onto the Wave 11 base when Wave 10 lands, then run `just prove` again.
- `boulanger::three_procs` and `ewd998::six` are still open, as the README says.
