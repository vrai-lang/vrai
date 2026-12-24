# Wave 16I: strengthening from counterexamples to induction (#667)

Branch `codex/fe-w16-i-synthesis`, from `d89657cd6`. **Not independently reviewed.** Only files of `v11_sym/synthesis/` differ, and
nothing here is trusted. `README.md` has the method, the measurements and the limits.

| Commit | What |
|---|---|
| `af19e7929` | The generator, frozen here with digest `61d113a128380b1b`, before `transfer` was run in any form |
| the next one | The controls and the recipes |
| the one after | The proposals, the receipts and these pages |

## Acceptance

| Asked for | Result |
|---|---|
| Unchanged `weak.py` and `diagnose.py`, premature commit | 2 refused, 9 diagnoses, `violation` replayed by the kernel |
| One recovery without the template | `voucher_transaction::transfer`: `safe` with seed 1. Two of five other seeds run out of budget |
| One open over-cap model with a classified result | `boulanger::three_procs`: `open`. 3 clauses, then a branch without a witness |
| Null CTI, stale graph, false start blocker, corrupted certificate, exhausted budget | Controls `silent`, `stale`, `blockers`, `corrupted`, `exhausted` |
| Under 2 GB | 1,298 MB at most |
| Only this directory, and the pins | `just scope` is empty. `v11/pins.py`: 33/33 inputs and 2/2 signed inventories unchanged |

## For the review

- The author saw `templates/two_phase_commit.spock` before the design. The generator is kept from it by code, its author was not.
- `transfer` differs from `cancel` in constants only, so it is a weak holdout.
- `final` in `synth.py` runs `Model` of the unchanged `prove.py`, through a subclass that checks the digest of the graph and has a hook
  for the `corrupted` control. It sets `JOBS` and `SECONDS` for its own process. No source of the checker is changed.
- The digest covers `synth.py`, `language.py`, `limits.py` and `Probe.lean`. It says nothing of the built program, so build it first.

## Open

- Use `nearby` and `alive` after a null CTI as well, and make the limits near the writer repeatable. Both change the generator, so they
  need another holdout, better one from another protocol.
- `boulanger::three_procs`: the branch where process 1 in `E2` takes the last process out of `unchecked`.
