# Experimental F0 source induction (#557)

This proof-only pilot sits on Pillar 1 at `93b932d3d`. It uses the synthetic
Surface graphs from `139a40278` with extra negative controls. The intended
consumer is a future experimental certification driver. This directory
changes no installed behavior, receipt or reviewed statement.

## Proof boundary

The selected model is `probe`, with one `State.x : Int`, a literal start,
an equality guard, and one record write per arm (literal or checked addition
of a literal). A branch can call one closed action helper. Ordered invariant
requests compare the field with literals using >=, <= and !=. Deadlock
checking is enabled. The third request is an ordinary invariant. Separate
strengthening, parser correspondence and ordinary checker acceptance are
outside this experiment.

* F0Fragment reads the actual loaded frame. Successful extraction proposes
  a program. F0Discharge also requires the kernel to check the initial list,
  open step equation, record storage and ordered predicate equations against
  that same source. Unsupported shapes can fail extraction or this bridge.
* F0Obligations generates five arithmetic goals per positive graph, one
  initial conjunction plus definedness and preservation for each branch.
  Only defined results create successors. Definedness itself is mandatory.
  Ordered slot agreement and a nonempty, fault-free singleton step discharge
  local diagnosis generically. F0Induction is unchanged from the probe.
* F0Pilot applies one tactic to both graphs. Normalization inspects the closed
  reader result and omega works over arbitrary integers. No reachable-state
  search or hand-supplied list of admissible values enters either proof.
* F0Controls checks the generated obligation refutations. Without skipOne,
  the else branch takes 1 to 3 and fails physical slot 1. The stronger
  graph's arithmetic obligations transfer to the weak graph's dynamics,
  proving 1 unreachable. Replay rejects the alleged violation. Overflow
  instead fails then-branch definedness at 2 with all predicates holding.
  Replay verifies the step fault along 0 to 2. Both controls run on both
  encodings. An invalid initial 1, unsupported subtraction and a separate
  inductive entry test initialization, extraction and source loading.
* F0Audit rejects unexpected axioms in ten roots. SemCheck is used only by
  the controls for trace replay. The positive path imports no finite checker.

## Reproduction and one local measurement

Run this directory's `probe out lane lean` recipe with a fresh absolute
directory under /private/tmp, the delivery-v2 lane_lean.py path and the
absolute stock Lean 4.37.0 binary. The recipe builds serially with one
worker. All 17 guard processes exited successfully at pressure level 1.
Summed guard wall was 14.827 s, with maximum process peak 488.6 MiB.
The audit reported only propext, Classical.choice and Quot.sound.

For comparison the four positive F0 modules at `139a40278` were separately
rebuilt with the same flags and identical shared dependency artifacts.
The positive rows exclude shared dependencies, controls and audit. Root
measurements exclude imports. Command times include elaboration.

| Measurement | Handwritten | Generated |
|---|---:|---:|
| F0 positive modules | 4 | 7 |
| Summed positive guard wall | 1.416 s | 3.130 s |
| Positive root wall | 0.713 s | 1.514 s |
| Positive root peak | 280.1 MiB | 468.2 MiB |
| Positive root profiler type checking | 346 ms | 218 ms |
| Inline command | 253 ms | 592 ms |
| Helper command | 236 ms | 640 ms |

These are single-run observations on two encodings of one model. The pilot
removes handwritten scalar proof cases at higher total cost on this fixture.
It does not measure scaling or establish coverage on independent models.
