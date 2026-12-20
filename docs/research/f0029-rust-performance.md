# Rust overhead of experimental engine-linked capture (#585)

**Both ordinary Rust gates passed.** The feature-enabled build showed
a small recurring idle cost. Active capture added 758–843 ms in median
wall time across hosts and models, of which the engine timer accounted
for less than 1 ms. These measurements do not establish a budget for
end-to-end certification.

The comparison fixes main at `f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c`
and the candidate including tcommit at `76dbf07fb58e51514da399ae7a1041ac8e57c8c4`.
All timings use locked release builds with Rust 1.97.1 on GitHub-hosted
Linux x86-64. No Lean runs in these comparisons. They measure the Rust
portion of the F0029 driver and leave kernel integration to #553.

## What the three comparisons measure

* **Ordinary** compares the default candidate build with the default main
  build. Both omit the experimental feature.
* **Idle** compares the candidate built with `experimental-rust-evidence`
  against the default candidate, both running an ordinary check.
* **Capture** runs the enabled binary with the strict opt-in flags against
  the same binary running the same plain VM profile without capture.
  Both arms disable packing, SROA and flattening. The unsealed parent
  collects the actual child report, freezes and exports inputs, stages
  and checks the packet and rechecks custody. It must exit 15 with no
  evidence or claim. The embedded engine exit remains 0 or 12.

The candidate's `b3-perf` recipe builds three binaries and runs its own
smoke comparisons. The extension reuses those binaries and its `measure`
function for fresh local, uncached, single-worker processes. The workflow
compares the lockfile and fixture bytes first. Every timed report must
match the pinned main report including the outcome, counters, depth
histogram and entire trace. Only elapsed seconds are removed. For the
plain VM pair, both reports must use the plain seen set. The arm with
capture never substitutes an ordinary run for a missing engine report.

| Source and model | Engine exit | Distinct | Generated | Depth | Result |
|---|---:|---:|---:|---:|---|
| lost_update.one_proc | 0 | 3 | 3 | 3 | OK |
| lost_update.two_procs | 12 | 12 | 13 | 5 | Five states to `State::no_lost_update` |
| tcommit.three_rms | 0 | 34 | 94 | 7 | OK |
| kvstore.three_keys | 0 | 2,641 | 28,585 | 9 | OK, ordinary and idle only |

Each contrast in the extension has one warm-up per arm followed by 24 paired differences
(treatment minus control). Every round includes two more fresh processes
running the control binary. The order alternates within pairs and the
two pairs swap position every two rounds. The **noise floor** is the
22nd smallest of the 24 absolute control/control differences, an empirical
single-pair p90. Even a shift below it can be systematic. It is neither a
confidence bound on the median nor a pass threshold.

## Fresh capture measurements

[Run A on Intel Xeon 6975P-C](https://github.com/vrai-lang/vrai/actions/runs/50637075508)
and [run B on AMD EPYC 9V74](https://github.com/vrai-lang/vrai/actions/runs/50639509863)
used Ubuntu 24.04 and Python 3.12.3. The release binary hashes matched
between the two independent builds for each arm. The 11 normalized reports
also matched across machines. Each report was checked against all 96 timed
processes for that row on that host.

The cells below are **paired median wall change / noise floor** in ms.
The ordinary changes varied with the runner. Enabling the feature but
leaving it idle cost 0.032–0.277 ms across these small checks. All eight
idle medians were positive (1.2% to 5.9% by median paired ratio), with
148 of 192 pairs slower. Each median was smaller than its A/A p90.
The corresponding engine timer changes were +0.005 to +0.116 ms.
Peak RSS for ordinary and idle arms stayed within 0.6 MiB of their controls.

| Model | Ordinary A | Ordinary B | Idle A | Idle B |
|---|---:|---:|---:|---:|
| one_proc | −0.004 / 0.158 | +0.110 / 0.119 | +0.045 / 0.087 | +0.183 / 0.214 |
| two_procs | −0.002 / 0.104 | +0.084 / 0.141 | +0.044 / 0.247 | +0.174 / 0.203 |
| three_rms | −0.031 / 0.135 | +0.086 / 0.215 | +0.032 / 0.098 | +0.117 / 0.131 |
| three_keys | +0.123 / 0.524 | +0.225 / 0.597 | +0.277 / 0.655 | +0.246 / 0.699 |

### Active capture

All 144 active pairs exceeded the corresponding A/A p90 for both timers.
The columns give paired medians, ranges and MAD in ms. Peak RSS rose from
21.0–21.3 MiB to 257.2–257.5 MiB. Absolute times vary materially by host.

| Model | Run | Wall change [min, max] | Wall MAD | Wall noise | Engine change [min, max] | Engine MAD | Engine noise |
|---|---|---:|---:|---:|---:|---:|---:|
| one_proc | A | +758.07 [741.65, 778.93] | 3.84 | 0.615 | +0.405 [0.317, 0.483] | 0.036 | 0.057 |
| one_proc | B | +841.53 [834.76, 852.57] | 1.54 | 0.559 | +0.593 [0.443, 0.743] | 0.046 | 0.080 |
| two_procs | A | +761.95 [748.21, 780.26] | 3.12 | 0.425 | +0.409 [0.344, 0.530] | 0.030 | 0.069 |
| two_procs | B | +836.23 [828.99, 850.36] | 3.86 | 0.563 | +0.605 [0.455, 0.724] | 0.044 | 0.119 |
| three_rms | A | +763.11 [750.45, 823.05] | 5.02 | 0.473 | +0.494 [0.414, 0.895] | 0.055 | 0.087 |
| three_rms | B | +842.99 [834.18, 867.69] | 4.10 | 0.588 | +0.718 [0.576, 0.949] | 0.075 | 0.170 |

Most of the added time falls outside the engine timer. For tcommit,
subtracting the engine timer from wall time within each process and then
pairing gives +762.59 ms on A and +842.16 ms on B. This includes the
extra process, export, input and tool hashing, serialization, staging and
rechecks. The experiment cannot isolate these costs individually or
predict how they scale with larger captures.

## Ordinary checks against pinned main

[Paired run 50637263530](https://github.com/vrai-lang/vrai/actions/runs/50637263530)
passed on both backends. Each used its own Ubuntu 24.04 runner and 12 GiB
container, one worker, one warm-up per arm and five alternating pairs.
The JIT ran on AMD EPYC 9V74 and the VM on Intel Xeon Platinum 8370C.
The original registry returned `manifest unknown` before checkout. The
successful run pulled the identical Ubuntu manifest by digest from
`mirror.gcr.io`. Both runner builds produced matching hashes per arm.

For each backend all 14 weekly models matched on outcome, distinct and
generated states, depth and trace. All 42 RQ1 variants matched on verdict,
exit, distinct, generated and depth between arms. The table uses the
geometric mean of candidate/main median ratios. Eligible weekly cases
have main wall medians of at least 250 ms. The gate allows at most a 5%
increase in this mean. RQ1 uses the engine timer. MAD here is the median
across cases of the MAD of paired percentage changes, in percentage
points. This describes dispersion without an independent A/A control.

| Suite | JIT cases | JIT change | JIT MAD | VM cases | VM change | VM MAD |
|---|---:|---:|---:|---:|---:|---:|
| Weekly wall | 14 | −0.240% | 0.498 | 14 | +0.147% | 0.317 |
| Eligible wall | 10 | −0.024% | 0.498 | 11 | +0.244% | 0.421 |
| RQ1 engine | 42 | −0.424% | 1.112 | 42 | +0.012% | 0.738 |

Weekly peak RSS geometric means changed by −0.9% on JIT and +0.3% on VM.
Below, each cell is the median [min, max] ± MAD of the five paired
wall changes in percent. Tcommit's short JIT checks were particularly
noisy. The per-variant RQ1 ranges and MAD are in each artifact's
`report.md` and `noise.json`.

| Weekly model | JIT | VM |
|---|---:|---:|
| tcommit | −0.15 [−32.66, +47.25] ± 32.51 | −0.34 [−0.68, +0.02] ± 0.21 |
| two_phase | +0.09 [−0.57, +0.31] ± 0.22 | −0.28 [−0.57, +0.05] ± 0.29 |
| paxos_tiny | −2.16 [−3.09, +2.71] ± 0.92 | −0.27 [−2.23, +0.02] ± 0.29 |
| vote_proof | +0.31 [−0.03, +10.04] ± 0.33 | +0.09 [−1.77, +1.15] ± 0.18 |
| game_of_life | +0.09 [−0.37, +1.21] ± 0.43 | +0.23 [−0.85, +1.99] ± 0.15 |
| paxos_small | −0.40 [−0.69, +1.54] ± 0.29 | +0.61 [−3.38, +2.62] ± 1.00 |
| bakery | +0.45 [−1.50, +3.24] ± 1.39 | +0.24 [−0.10, +1.01] ± 0.34 |
| lamport_mutex | −0.46 [−0.96, −0.18] ± 0.06 | +0.17 [−0.24, +4.28] ± 0.08 |
| multi_paxos | +0.08 [−5.27, +1.10] ± 0.88 | −0.25 [−0.87, +1.90] ± 0.62 |
| sailfish | −0.04 [−0.28, +0.45] ± 0.24 | +0.47 [−0.67, +1.18] ± 0.71 |
| paxos_commit | −0.99 [−7.03, +0.77] ± 0.88 | −0.49 [−2.48, +0.07] ± 0.48 |
| cf1s_folklore | −0.14 [−0.82, +2.09] ± 0.30 | −0.33 [−0.98, +1.78] ± 0.66 |
| slush | +1.44 [−3.95, +2.61] ± 1.17 | −0.06 [−0.90, +1.29] ± 0.42 |
| boulanger | −0.12 [−1.78, +0.44] ± 0.56 | −0.04 [−0.10, +0.71] ± 0.07 |

## Stock Spock comparison

[spock-perf run 50636526396](https://github.com/vrai-lang/vrai/actions/runs/50636526396)
passed the independent exact-search gate. All four arms agreed in 28
model/worker combinations (14 models, one and four workers, three
repeats). Compared with stock Spock 0.18 at `59c04aa3b`, the candidate's
geometric mean wall time changed by +0.8% across all 28 and −1.53% across
the 19 with stock medians of at least 250 ms. The all-case RSS geometric
mean changed by −18.0%. Stock and the historical Vrai arm at `9f399e333`
serve a separate comparison from the main pin.

## Reproduction

From a checkout of the measurement branch, `just b3-hosted` dispatches
the B3 experiment, the paired JIT/VM workflow and the stock gate. For a
second B3 run use `just b3-hosted-repeat`. The optional arguments to
`b3-hosted` select the measurement ref and a candidate ref at the pinned
commit. The workflow stores build provenance and sample
data. Download the B3 artifact and run `just b3-pairs-report DIRECTORY`
to regenerate its tables from `samples.json`. Each includes the arm
medians, paired median, range, median absolute deviation (MAD), p90
noise and maximum process RSS. RSS comes from `wait4` for the CLI.
Concurrent memory across the process tree was not measured.
