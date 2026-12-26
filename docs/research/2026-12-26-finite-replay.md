# Finite replay under the hosted limits, 26 December 2026

[Run 51970964382](https://github.com/vrai-lang/vrai/actions/runs/51970964382)
recorded 463 attempts across 294 requests. Five requests stopped at the request limit of 7,000
wall seconds or the attempt limit of 1,800 CPU seconds. None reached audit
in that run. Quicksort's log ends with the failed proposal. Replaying the
input through the driver confirms that its finite route
uses a table of 4,548 states and one temporal property.

[The minimum rule](2026-12-26-minimum-replay.md) in [#980](https://github.com/vrai-lang/vrai/pull/980)
does not settle any of the five. The declared symbolic attempts have no minimum
binding. Of the three finite cases only Quicksort uses a minimum, in range
endpoints. The symbolic proposal stops during discovery and finite replay
does not invoke that rule.

## Whole requests

The baseline is the run at `603c8e3bb`. The Boat runs use the same
[hosted settings](../../formal/experimental/f0/frontend/ledger/justfile)
on Linux, with the library and writers prepared first. The measurements
include all attempts, with the same memory cap and serialized Lean replay.
Whole-request CPU can exceed a single attempt's budget. Request timeouts are
censored measurements. The two sets of runners differ, so use the paired checks
below to isolate the effect of the change.

These five runs use the finite replay patch on `0a90d650c`. Voting and
VoteProof ran after combining the three checks. They have no temporal
predicate. Quicksort ran with both changes. All three use unconstrained
tables. The two symbolic requests exercise neither change.

| Request | Baseline CPU s | Wall s | New CPU s | Wall s | CLI result |
| --- | ---: | ---: | ---: | ---: | --- |
| `voting::three_ballots` | 7337.8 | 7000.454 | 3969.7 | 3717.305 | `verified-full` |
| `vote_proof::three_acceptors` | 7242.4 | 7000.195 | 6113.4 | 5604.974 | `verified-full` |
| `quicksort::three_values` | 7240.3 | 7003.104 | 7776.7 | 7012.595 | Wall limit |
| `bcast_byz::four` | 1936.4 | 1908.012 | 2101.5 | 1886.803 | CPU limit |
| `key_value_store::small` | 1925.1 | 1887.818 | 1999.8 | 1886.711 | CPU limit |

Only Voting and VoteProof reached audit. The ordinary checker agreed with
both finite results. The CLI returned `RefineStatementV11.Claim` receipts for
the original requests, each with the consensus refinement closed. These
measurements do not add entries to the proof ledger.

| Request | States | Baseline replay CPU s at timeout | Replay CPU s | Audit CPU s |
| --- | ---: | ---: | ---: | ---: |
| Voting | 6,752 | 6,885.50 | 3,596.08 | 2.43 |
| VoteProof | 6,962 | 6,887.86 | 5,494.03 | 3.15 |

On Quicksort, sharing only the closure cost 7,577.3 CPU s over 7,000.168 wall s,
including 6,854.86 CPU s of replay before interruption. The full change also
hit the wall limit. That run left no completed finite attempt line, so only
the whole request and the paired measurements below are available.

## Integration with main

I repeated the slice comparisons and controls on `f6224301b` plus this patch.
The constrained case uses the [per-state reductions](2026-12-26-constrained-slices.md)
from that base. The three finite rows above were not timed again in full.
The module generator produced byte-identical unconstrained slices in 30
comparisons spanning five depths, with and without listed step properties
and with zero, one or two temporal predicates.

## Isolating the repeated work

In one Boat sandbox, Lean checked the same states and slot hints using
both the original three commands and `refineslice`. For the temporal checks it
used the same tables with the old and new predicates. The timing
excludes the subject and slot preparation. The path is one third of the way
through the leaves at the indicated depth. The separator state belongs to the
slice as in ordinary replay. These are diagnostic samples, not estimates of
total runtime.

| Request and check | Slice | Separate CPU s | Wall s | Shared CPU s | Wall s |
| --- | --- | ---: | ---: | ---: | ---: |
| Voting closure, steps and map | `0101010101` | 7.32 | 7.49 | 3.91 | 4.05 |
| VoteProof closure, steps and map | `0101010101` | 12.22 | 12.37 | 5.61 | 5.79 |
| Quicksort closure and step checks | `010101010` | 14.63 | 14.85 | 7.99 | 8.15 |
| Quicksort fair continuation | `010101010` | 9.22 | 9.44 | 6.33 | 6.54 |
| Quicksort temporal product | `010101010` | 17.98 | 18.19 | 15.91 | 16.11 |

The three original closure commands put state, step and refinement checks in
separate kernel declarations. Each can reduce the same source program again.
Even without listed step properties, the step check evaluates `Program.look`.
[The new proofs](../../formal/experimental/f0/frontend/v11_cert/README.md#modules)
recover the original premises from one evaluation, then use the successful
closure to avoid rechecking range and invariants in each temporal predicate.

The CLI's `exercise-some` groups `map_slices` and `temporal_slices` check the
joins. Lean rejects a missing raw successor, a repeated subtree and a temporal
proof with only part of the closure. A constrained counter passes with a
step property and a refinement. Breaking either one only on the excluded
step from 70 to 71 makes kernel replay fail with the same table.
