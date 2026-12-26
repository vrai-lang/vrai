# What a declared ranking proves by induction

**No corpus request changes through [check.py](../../formal/experimental/f0/frontend/cli/check.py).**
The four models with `rankings` each declare two entries. The current theorem can
express the second one only. Trying more indices cannot discharge the first.

## Which entries are missing

In [ewd998.spock](../../spock/specs/ewd998.spock), every declaration has two
targets, numbered from zero.

* Entry 0 targets the [refined spec](../../spock/specs/async_termination_detection.spock)
  through `State::as_td`. The mapped behavior must satisfy weak fairness of
  `State::detect_termination`.
* Entry 1 targets the model's `State::liveness`. Once the nodes have terminated,
  the model must eventually detect termination.

Both use one level and the same weakly fair model action, `State::system`.
Fairness of a refined spec is the only refused target shape among the eight
entries. None requires a second level or a second helper.

| Request | Entry 0 | Entry 1 | Recorded CLI result |
|---|---|---|---|
| `ewd998::small_live` | Refused | Readable | Projected induction |
| `ewd998::four` | Refused | Readable | Projected induction |
| `ewd998::five` | Refused | Readable | Projected induction |
| `ewd998::six` | Refused | Readable | Unverified at the state limit |

The final column is the [CLI snapshot](../../formal/experimental/f0/frontend/cli/corpus.tsv)
at `5cf7b7f04`. The three projections leave `rankings` and `refines` open.
Readability alone gives no proof or timing guarantee.

## Selection and proof are separate

[Report.ranks](../../formal/experimental/f0/frontend/cli/Report.lean) picks the
first readable entry when there is no proposal. With a proposal,
[Request.read](../../formal/experimental/f0/frontend/v11_sym/auto/Request.lean)
already considers every index. [Auto.ranks](../../formal/experimental/f0/frontend/v11_sym/auto/propose.py)
tries the readable entries with the available safety certificate and remaining
budget. `Auto.result` can send one successful index to `Report.rankAt` for replay.

[rankSource](../../formal/experimental/f0/frontend/v11/V11Ranking.lean) requires
a unique, listed property of the model. A spec name fails the target check before
the writer sees the rank. `LiveK` requires that exact source reading to succeed.
The kernel can therefore prove [`¬ LiveK`](../../formal/experimental/f0/frontend/v11_rank/RankRefute.lean)
for a rejected target even with a sufficient invariant. This establishes a
reader restriction. The refinement itself can still hold.

[RankingStatementV11.Claim](../../formal/experimental/f0/frontend/statement_v11/RankingStatementV11.lean)
binds one index. Its theorems `others_open`, `properties_open` and `requests_open`
require the corresponding omissions when there are multiple rankings, multiple
properties or pending refinements. Two independent proofs still have those
omissions. The [binary](../../spock/crates/spock/src/source_certificate.rs)
checks the single reported index and the omissions.

## What a statement covering both entries would need

1. Bind each index to its declared target, rank and helper in the same source
   graph and constrained model. Distinguish property targets from refinement
   occurrences. A property proof cannot stand in for a refinement with the same
   rank expression.
2. For a refinement, bind the map and prove its start and step obligations.
   For every weak fairness instance of the spec, prove progress while its action
   stays enabled on the image and no mapped step takes it. Check nonincrease on
   those steps and strict descent on helper steps. Retain the model's fair
   extension and enabledness obligations. See [F0017 §7](../F0017-proof-certificates.md).
   The separate [ranked map experiment](../../formal/experimental/f0/frontend/v11_ranked_map/README.md)
   derives spec fairness from a property ranking. It does not bind the author's
   separate refinement ranking.
3. To report several proofs together, account for every source index and target,
   including any missing, unsupported or failed entry. The statement, receipt,
   audit and binary would need to agree on those omissions. A loop over
   certificates cannot justify dropping an omission from a single-index claim.

## Controls

[The countdown controls](../../formal/experimental/f0/frontend/v11_rank/controls/countdown.spock)
separate three cases. In `two` each index can be checked independently, leaving
both lists open. In `levels` a second level is outside the reader. In `level`
the rank is the constant 1. The helper can take an open job from two units left
to one. Both states still wait for shutdown, so the edge obligation requires
`1 < 1`. Rejecting that rank leaves the truth of the property undecided by that
argument. The [ranking controls](../../formal/experimental/f0/frontend/v11_rank/controls.py)
exercise these cases in `just controls`.
