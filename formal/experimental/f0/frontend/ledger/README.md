# One ledger for Wave 9

[coverage.tsv](coverage.tsv) has one row for each of the 294 identities. `just write` joins it from
the ledgers of the three lanes, and `just check` fails if it is stale. No proof was run to make it.
Each row repeats what a lane established and names the lane.

| Lane | Commit | Ledger | SHA-256 of the evidence manifest |
|---|---|---|---|
| W9-1, search in Lean | `98f8848b4` | [v11](../v11/v11_coverage.tsv) | `dd7e976a94a4eecb2086beed9e46348f32328405f8e2628e716ef9f615ebd1cf` |
| W9-2, states and traces of the engine | `1ef08dce4` | [v11_cert](../v11_cert/v11_cert_coverage.tsv) | `04cf3e96025f01b92f1efbad0b539c0d957b1ef8501a8e18ea311b50274d67e4` |
| W9-3, the CLI | `7820a257d` | [corpus](../cli/corpus.tsv) | see [its README](../cli/README.md#measured-results) |

| Count | Value | Meaning |
|---|---:|---|
| `L9` | **209** | Outcomes that Lean's kernel accepted: 170 safe and 39 violations. 185 from W9-1 alone, 10 from W9-2 alone, 14 from both |
| `F9` | **50** | Those that leave out no setting |
| `C9` | **148** | Conclusions of the CLI, as measured at `7820a257d`. See below |
| `R9` | **39** | Models that v1.1 refuses to read |

The other 46 only load (41) or exhaust memory or stack (5). All 52 outcomes of v1.0.1 hold, each with
a proof of agreement. Where two lanes decided the same model, their outcomes, state counts and
failures are equal, and no conclusion of the CLI contradicts Lean. `merge.py` stops otherwise.

## The cap of 2,000 states

No closure of more than 2,000 states is replayed any more. The column `over_cap` says what that means
for a row:

- `kept`, 38 rows: a closure over the cap that Wave 9 had finished. It counts, and is not run again.
- `deferred`, 45 rows: over the cap and unfinished. It needs a proof that does not list the states.

One row has no outcome although it is not known to be over the cap: `inner_serial::mc`, whose search ran out of
time. The engine counts 195 states.

`states` is `>n` where counting stopped. For six models no lane recorded a count, so
[bounds.tsv](bounds.tsv) has one from `spock check --max-distinct 20000`. It decides only between
`deferred` and nothing.

## What `C9` does not say

The CLI was measured with a cap of 20,000 states and with the admission rules of Wave 8. The merged
CLI differs in two ways, and the corpus was not run again:

- It leaves 20 of the 148 conclusions unverified, because they are closures over the new cap. So 128 of
  them are still within its reach.
- It reads the models that W9-1 admits. What it concludes about them is not measured.

[#655](https://github.com/vrai-lang/vrai/issues/655) tracks a new measurement.
