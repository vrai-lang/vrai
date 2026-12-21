# Shared fragment census inventory v1 (#606)

Proposed interface for the experimental hosted census. The classifier owner
defines the grammar, eligibility, blockers, opportunity scenarios and
interpretation. CI supplies verified inputs, partitions the work and counts
the returned decisions. The #605 B0 comparison retains its own freeze.
An eligibility result never establishes certification.

## Population and key

Reuse the [#586 inventories](../../baseline/README.md#snapshots) verbatim.
The primary population is `current` (294). Report `pinned` (264 historical)
independently. The unique key is the tuple `(snapshot, entry, model)`.
Use the original strings, including the full relative entry. Check the
snapshot revision, inventory digest and each identity's `source_sha256`
against #586. Check every graph file's bytes before classification.

## Producer boundary

Proposed module in the classifier owner's tree,
`ci/experimental/b0-compare/census.py`. It exports two deterministic
functions. Neither writes files nor needs repository or network access.

* `catalog()` returns the catalog object below. Use stable, lowercase
  identifiers composed of letters, digits, hyphens and underscores. The
  values describe each rule, scenario or blocker. State the base and
  extension set for each marginal or combined scenario. Supply at least
  one limitation. The classifier owner chooses which claims are exact.
* `classify(snapshot, identity, files)` receives the snapshot name, the
  unmodified #586 identity object and a dictionary from graph path to
  verified file bytes. Return the three fields shown under **Decision**.
  CI attaches the identity fields. Omit no identity, including load failures.

**Catalog** (illustrative only)

```json
{
  "exact": {"b0": "Eligible under the frozen static B0 rule"},
  "opportunities": {"example": "Estimated additional reach for a specified extension over B0"},
  "blockers": {"example-blocker": "A classifier-defined obstruction"},
  "limitations": ["A static match does not predict resource use."]
}
```

**Decision** (illustrative only)

```json
{
  "exact": {"b0": false},
  "opportunities": {"example": null},
  "blockers": ["example-blocker"]
}
```

Each decision map must contain exactly the corresponding catalog keys.
Use JSON `true` for a match, `false` for an evaluated nonmatch and `null`
for unknown. Unknowns are reported separately and never treated as zero
eligible. An empty catalog section means no measurements of that kind.
The same identifier cannot label both an exact and an estimated measure.

Return distinct blocker identifiers from the catalog in sorted order.
Multiple blockers may overlap. CI counts exact combinations and individual
frequencies. It never equates the first failed clause with a complete
blocker set. A marginal or combined opportunity needs its own explicit
decision from the classifier. CI does not infer one by removing blockers,
summing overlapping sets or subtracting unrelated totals.

For #606 the catalog should cover B0, proposed B1, finite sets and maps,
atomic domains, enums, quantification, deadlock, assumptions, fairness and
the chosen combinations. Describe any unmeasured scope in the limitations.
Keep provisional grammar estimates out of exact counts.

## One inventory on disk

Each shard and the complete inventory have the same JSON fields. Only
the assigned subset of `identities` changes. The CI transport receipt binds
the slot, plan, installation of the classifier and workflow attempt outside
the inventory, so changing the partition cannot change the complete bytes.

| Field | Value |
| --- | --- |
| `schema` | `vrai.fragment-census/1` |
| `revision` | Full Git commit of the measured checkout |
| `classifier_sha256` | SHA-256 of the pinned classifier input manifest |
| `snapshots` | Object keyed by snapshot, each with `revision`, `inventory_sha256` and `count` |
| `catalog` | Classifier catalog above, identical in every shard |
| `identities` | Array ordered by snapshot, entry and model |

Each identity contains `snapshot`, `revision` (source snapshot commit),
`entry`, `model`, `source_sha256` and the three decision fields.
Use UTF-8 JSON with sorted object keys, ASCII escapes, compact separators
and a single trailing newline. No duplicate object keys, extra fields,
nonfinite values, raw source, local paths or environment data.

Aggregate only a complete disjoint partition from one revision, classifier,
catalog and run attempt. Reject missing, duplicate, unexpected, stale or
misassigned rows and shards. For every measure in each population publish
the matching identities and counts for true, false and unknown. Each
triple must sum to that population. Present exact eligibility and estimated
opportunities in separate tables. Retain the catalog, limitations, input
pins, plan, inventory and output digests for reproducible reporting.

## Hosted operation

The **Experimental fragment census** workflow accepts a
manual dispatch only. Select a revision containing the agreed producer
and the CI consumer together. No added secrets are required. The job
checks the whole producer directory against that commit before import.
`classifier.json` maps its relative file names to SHA-256 digests.
The classifier digest covers the canonical bytes of that manifest,
including the trailing newline.

Three GitHub-hosted Linux jobs each run `just census-controls` and
`just census-shard`. Sorting by the full key and taking every third row
gives each job 98 current and 88 historical identities. The artifact
name binds the run, attempt, SHA-256 of `plan.json`, zero-based slot
and SHA-256 of the shard inventory. `just census-aggregate` rebuilds
the expected plan from the checkout. If any shard fails or goes missing,
rerun all jobs together. A partial rerun cannot reuse an earlier attempt.

The final artifact retains `inventory.json`, `classifier.json`,
`plan.json`, `summary.json`, `report.md`, `receipts.json` and
`SHA256SUMS` for 30 days. At a fixed commit and partition, compare
the first five files across runs. Receipts record attempt-specific
artifact names, so their digest changes too. The per-shard artifacts
expire after seven days. Only the fixture controls run locally.
