# Refusal ledger (#536)

One entry for every request occurrence of each corpus inventory of [`ci/baseline`](../baseline),
so a first refusal in a model cannot hide another unsupported request and no request leaves the
accounting unnoticed. The two snapshots (pinned 751 occurrences, current 817) are ledgered
separately and never pooled.

An occurrence is `(snapshot, identity, source digest, kind, index)`. Two equal requests are two
occurrences. Each gets exactly one disposition, with no default:

| Disposition | Meaning |
| --- | --- |
| `certified` | the accepted classifier ([#581](../../formal/experimental/scope)) admits the whole input and the occurrence is an invariant or assumption. Basis `classifier_admitted`: this is the classifier's verdict, not a retained engine result. |
| `refused` | an invariant or assumption of an input the classifier refuses. It carries a typed reason (the occurrence's own element refusal, else the input's first refusal), the input's first refusal, and the number of failing sites. |
| `out_of_scope` | a kind the finite classifier does not read: step properties, temporal properties, inductive strengthenings, rankings, refinements. Each family is registered in [`model.py`](model.py) with its reason, owner and exit test. |

[`ScopeSites.lean`](../../formal/experimental/scope/ScopeSites.lean) runs the classifier once per
snapshot and writes every failing site in catalog order plus each request element's own verdict.
[`ledger.py`](ledger.py) joins that to the inventory. An identity whose classifier output is
missing, or an in-scope input that holds an out-of-scope kind, stops the build.

## Failure modes

`ledger.py check` rejects, with the failure named:

* `dropped`: an inventory occurrence with no entry;
* `duplicated`: an occurrence with more than one entry. Entries are parsed as a list, so a
  repeated line is not collapsed by a JSON object;
* `silently_filtered`: every occurrence of a kind or of an identity is missing, or an
  out-of-scope entry names no registered family;
* `anchor`: the inventory is not the one pinned in [`anchors.py`](anchors.py) (digest, identity
  count and per-kind totals), so an inventory corrupted together with its ledger is caught;
* `stale`, `altered`, `foreign`: an entry from other sources, naming another request, or outside
  the inventory.

[`test_ledger.py`](test_ledger.py) holds a control for each, run against both real inventories.

```sh
just test
just check
just verify DUMP RUNNER SCOPE_OUT OUT
```
