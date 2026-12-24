# Refusal ledger (#536)

One entry for every request occurrence of each corpus inventory of [`ci/baseline`](../baseline),
so a first refusal in a model cannot hide another unsupported request and no request leaves the
accounting unnoticed. The two snapshots (pinned 751 occurrences, current 817) are ledgered
separately and never pooled.

An occurrence is `(snapshot, identity, source digest, kind, index)`. Two equal requests are two
occurrences. Each gets exactly one disposition, with no default. A result row that contradicts the classifier stops the build: a certification of an occurrence it does not admit, or an unsupported, load or verifier failure of one it admits.


| Disposition | Meaning |
| --- | --- |
| `admitted` | the accepted classifier ([#581](../../formal/experimental/scope)) admits the whole input and the occurrence is an invariant or assumption. No retained verdict is joined: admitted, unverified. |
| `certified` | admitted, and joined by occurrence identity to a retained engine verdict (an engine certificate or checked proof) in the #586 result rows. It records the row's outcome and verdict. |
| `refused` | an invariant or assumption of an input the classifier refuses. It carries a typed reason (the occurrence's own element refusal, else the input's first refusal), the input's first refusal, and the number of failing sites. |
| `out_of_scope` | a kind the finite classifier does not read: step properties, temporal properties, inductive strengthenings, rankings, refinements. Each family is registered in [`model.py`](model.py) with its reason, owner and exit test. Each occurrence also records its evidence: `request` when the classifier refused a request entry of that kind (a strengthening, for inductive), or `inherited` when the setting comes from a base model, which the classifier does not read, and it refused the input at its base. Anything else stops the build. |

[`ScopeSites.lean`](../../formal/experimental/scope/ScopeSites.lean) runs the classifier once per
snapshot and writes every failing site in catalog order plus each request element's own verdict.
[`ledger.py`](ledger.py) joins that to the inventory, and `ledger.py check` recomputes every disposition from the classifier output and any rows. An identity whose classifier output is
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

## Report

[`report.py`](report.py) counts, from every failing site, the families the issue asks to tell
apart: the first refusal of each identity, inheritance (based models), models with no requests,
request entries refused by key (symmetry, refinement, fairness, constraints and the rest), and
deferred constant initializers by declaration and unsupported source rule. It is committed per
snapshot as `snapshots/*.report.json` and rebuilt by `just verify`. Effects are not separated:
the classifier refuses them as declarations, which the report does not split further.

## Temporal reconciliation

[`temporal.py`](temporal.py) meets every pinned `properties` occurrence with one diagnostic of
[research/translation-gaps](../../research/translation-gaps) and back (151 requests), commits the
pairing per occurrence in `snapshots/pinned.temporal.jsonl` so a swap is a difference, and holds
the anchored outcomes: 55 established, 25 unchecked, 6 unknown, 65 unsupported, of which 41
translator requests across 33 models. Unnamed formula shapes and singleton operators keep the
historical reason as their typed diagnostic.

`just mutants` applies each mutant of [`mutants.py`](mutants.py) to a scratch copy of `ledger.py`, `temporal.py` or `report.py`, disabling one check or count, and requires `test_ledger.py` to fail. It prints the number of mutants when all are red.

```sh
just test
just check
just verify DUMP RUNNER SCOPE_OUT OUT
```

## Open

Effect exclusions are not yet separated from other declaration refusals; that is follow-up work for #536.
No retained engine rows are joined yet, so no occurrence is certified.
