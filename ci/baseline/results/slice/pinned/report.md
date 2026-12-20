# Slice blockers, pinned snapshot (8fa28feb6)

173 of 264 identities are refused by the invariant-only slice (103 files); 9 got past it and 82 do not load.

| capability | identities | files | only blocker |
|---|---|---|---|
| deadlock checking (deadlock = false absent) | 111 | 75 | 15 |
| no invariants | 72 | 41 | 3 |
| assumptions | 62 | 45 | 6 |
| step properties | 47 | 30 | 1 |
| expect set (any value, including ok) | 35 | 20 | 5 |
| fairness | 24 | 17 | 0 |
| refinements | 24 | 18 | 0 |
| terminal states | 18 | 6 | 0 |
| symmetry | 16 | 13 | 0 |
| constraints | 15 | 9 | 0 |
| temporal property: branching | 13 | 6 | 0 |
| temporal property: eventually | 12 | 8 | 0 |
| inductive invariants | 10 | 4 | 1 |
| temporal property: past | 9 | 3 | 0 |
| assumptions-only model | 7 | 6 | 0 |
| temporal property: leads_to | 5 | 2 | 0 |
| temporal property: probability | 5 | 2 | 0 |
| machine closure | 4 | 1 | 0 |
| rankings | 4 | 1 | 0 |
| temporal property: always | 2 | 2 | 0 |

## Cheapest additions

| capabilities added | identities admitted | which |
|---|---|---|
| 1 | 15 of 173 | deadlock checking (deadlock = false absent) |
| 2 | 37 of 173 | assumptions; deadlock checking (deadlock = false absent) |
| 3 | 49 of 173 | assumptions; deadlock checking (deadlock = false absent); no invariants |
| 4 | 57 of 173 | assumptions; deadlock checking (deadlock = false absent); no invariants; step properties |
| 5 | 68 of 173 | assumptions; deadlock checking (deadlock = false absent); no invariants; refinements; step properties |
| 6 | 80 of 173 | assumptions; deadlock checking (deadlock = false absent); expect set (any value, including ok); no invariants; step properties; terminal states |

## Blockers per identity

| blockers | identities |
|---|---|
| 1 | 31 |
| 2 | 44 |
| 3 | 50 |
| 4 | 31 |
| 5 | 12 |
| 6 | 1 |
| 9 | 4 |
