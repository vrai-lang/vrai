# Slice blockers, current snapshot (f43eaed74)

275 of 294 identities are refused by the invariant-only slice (159 files); 12 got past it and 7 do not load.

| capability | identities | files | only blocker |
|---|---|---|---|
| deadlock checking (deadlock = false absent) | 173 | 110 | 16 |
| fairness | 104 | 66 | 4 |
| no invariants | 100 | 58 | 6 |
| assumptions | 96 | 68 | 6 |
| step properties | 69 | 43 | 6 |
| temporal property: eventually | 62 | 40 | 0 |
| expect set (any value, including ok) | 43 | 27 | 10 |
| constraints | 35 | 21 | 0 |
| refinements | 33 | 26 | 0 |
| temporal property: leads_to | 23 | 19 | 0 |
| terminal states | 19 | 6 | 0 |
| symmetry | 16 | 13 | 0 |
| temporal property: branching | 13 | 6 | 0 |
| inductive invariants | 11 | 5 | 1 |
| temporal property: past | 9 | 3 | 0 |
| temporal property: always | 8 | 8 | 0 |
| assumptions-only model | 7 | 6 | 0 |
| temporal property: probability | 5 | 2 | 0 |
| machine closure | 4 | 1 | 0 |
| rankings | 4 | 1 | 0 |
| step constraints | 1 | 1 | 0 |
| temporal property: state | 1 | 1 | 0 |

## Cheapest additions

| capabilities added | identities admitted | which |
|---|---|---|
| 1 | 16 of 275 | deadlock checking (deadlock = false absent) |
| 2 | 38 of 275 | assumptions; deadlock checking (deadlock = false absent) |
| 3 | 55 of 275 | assumptions; deadlock checking (deadlock = false absent); no invariants |
| 4 | 68 of 275 | assumptions; deadlock checking (deadlock = false absent); fairness; temporal property: eventually |
| 5 | 96 of 275 | assumptions; deadlock checking (deadlock = false absent); fairness; no invariants; temporal property: eventually |
| 6 | 118 of 275 | assumptions; deadlock checking (deadlock = false absent); fairness; no invariants; step properties; temporal property: eventually |

## Blockers per identity

| blockers | identities |
|---|---|
| 1 | 49 |
| 2 | 53 |
| 3 | 75 |
| 4 | 62 |
| 5 | 22 |
| 6 | 8 |
| 7 | 2 |
| 9 | 4 |
