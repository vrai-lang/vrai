# Waves 14 and 15 in one tree

Experimental and unsigned. This joins five reviewed lanes on `85f714ceb` and connects them to the binary, the CLI and the
audit: temporal properties ([14C](TASKS_W14C.md)), one normal form for handlers, generic functions, steps and refinements
([15P](../v11/TASKS_COMPOSE.md)), floats ([15F](../v11/TASKS_FLOAT.md)), symbolic refinements
([15S](../v11_sym/TASKS_W15S.md)) and fair refinements ([15T](../v11/TASKS_FAIR_REFINE.md)).
[README.md](README.md) has the format of a result and the path of a job.

## Seams between lanes

Two lanes that are each correct did not compile or agree together. Each fix is a commit of its own.

- **`Asked`.** 14C and 15T gave the same name to different abbreviations in one namespace. 15T's is `AskedT`.
- **`Ieee.eval`.** 15F gave it a typed result, which `V11Core` of 13C did not expect. `V11Core` and `V11Elab` now use the typed
  form for every operation, and read `f8`, `/`, `%`, the methods, the conversions, and floats as elements and keys.
- **The ledger.** 15S writes `covers refines@6: 1 of 1 requests` for a proof that judges refinements, and `merge.py` knew only
  step properties. It restores the omission, with the names from the other lanes, so that a row is about states in every
  lane. Any detail that it cannot read stops it.

## What the CLI does now

| Claim | Statement | Route |
| --- | --- | --- |
| A model with handlers or generic functions, with steps, step constraints and refinements | `ComposeStatementV11` | Every route for a closure or a trace, on the normal form |
| A request whose spec states a fairness: holds | `FairRefineStatementV11`, `holds` | `whole`, with `fair.json` |
| The same: a clause fails on a fair behavior | `refuted` | `clause`, with `clause.json` |
| The same: a start or a step is none of the spec | `violation` | `map` |
| `refines` of a symbolic model, with `maps=N` in its row | `RefineStatementV11` | `symbolic` |

Temporal properties keep the route and the statement of 14C if no fair request is decided.

Lean decides a fair request only where the engine has the same word for it. The binary asks the engine about each request apart
and sends `engine.fair`. `Select` proposes only what agrees, and the binary checks the receipt against its own answer again.

## Rows with a new answer

From the binary, with the default limits and consent to a projection. [corpus.tsv](corpus.tsv) is that of `85f714ceb`, because
a row is only replaced by `just corpus-some` or a sweep. That is Phase B.

| Model | `corpus.tsv` | Now |
| --- | --- | --- |
| `par_reach::mc` | omits `fairness`, `refines` | verified-full: its fair refinement holds on 393 states |
| `pcr_product::five` | omits `properties`, `fairness`, `refines` | verified-full: its property and its fair refinement hold on 305 states |
| `ewd840::ring_of_3` | omits `properties`, `fairness`, `refines` | Its fair refinement holds. `properties` and `fairness` stay omitted, by the limit on arcs |
| `voucher_transaction::issue` | omits `refines` | verified-full: the induction covers its request |
| `coffee_can::three_thousand_beans` | unverified, search timeout | verified-projected with its step properties, by induction |

`barriers::six` still has no conclusion: `resource timeout`, as in `corpus.tsv`. Its row has `maps=6` now, and the lane's proof
is Full. But `Propose` runs the certificate writer in Lean's interpreter, which does not finish in its 1,800 CPU seconds. The
compiled writer of `v11_sym` takes 80. [README.md](README.md) had this limit before.

Three small models of the older controls were projected with a fair request open and are decided now, as `spock check` says:
`projected.spock::demo` holds, and `refine/low.spock::one_fair` and `temporal/cases.spock::refines_fair` are refuted.

The 20 rows of [13C](TASKS_W13C.md) and the 14 of [14C](TASKS_W14C.md) are not in `corpus.tsv` either. Of 13C's, the models of
`init_order`, `keyed_log`, `two_counters`, `generic_pipeline` and `fp_drift_vs_rational` were run again here with the outcomes
listed there. The first two groups end in `ComposeStatementV11` now.

These were run too and stay as they are: `alternating_bit::two_data` (a fair refinement under constraints),
`scheduling_allocator::refinement` (1,690 states, over the limit of 512 for a search), three models of `token_ring` (effects in
several files), `token_ring::live`, `internal_memory::live` and `ewd998_chan::trace` (not read).

Not yet run on this tree: `reachability_test::all_graphs`, which was stopped before it had a result, and every corpus row that
this page does not name. They have neither passed nor failed here. None of them gates the base.

`ledger/coverage.tsv` changes in one row, `three_thousand_beans`, which has 15S's proof.

## Limits

The fuel, the cap of 2,000 states, the budgets and the 33 pinned inputs are as they were. New ones are about cost:

- A fair request is searched on at most 512 states and 1,000 arcs, like a property. A closure with one is always proved by a
  tree, because `safeF` has no fast table.
- Each expensive piece of a fair proof is a module of its own. The slowest of `par_reach::mc` takes 19 of 120 CPU seconds.
- If a proof with fair requests fails or runs out of a budget, the job runs once more without them, and then without properties.
- A model with handlers or generic functions decides no temporal property and no fair request. Lean has no statement for both.

## For the reviewer

- `ComposeStatementV11.Claim` names the bindings and the idle functions, not the copies. `Release` computes `generics.copies`
  from the source and refuses a packet with others.
- The values of a clause's binder in `fair` are encoded as Lean's `V.toJson` does it, not as the engine prints states.
- `Release` requires `Sym.safeR` or `Sym.safeSR` by name, beside the names in 15S's `refineNeeds`. Without it the audit took a copy
  of the theorem under another name. That was sound, but the step route is as strict. No row of the registry has both `maps` and
  `edges`, so `Sym.safeSR` has no run through the binary.
- `eligible` still refuses a symbolic model with step constraints, although 15S has a rule. No row of the registry has any.
- The tables of float vectors are in no shared library. `v11/controls/float` builds them.
- `coffee_can` lost `pin` in all three rows, as 15S asked. Its hint is what `edges=4` needs.

## Evidence

| Check | Result |
| --- | --- |
| `v11/pins.py` | 33/33 inputs and 2/2 signed inventories |
| `v11/p1.py` | the eight lists match |
| `ledger/merge.py check`, also with `-OO` | exit 0 |
| `f0` `just cache-test` | 6 of 6 |
| `cargo test -p spock_types` | every test passes |
| `cargo test -p spock-cli` with both features, `source_certificate` | 35 of 35, 3 of them new |
| `cargo clippy -p spock-cli --no-deps --all-targets -- -D warnings` | clean, with one feature and with both |
| `v11/controls.py` | 532 of 532 |
| `v11/controls/{refine,temporal,fair_refine}` | 358, 427 and 345, all pass |
| `v11/controls/compose` | 305 of 306. The other one lacked the float modules in its list. Its part passes with them |
| `cli/exercise.py` | each of its 46 groups passes, see below |

`exercise.py` did not run from start to end in one piece. The host had a load of 150 to 260, so the groups ran in batches on
copies of one sealed library. Seven groups failed at first: `outcomes`, `maps`, `temporal` and `composed` for an outdated
expectation, `map_boundary`, `handlers` and `generics` because a borrowed proof lacked modules that a slow host adds.
`symbolic_maps` found the point about `Sym.safeR` above, and `symbolic_steps` needed two new keys in a plan. All passed after
that. `Release.lean` changed last, and ten groups ran after it: `handlers`, `generics`, `composed`, the three
symbolic ones, `collisions`, `boundary`, `step_boundary` and `temporal_boundary`, and then `cpu_budget` and `cache`.

`fair_refine` needed ten times its limits of wall time on this host: a search of `par_reach::mc` has 600 s. The controls
of `float` and of `v11_sym` were not run again. Their modules are those of the reviewed lanes.

## Open

Phase B: a sweep of all 294 models, with `reachability_test::all_graphs` and another budget or a compiled writer for `barriers::six`, the rows of `corpus.tsv` and `ledger/coverage.tsv` with it, the counts in both READMEs,
and the review packet.
