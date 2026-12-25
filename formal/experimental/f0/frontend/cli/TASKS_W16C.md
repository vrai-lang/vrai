# Wave 16 in one tree

Experimental, unsigned and inactive. This joins five reviewed lanes and puts their statements behind one dispatch and one
review index (#577). The compiled writer of certificates landed before it (#695). The head has not been reviewed itself. [README.md](README.md) has the format of a result and the path of a job.

| Lane | Head | What the CLI has of it |
| --- | --- | --- |
| 16P | `780d373c6` | Effects, handlers and generic functions of other files: `ComposeStatementV11.ImportClaim` |
| 16T | `88c9c7a94` | One reading of the fairness for properties and requests: `BehaviorStatementV11`, and `PlacedBehaviorStatementV11` on 16P's normal form |
| 16Q | `19b23df76` | A proof by orbits: `OrbitStatementV11` |
| 16R | `787cf25dc` | One ranking by induction, always projected: `RankingStatementV11`, by `rank=N` in `symbolic.tsv`, which is gone since |
| 16I | `0ffe1421f` | Nothing. [synthesis](../v11_sym/synthesis/README.md) is a tool of its own, and no file of the CLI names it |

## One dispatch

`Report.statement` picks the statement from the source and the evidence. [Select](Select.lean) puts its name in the receipt, and
[Release](Release.lean) picks it again, restates the claim and requires that the theorem is of that statement. Then
[check.py](check.py) compares the receipt with the request and with [index.json](../review_v11/index.json), and `attests()` in
`source_certificate.rs` works out from the parts of the result which statement it must be. The other checks there compare it with the model. None of the three believes another.

Which parts a result by each statement needs and may have is a closed table, in Lean and in Rust ([README.md](README.md) shows it). No two statements
about states have a set of parts in common, which `Index.lean` checks for all 1,024 sets. A set that fits none is refused.

The order is: assumptions, symmetry, ranking, one reading of the fairness, imports or a normal form, fair requests, temporal properties,
requests, steps, states. The older statements keep their files, and each has its own `p1_*.json`.

[index.py](../review_v11/index.py) makes the index from a build of the library: twelve statements, each with its file, P1 manifest, import
closure, obligations, evidence, exclusions and controls, and the 33 pinned files. `just index BUILD` in `review_v11` compares it, and
`--write` replaces it. A change of any source of a statement withholds its results until that is done.

## The writer of symbolic certificates is compiled

`v11_sym/native.py` links the writer from the sealed library, and the first job that needs it keeps it beside that library. It is as
untrusted as before. The replay, the audit and their limits are unchanged. `SPOCK_SOURCE_COSTS=FILE` appends one line for each stage of a job.

| `barriers::six`, verified-full in 1,670 seconds at a load near 90 | Processes | CPU seconds | Peak MB |
| --- | ---: | ---: | ---: |
| Proposal, 144 seconds of it in the writer | 2 | 144.9 | 515 |
| Replay | 82 | 674.4 | 1,502 |
| Audit | 1 | 2.1 | 619 |

The other large targets, each once and at a similar load:

| Model | Result | Proposal CPU s | Replay CPU s | Replay peak MB |
| --- | --- | ---: | ---: | ---: |
| `prisoners::four` | verified-full | 8.3 | 38.1 | 5,238 |
| `ewd998::four` | verified-projected | 8.8 | 271.0 | 1,784 |
| `ewd998::five` | verified-projected | 56.1 | 1,200.0 | 1,310 |

## Seams between lanes

- **Names.** Two lanes had given one name to different definitions of one namespace, which no module could import together. Renamed, with no
  other change: in 16T `AskedT`, `JudgedT` and `judgedOfT_reads`, in 16Q `placeO`, `mem_placeO`, `asksO`, `isOkO` and `nth_getO`, in
  16R `leftOutK`. So `p1_behavior.json`, `p1_orbit.json` and `p1_ranking.json` have other digests than those that were reviewed.
  `p1_placed_behavior.json` is new. Every other manifest is byte-identical.
- **Imports without a flat form.** `token_ring::live` inherits its handlers through its base. `formOf` flattens a source with imports unless
  the ordinary linker reads it.
- **Requests in a claim about properties.** `Select` leaves steps and requests out of the scope exactly if the audit does.
- **A new statement.** `PlacedBehaviorStatementV11` is of this branch and of no lane: 16T's claim on 16P's normal form, with every place mapped
  to its source. It has had no review at all.
- **A limit.** The most arcs of a product for the kernel is 1,250, not 1,000, because `prisoners::four` has 1,002. It is a limit on cost.
  Past it, or if the kernel runs out of memory, the older claim is given. The cap of 2,000 states and the set budget are as before.
- **Recipes.** `just build` in `v11` makes every module that the controls of the lanes ask for, and 16Q's list of the modules that give a claim
  its meaning has the floats of Wave 15.
- **Symmetry.** `readO` lists every start. It runs only for a model that sets a symmetry, because `bakery::two_procs`, which has 655,200 states and none,
  ran out of time by it. If a proof by orbits runs out of time, the older claim is tried, also when the proposal itself did not end.

## Models with another answer

| Model | Before | Now |
| --- | --- | --- |
| `barriers::six` | unverified, `resource timeout` | verified-full |
| `token_ring::{bag,fifo,lossy}` | unverified | verified-full, by `ImportClaim` |
| `token_ring::live` | unverified | verified-full, by `PlacedBehaviorStatementV11` |
| `prisoner::{solo,solo_light_unknown,three,three_light_unknown}` | omit `properties` and `fairness` | verified-full |
| `prisoners::four` | omits `properties` and `fairness` | verified-full |
| `museum_capacity::ticketed_entry` | omits `symmetry` | verified-full |
| `museum_capacity::open_door` | refuted, omits `symmetry` and `expect` | refuted, omits `expect` |
| `ewd998::{small_live,four,five}` | omit `fairness`, `properties` and `rankings` | verified-projected, with `liveness` proved by a ranking. `inductive`, `refines` and `rankings` stay omitted |

[corpus.tsv](corpus.tsv) and the ledgers have none of these. The sweep of all 294 models comes after this is on main and was not run.
[corpus.py](corpus.py) records the statement and the costs of each row, and compares `behavior`, `symmetry` and `ranking` claims with the
ledgers. It rejects a fairness that fails on a loop. `just judge-test` has results that it must refuse. [merge.py](../ledger/merge.py) is not changed here. Before it can join the sweep it
needs two things: a CLI conclusion for a source that the `v11` lane refuses, such as `token_ring::bag`, and
such a loop, if the sweep has one.

## Checks

All with stock Lean 4.37.0, before main with #695 was merged into this branch. Afterwards only what the merge affects was run again, on GitHub's
runners where possible. The pull request has those runs.

| Check | Result |
| --- | --- |
| Library, warnings as errors | builds |
| Controls of `v11`, imports, behavior, orbit | 548, 415, 524, 84 |
| Controls of compose, generic, handle, assume | 318, 541, 619, 738 |
| Controls of temporal, refine, fair refine | 427, 358, 345 |
| Controls of rankings, of `v11_sym` and of 16I's synthesis | 44, 326, 49 |
| Controls of floats, and their parity with Rust | 345, 125 |
| `just pins`, `just pins-test`, `just p1`, `just index`, `just cache-test` | 33/33 inputs and 2/2 signed inventories unchanged, the rest pass |
| Rust: unit and integration tests of the feature, `spock_types`, `just admission-test`, clippy on both crates | pass |

Not run: the 294 models and `binary_search::five_values`. The Wave 10 packet of `review_v11` (`just packet`) is refused, `unlisted module`,
since Wave 15 added the floats: also at `d3362b7b7`, before any lane of this wave. The index takes its place, and the packet's pins are left
to the reviewer who owns them.
`cargo clippy` with dependencies stops in `spock_engine` (`hash.rs`, `pack.rs`), and `cargo fmt --check` differs in `fmt_cmd.rs`,
`effects/cases.rs`, `tests/effects.rs` and `tests/traits.rs`. This branch changes none of those files.

## For the review

An independent one is needed before any use. First `attests`, `behaves` and the ranking and symmetry checks in `source_certificate.rs`, then
`Report.statement` against `Release.lean`, `PlacedBehaviorStatementV11.lean`, the renames, and `attested` in `check.py`.
