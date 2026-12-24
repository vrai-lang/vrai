# Symbolic induction on v1.1

Safety by an inductive invariant over symbolic states. No state is listed, and neither is any start.
The claims are those of `SourceStatementV11`, and of `StepStatementV11` for a model whose step properties are
covered. Everything here is on the proof side: `V11Core` and the
statement do not change, and the audit refuses a root that falls back on a state set.

`SymHint` proposes a certificate for each model of `targets.tsv` and `prove.py` has the kernel check it.
`results.tsv` is what the last run of each target said.
The toy model in `controls/` has a certificate written by hand.

| Module | What it has |
|---|---|
| `SymValue` | Terms over cells, cubes (a domain for each cell, and linear facts), new cells |
| `SymLinear` | Linear forms, bounds with overflow, `entails_sound`, `farkas` |
| `SymEval` | `sev`, which follows `interp` on terms and says which cell or bound it needs. Operators on sets of known elements |
| `SymSound` | `sev_ok`, `sev_fault`, and `eval_mono`, `run_mono` for more fuel |
| `SymTotal` | The three tables, hypotheses, case splits (`open_sound`), `Total` (`total_sound`) |
| `SymFrame` | `frame_sound`, and why a predicate holds of a term (`why_sound`) |
| `SymCover` | `cover`: the kinds of element of a set that a function builds, `cover_sound` |
| `SymCert` | The checker of actions, `check_sound`, `maps_cells` |
| `SymStart` | `Hint.Inv`, `Enters`, `init_sound`, `contextStub%` |
| `SymInduct` | `stepCheck`, `inductionC`, `Sym.safe`, and `covers`: the invariant holds within the constraints |
| `SymEdge` | Step properties: `edgeCheck`, `edge_sound`, `AroundS`, `boundS`, `Sym.safeS`, `judged%` |
| `SymHint` | Untrusted. Finds a certificate and writes it as JSON. No proof may import it |
| `SymRead` | `sym%`, which reads that JSON back as a term |
| `SymAudit` | `auditSym`: `auditRoot`, no hints, no state sets, and the theorems a root must use |

## What a reviewer should look at

- `Sym.safe` and `Sym.safeS` are the only ways from here to a claim. Their certificate arguments are untrusted.
- `tables` binds the table `.model` to the program under proof, `.hint` to the hint's own, and `.steps` to what
  the hint says the step properties run on. `Sym.safeS` asks that this is the table of the source. A
  hypothesis is reused only for the same table, function and argument, at no more fuel (`Hyp.says`).
- A hypothesis is the invariant or a constraint on the *source* state, or a guard that this branch has
  passed. `init` starts with none. The checker hands them down a branch, never up or across.
- `Total` proves that a term gives a Boolean, or a given Boolean. `Why.parts` uses the second to prove a
  predicate conjunct by conjunct. `know` takes one branch only after it has proved the condition.
- In `Total` a condition that failed is recorded as itself with the value `false`, at the fuel of the
  parts, not as a negation.
- `Enters` and `inductionC` are about `Context.lets`, so about both kinds of constraint. `startCheck`
  and `stepCheck` refuse a context with a step constraint, and `lands_sound` needs that there is none.

- A certificate may have holes, in two levels: groups, and the parts of a group. `filled` checks a range of
  both and only looks the others up. `filled_sound` needs all of them, and `startCheck_of` and
  `stepCheck_of` ask for ranges that cover everything. Every piece is a theorem of its own, because the
  kernel's memory grows with the certificate that one theorem checks.
- `Sv.pick` is a list of known elements, each with a Boolean that says whether it is there. As a set it needs
  elements in strictly ascending order (`setOf`), and every bit must be known to be a Boolean. `union_agrees`,
  `diff_agrees`, `mem_agrees` and `sameSet_tells` are the rules, against the canonical operators.
- What the source state owes (range, invariants, no deadlock) is a run as well: `owns`, for the action `duties`.
- `Why.full` puts the cells of a landing into a `same` that lists none. It is applied before the check, so
  soundness does not depend on it.
- `begun` is the result about the starts alone: they are those of the source, there is one, and each
  enters the invariant or is excluded.

## Marks: counting without states

`Dom.mark i vs` is a cell that nothing in the state holds. Its value is whether cell `i` has one of the values
`vs`, so it is known once cell `i` is, and a certificate cannot choose it (`Dom.Has`, `Cube.seats`).

- A Boolean cell counts as 0 or 1 in a linear form. So `{p for p in Proc if self.pc[p] in S}.len()` is the
  sum of one mark for each process, and a step that changes one `pc` changes one term of the sum.
- `overAll` bounds the marks of one cell together: exactly one value holds. That gives a partition (the marks of
  all the values sum to 1) and that two marks without a common value are not both true.
- `Move.split` on a mark leaves the cell with the values that the mark allows (`Cube.casesOf`).
- `Bit.any is` is the disjunction of the marks `is`. `toSet` of a list with unknown elements (`toSet_agrees`) gives each
  possible element such a bit, so an element that is there twice is in the set once.
- A comprehension evaluates its condition once for each element (`sTest`, `test_splits`), and then takes the cases
  of the bit. `gather_agrees` says that this agrees with `interp`.
- A `Frame` may have linear facts about its cells. `Frame.facts` is checked where the frame is used, like its domains.
- `duties` returns the source state once for each thing that it owes, with a number, so that each can be a
  theorem of its own. `owed_stands` needs all of them.

The writer decides which marks there are. It looks for a refutation with floating-point numbers and then finds exact
weights for the facts that it used. The kernel sees only the weights.

`just mutants` breaks a gate of `barriers` in two ways and the guard of the writer in `readers_writers`. For each the
kernel proves that no certificate for the steps passes with the hint, and replays a trace of a small model to a
state that fails an invariant. The small model of the source as it stands has none. `controls/queue.spock` lets a
request wait twice and an actor wait with both kinds.

For `binary_search` it reads the value at another place than the midpoint, and lets the lower end pass over an element. The
kernel also refuses the certificate of the starts without any one of its 8 kinds, and the whole one for a source that starts
from sequences in any order.

## Halves, places and ranges

These are for an index that a proof does not know, such as the midpoint of a search.

- `x / 2` for a linear form `x` is a cell `q` with `2 * q <= x <= 2 * q + 1` (`Cube.half`, `sHalf`). The rule asks for `0 <= x`,
  because `/` rounds toward zero, and `half_agrees` is about the canonical `tdiv`. The sum and the half are
  checked for 64 bits like any other result. Another divisor has no rule.
- `Hint.halves` lists the forms that get such a cell in the source state. `Hint.room` adds the cells and their facts, and
  `room_sat` shows that every state of the hint has them, so this assumes nothing.
- An element at an unknown place (`sPlace`) asks for `0 <= i`, then `i <= 0`, `i <= 1` and so on. An index below zero or
  past the end is a fault, as in `interp`.
- A quantifier over `a..=b` with unknown ends (`sOver`, `sSpan`) goes through the integers from the least `a` to the greatest
  `b`, at most 64. Whether an integer is in the range matters only where the body would end the quantifier.
  `span_agrees` compares this with the list that `rangeSet` makes.

## Sets by kinds of element

`cover` (`SymCover`) follows an expression that builds a set, such as the recursive `sorted_seqs`, and lists its kinds of
element: terms over cells of their own, with domains and linear facts. The 1,286 sorted sequences up to length 8 are
8 kinds, one for each length, and with the value they give 6,430 starts that nothing lists.

- `cover_sound`: at this fuel the evaluation gives a list, every element is of one of the kinds, and the elements in `has`
  are there. A kind may allow more than the set has, which makes a proof harder and not wrong.
- `tidy` renames the cells of a kind and drops facts, so that the same kind found twice counts once. It checks its result by
  `Cube.seats` and `Cube.fits`.
- `Cert.cover` has one certificate for each kind. The checker computes the kinds itself, so one that is left out is
  refused. It works only where there are no cells yet, which is so in `init`.
- `Pick.member` names one of the elements in `has`. That is how the path to a start goes through such a set.

## Step properties

A row with the option `edges=N` claims the `step_properties` at entry N of the model, by
`StepStatementV11.Claim`. The row does not list the setting as left out.

- `SafeS` asks that every raw step from a state within the constraints satisfies the properties or changes
  nothing. That includes a step to a state that a constraint excludes.
- `edgeCheck` follows `next` a second time from the state of the invariant, as the action `paired`, which returns
  each successor with its source. The certificates for the starts and the steps stay as they were. For a pair
  there are two reasons: `Keep.same`, both states are equal, or `Keep.all`, one `Total` for each property.
- The loader links the properties into a table of its own, with other places for the functions. `AroundS` says
  that the source gives this table, this listing and these places, for any run of `init`.
- `readS` also runs `init` on that table, and fails if it faults. So `Sym.safeS` needs a `startCheck` for the
  table too. Its hint is `anything`, which allows every state.
- Neither set of starts is listed. `readS_of`, `StepContext.judge_starts` and `StepContext.holds_within` of
  `v11/` carry the result over to the context with the real starts.

`Move.pin` takes an integer cell value by value between two bounds that the facts entail. It is for an operator
without a rule on linear forms, such as the remainder in the parity of `coffee_can`. The option `pin` is the most
values of a cell. These are the values of one cell and not states: `thousand_beans` has 1,001 of them for
501,500 states. The cost still grows with the bound.

`just edges` has the controls. It breaks the properties or a step of `coffee_can::thousand_beans` in four ways, and for
each the kernel proves that no certificate passes for that hint (`never`). It also runs small models
of `v11/controls/step_props.spock` against what the Rust engine reports.

## Hints

A row of `targets.tsv` names the entry, text of this lane that is added to it (`models/`), the model, what the
claim leaves out, the constraints, the number of states where an engine counted them, and a model of
`hints/` whose invariants are the hint. The graph that a claim is about comes from the entry and `models/` only.

A hint costs least when it is a conjunction of small clauses, because a case then cites one of them. In
`ewd998` Safra's invariant is one clause for each place of the token. That took `small` from 506 CPU
seconds to 64. Options (`edges` and `pin` are above): `span` is the longest range whose values are listed, and `piece` the weight of one
theorem. `each` is the least number of theorems in a process: neighbours share one while their parts of the
certificate have at most `GROUP` nodes together, and a group that reaches the memory limit is checked again piece by piece. `cap` is the most values that a cell lists: a set with
more gets a bit for each possible element. `seq` is the length of the longest sequence in a kept state. `marks` is the most marks that the writer
may add, and 0 without it. `ints=N` says that a sequence holds integers from 1 to N. With `own=N` a
clause of an invariant of the model is tried in up to N cases, and the writer first asks what the hypotheses
answer, which makes the answers facts. `sets=1` follows the starts by kinds of element.

A file in `templates/` has predicates and no model. Its first line names them, and a row asks for them with
`::template`. `prove.py` then makes the hint model from the model of the row, so another target of the same
shape needs a row and nothing else. `two_phase_commit` serves all four models of `voucher_transaction`.
Its predicates never say that the vouchers have changed after a commit, because in `transfer` BEFORE and
AFTER are the same and `before()` still holds.

## When a proof fails

The model is `open`. The writer leaves `cert.json.failure`: the phase (`start`, `step`, or `own` for the
source state, `table` or `edges` for the step properties), the choices that lead to the first branch it could not close, the predicate that is lost,
and what is known there. If a short search finds one, it adds a counterexample to induction (CTI): a state that
the hint allows and a step from it that leaves the hint, computed by the canonical evaluator.

**A CTI never refutes a model.** Nobody has shown that its state is reachable. It says that the hint is not
inductive. Only a trace from a start that is replayed refutes a model, and nothing here looks for one.
`just diagnose` has the controls: for two safe models the kernel proves that the state of the CTI is outside the
full invariant.

## Receipts

`prove.py` does not check a piece again while nothing that it depends on has changed. A receipt is the `.olean` of a
module in the shared cache. Its key has the text of the module, the flags, the whole toolchain, the files that it reads
and the keys of its imports, down to the sources of the checker. Lean runs in a directory with only those files, so an
input that the key leaves out is an error. The certificate is searched for, `Data` is compiled and the audit runs every time.

A receipt is worth what its writer is worth, because Lean does not check an imported `.olean` again.
`RECEIPTS` says which count, for `just build` and the `prove` recipes:

| `RECEIPTS` | Reads | Writes | For |
|---|---|---|---|
| `lane` | any that is intact | yes | Feedback. The default outside CI. **No evidence for a merge** |
| `merge` | those that a run on main signed for | no | Merges |
| `fresh` | none | yes | The nightly run on main |
| `off` | none | no | The default in CI |

`.github/workflows/f0-proof-receipts.yml` proves every target with `fresh` each night and signs the list of what it
wrote. To use it, download the artifact `f0-receipts` of such a run to `DIR` and set `RECEIPTS=merge`,
`RECEIPTS_MANIFEST=DIR/manifest.json` and `VRAI_F0_OLEAN_CACHE=DIR/cache`. `gh attestation verify` must then find that this
workflow made the list on `refs/heads/main`. A receipt that is not on it is refused, by name, and its piece is proved.
Receipts are for one platform, because the toolchains differ.

`cpu_s` and `peak_mb` in `results.tsv` are what the proof cost when its pieces were checked. `receipts.tsv` beside a proof
says which pieces this run checked, and the last line of the output what it spent. `just receipts` has the controls.

## What the claims say

- `acp_sb`: Projected, and thin. The models have no invariants, so the claim is that no reachable state faults.
  The temporal properties are left out.
- `ewd998`: Projected, within the state constraint. Liveness and the refinement are left out or pending. The 219
  million states of `four` are the figure in the notes of the spec, not a count of ours. Nobody counted those of `five`.
- `chameneos`, `simple_regular`, `bakery`: Full.
- `voucher_transaction`: `redeem`, `cancel` and `transfer` are Full. `issue` is Projected: its refinement of
  `voucher_life_cycle` is left out.
- `nbacc_ray97::two`: Full. The model has no invariants and does not select `validity`, so the claim is that
  no reachable state faults or deadlocks.
- `fifo::three_messages`: Full, within the constraint on the length of the queue. The model has no invariant
  about the order of the messages, so the claim does not say that the queue is first in, first out.
- `coffee_can`: Projected. The two step properties are covered: each step takes a bean out or changes nothing,
  and the number of white beans keeps its parity. Fairness and the temporal properties are left out, so nothing
  is said about termination. Every state of the model is a start.
- `barriers::six`: Projected. Deadlock is checked, so the claim includes that some process can always move. The
  refinement of `barrier` by `as_barrier` is left out and stays an open request.
- `readers_writers::three`: Projected. Fairness and liveness are left out, so nothing is said about whether a
  request is ever served. Neither `safety` nor the claim says that the queue is bounded. The hint does, by
  `once`: no request waits twice.
- `binary_search::five_values`: Projected. `result_correct`, `type_ok` and `inv` hold for every sorted sequence of 1 to 8 values
  from 1 to 5. Fairness and `termination` are left out, so nothing is said about whether the search ends.
- `stock_ledger::large` and `simple::eight` are not in the corpus. Their models are in `models/`.

## Open

`open.tsv` has three models with a certificate that costs too much. The limit is 30 CPU minutes for a target
and 2 GB for a process.

| Model | What is known |
|---|---|
| `boulanger::three_procs` | The writer finds a certificate with `strengthening` added to `iinv`, so the invariant seems to be inductive. No theorem says so. There are 897 landings, 792 of them after `W2`. A sample projects 1,738 CPU s for the 882 that are kept, and the search took 290 s. That is over the limit without the source state, the 9 excluded successors and the 120 frames. Pieces of all three passed 2 GB as they were cut |
| `ewd998::six` | Certificate found. A sample projects 2,173 CPU s, with 143 s of that for the search |
| `coffee_can::three_thousand_beans` | Certificate found. One theorem takes the 3,001 values of a cell and passes 2 GB. A `Total` cannot be cut into pieces. A rule for the remainder would avoid the values |

## Limits

- A model with `step_constraints` has no symbolic proof here. A landing would have to show a predicate of
  two states, and there is no rule for that.
- An operator without a rule of its own is evaluated only on known arguments, or on the values of a cell with
  `pin`. Elsewhere `sev` asks
  for a split or is stuck, and then the proof fails.
- The checks are sound and not complete. A control that ends in `false` shows that this certificate
  is refused, not that no other one exists.

## Commands

`just build` and `just native`, then `just toy`, `just controls`, `just weak`, `just diagnose`, `just edges`, `just mutants` and `just prove`. The justfile says what
each takes. The toy model is
`controls/relay.spock`, and its certificate `controls/Relay.lean`. The same certificate, up to one
number, proves the model with a limit of 10 and of 1,000,000.
