# Symbolic proofs from the source alone

`propose.py` takes a source and the name of a model, and tries to prove the model for all of its states. No hint, table, option or
name is an input. Everything here is untrusted: a result counts only when `../prove.py` or `../../v11_rank/rank.py` has the
kernel check it and the audits pass.

How many models it covers is not known. One blind pair and eight unseen models have been tried, and that gives no rate.

## Blind gate and unseen panel

An independent evaluator ran `cdcbc7d37`, policy `f28a1b87135e5e89`, on models that this lane had not run or read. The evaluator
ran them on macOS, and the limits were chosen on hosted Linux.

| Set | Result |
|---|---|
| Blind model, 3,167 states | Full: 7.3 CPU s to propose, 28.7 to replay, 1.7 to audit |
| The same model with one edit that breaks it | Refuted by a run of 4 states that the kernel replayed |
| Eight corpus models drawn by a seed | 2 Full, 1 projected, 5 open, no violation |

- One pair is one piece of evidence and no rate.
- Both Full models of the eight are in files that planning documents had named to this lane. None of the three others was Full.
- A separate audit for general proofs (#731) credits one of the three Full proofs. It refuses the blind one, because its branches
  take small integers one value at a time.

The eight are development models from now on: `peterson::two_procs`, `par_reach::mc`, `hour_clock::hc2`, `snapshot_order::two_views`,
`sequence_window::wrap_safe`, `prisoners::four`, `write_options::two_keys` and `order_pipeline::validated_orders`. A policy with
another rule or limit needs another blind pair.

## First look: 1 of 12

The conversion panel is 12 requests that finite checking already verifies, chosen by a fixed rule and not by this lane. At
`936d9b3ae`, policy `ed37591285515696`, before any rule here was made with the panel in view, **1 of 12 was proved Full**
([hosted run](https://github.com/vrai-lang/vrai/actions/runs/51756816767)). This is the only clean measurement on the panel. Since
then its failures have been read and rules were added because of them, so it is a development set. A later score on it is no
evidence of generality and has to stand next to this one.

| Request | Result | Why it stayed open |
|---|---|---|
| `history_idioms::revise_ready_step` | Full | |
| `lost_update::one_proc` | open | no bound for an integer: a step from an unreachable state overflows |
| `increment_locked::two_threads` | open | the same |
| `pcr_stages::five` | open | the same |
| `pcr_product::five` | open | the same |
| `two_phase::three_rms` | open | 120 CPU s used up. Its constructors have named arguments, which the clauses could not say |
| `ddmin::ddmin_dual_minimal` | open | one call of the writer reached its 60 CPU s |
| `token_bucket_rational::bounded_bucket` | open | a part of the state has more than 128 values and no term |
| `seat_reservations::first_booking_wins` | open | the state after a booking does not fit the skeleton |
| `keyed_log::tail` | open | the v1.1 loader: unresolved model entry |
| `init_order::m` | open | the v1.1 loader: unresolved model entry |
| `token_ring::lossy` | open | the v1.1 loader: unsupported declaration |

### After two rules made with those failures in view: 3 of 12, next to the first look of 1 of 12

At `419562e7a`, policy `f28a1b87135e5e89` ([hosted run](https://github.com/vrai-lang/vrai/actions/runs/51764303524)). The panel
was a development set by then, so this is no evidence of generality.

| Rule | Moved to Full | Did not move, and what fails next |
|---|---|---|
| Bounds for integers | `lost_update` | `increment_locked`: needs an equality that holds only at one control point, which is no bound. `pcr_stages`: the checker has no rule for `any k in 1..=EXPR` when the state decides EXPR. `pcr_product`: a step can still overflow when the 128 clauses are used up |
| Named arguments of constructors | `two_phase` | |

The other six are open for the reasons above.

## What it does

1. **Read** (`Request.lean`). What the claim can cover, the shape of the state, and a bounded sample of states that runs reach.
2. **Split** (`policy.splits`). How numbers are treated, below.
3. **Strengthen.** Try a separate induction argument when the source gives one, then the compact laws below.
   The ordinary search tries the declared invariants alone. If they are not inductive, it adds candidates:
   - what `init` requires of its choices, said of the state (`guards.py`)
   - the predicates that the source has, in parts where a conjunction is below a disjunction (`clausal.py`).
     In `(a && b) || off`, try `off || a` and `off || b` when the shared test uses only values,
     fields, negation and equality or inequality. For example, a step that marks a sensor offline
     need never compare its new reading with either end of the operating range. The original
     assertion is still checked in its original order.
   - that nothing is twice in a sequence, if no state of the sample has that (`repeats.py`)
   - bounds for integers, from the numbers of the source (`bounds.py`, below)
   - linear laws of the sample (`laws.py`), and pairs of literals that exclude each other, sometimes under a Boolean guard (`pairs.py`)
   - clauses from the counterexamples to induction, by the loop of [`../synthesis`](../synthesis/README.md)

   A candidate waits until a failure asks for it, below, and one that a step does not keep is dropped. When a certificate closes,
   clauses that it does not need are left out, below.
4. **Cover.** Step properties, refinements and rankings. The claim is the one that leaves out least. The checker's rule for a
   refinement needs the step properties too, so a claim that leaves those out leaves out the refinement as well.
   When there is no step property or refinement to try, the ranking writer reads the safety certificate just found.
   Otherwise it needs a fresh one because even a failed attempt can remove the original.
5. **Prove.** The kernel checks the certificate, and the audits decide. Automatic safety and ranking proofs load
   the step certificate as a `noncomputable def`. The kernel still checks the entire value. This skips executable
   code generation, which can exhaust Lean's recursion depth even for a shallow tree with many branches.
   The `kernel` controls load such a tree and check that an out-of-range hole still fails.

## When a type has too many values to list

A type such as `Option<Int>` has too many values to list, even when the source uses only a few tags.
When the writer needs a list and the type alone cannot give one, the experimental
proposer collects distinct values from the same bounded sample. For a set or sequence it collects the
elements. Each field or tuple component has its own domain, shared across map keys. This prevents
unrelated fields of the same type from exhausting the cap together. Empty domains and domains larger
than `most` leave the request open.

If the set of keys in a map changes, the writer can give each observed key a presence bit and
a separate value. The reader can enumerate more starts than the breadth-first sample retains.
For each map it keeps an example entry for each key across those admitted starts, within
`most`, and the shortest map size. The writer can then account for a key that first appears
or disappears at a later start. This summary supplies no extra states to invariant discovery.
The `initial_keys` control checks a declared invariant and a step that breaks it.

Only keys present throughout the sample can supply unconditional projections
such as `m[k]` in a conjecture. When a sequence outgrows the available slots and every sample
is a prefix of one word, one finite cell can instead range over all prefixes of that word,
including the empty one. Both the keys and the prefix family must fit within `most`.

For a rational field, the proposer fills gaps in the smallest arithmetic progression through the
sample when that progression fits. This can admit intermediate sums at a different counter
value. The proposer tries exact ratios between varying fields and bounds on the amount per
unit of a nonnegative counter. For example, a sampled rate of at most `r` suggests
`(total / r).ceil() <= count`. If the rate is constant, the proposer tries equality.

The writer must prove that every admitted start fits the proposed shape, that every kept successor
stays in it, and that any relations it uses hold initially and are preserved. The `wide` and
`growing` controls exercise proofs, missing cases and the cap. The `ratios` control also checks
a change in rate that violates the requested bound.

When a clause mentions an imported constructor, the proposer follows the entry's
module imports and uses the shortest path through their aliases. A module that
imports individual items does not open a namespace for that file. The `forwarded`
control moves a client state type behind two aliases and checks the lease proof again.

## The rule for numbers

A number of the state with a range, such as `level: 0..=5`, can be a term with two bounds or a list of six values. A proof over the
list has a case for each value, so it says nothing about a longer range. These ways are tried in order:

1. **Whole.** Every number is a term. The writer asks nothing of an obligation that closes by itself, and otherwise what the
   evaluator needs, which is what the source compares.
2. **Names are listed.** The values are listed of each number whose range is also that of a key, of an element of a set, or of a part
   that is listed, such as `Kept(Edition)`. Those are found or stored by value, and a comparison does not help.
3. **All values are listed**, of the numbers with at most `few` of them. An amount that a step draws is taken value by value only here.

In the ordinary search the declared invariants alone go through all ways, and then more candidates do. A counterexample to induction ends the first
round, because it speaks against the invariant and not against the way. If a split runs out of time between
rounds of strengthening, the next split resumes from the same frame with its active and waiting candidates.
The writer still has to prove all active clauses together under the new split. Once there is a certificate, each number is made whole
again, one after the other, and stays listed only if the writer fails without that.

In the receipt, `numbers` says how many are whole and how many are listed, with the phase and the kind of the failure without it.
`cases` says for each phase whether numbers stayed `whole`, were `compared`, or were split into `values`. `strategy.json` has both for
each number. Rankings are tried only in the way in which the safety proof was found. A range of two values has nothing between them, so there a comparison leaves single values too.

## An induction argument in the source

When `inductive` differs from `invariants`, try its state predicates together with the state constraints.
Try the whole predicates first. For each unbounded number, put the widest ordinary bound on each side
before the clauses split from a predicate. The writer reads them in order. It can drop a loose bound
when it already has a tighter one. If it can exclude overflow when it reaches a sum, it can keep a
linear comparison as a fact instead of making a case split for each use.
When a small range is also used for keys or other values stored by name, try the split that lists just
those names before trying whole numbers. This avoids repeating comparisons for the same name across the
induction predicates. The writer still gets its short turn on each split before the last. A counterexample
at a start or step ends this attempt. The ordinary search resumes in its original order with the remaining budget.

For example, a bound on the total in two tanks can imply that one has space whenever the other contains water.
The total alone can be easier to preserve than both assertions together. The writer must prove the proposed
clauses at the starts and preserve them on kept steps. It must also derive every original assertion and check
successors outside the constraints. The `inductive` setting remains listed as excluded in the claim.

## The rule for bounds

An `Int` is a checked 64-bit integer, so a step from a state that no run reaches can overflow, and a proof needs a bound. Take the
integers of the state whose type gives no bound: each field, each entry of a map for all of its keys, and the sums of two or three
fields. Take the numbers of the source: those that `init`, `next` and the invariants reach, the sizes of the finite types that are
keys, the values at the starts, and the neighbours of all these, because a guard may be strict. For each integer, alone and while
a listed control field has a certain value, offer the number that is the closest on each side and that no state of the sample
contradicts. If a step loses a bound, the next number is offered. After a few of them comes one that is far from all of these and as
far from the end of an `Int`, and then none. The real bound may be a product that the source never writes down, and may follow from
another clause. All that the proof then needs of the number is that no sum overflows.

No bound is assumed. It is an invariant like any other, and overflow stays a possible outcome in the claim. Three controls hold it to
that: an integer that grows without end stays open (the far bound is lost by a step like any other), one that overflows after three steps is refuted, and the kernel refuses the
certificate of the guarded model for the one without its guard.

## Partial maps

A map with only some of its keys at the start cannot be indexed at every renamed key.
For finite key and value pairs the proposer can instead ask whether a pair occurs in
the map. Its clause checks that the key exists before reading the value. Where pairs
cannot be listed or include numeric quantities, the proposer leaves this map out of
the observations. The proof still has to check the entire state and every step.

In `badges::staffed` the inferred rule excludes revoked badges at all staffed desks.
In `badges::closing` a desk can close and lose its entry. The writer tracks which
keys remain present and proves that every remaining badge is issued. Both models
require a full proof. In `badges::revoked` a revoked badge still fails inspection.

## Mutually exclusive counts

When two nonnegative counters are never positive together, look for a group of labels for each counter.
On rows where it is positive, the counter must equal the number of map entries in its group. The groups
must be disjoint. Try a disjunction of two phases, each giving one count exactly and setting the other
counter to zero. A row with both counters zero but an entry in one group witnesses the opposite phase.
These witnesses and rows with a positive count give each phase its allowed labels.

Also try counts that hold across both phases, which labels force those counts to an extreme, and whether
all other entries then have one label. If a zero counter never has the entire population in its group,
try that too. The rule applies to a press that loads only one ink at a time, or to two alternating queues.

Try the laws alone first. The writer must prove all the original assertions from them, as well as
induction and the other obligations. If that fails, resume with the declared predicates in the remaining budget.

## Sequence lengths and unused slots

When a sequence grows or shrinks, a counter may track its length only while a flag is set or clear.
Try that implication if the sample shows at least two lengths while the flag has that value and
some disagreement otherwise. In `batch`, appending invalidates the published count until the next publication.

For a fixed width, try a uniform value in unused slots. For example, the tray in `tray` starts at
a position on a belt. Every slot `i` with `start + i >= end` should be empty. Look for an empty and a
full interval, at least one different entry, and a common Boolean or nullary constructor in all unused
slots. The candidate includes the width so the writer must also prove that each index exists.

Both rules use the remaining space for laws after the linear candidates. The sample proposes each
relation. The kernel still checks the starts, preservation and the original assertions.

## Sets inside a variant

For a positional constructor with a single set argument, ask whether each possible
element belongs to that set. Other constructors contribute no members. The generated
predicate matches on the constructor so it never takes an argument from the wrong
case. This needs a finite element type without numeric quantities. It does not list
the possible sets.

In `roster::independent` the coordinator cannot be on the team. A vacant roster
has no team members. The broken variant `roster::conflict` assigns the coordinator
and fails inspection.

## Intervals and comparisons on parts of a sequence

For a pair of fields averaged in the source, try both orders. Also try inclusive endpoints that
the source compares for an empty or non-empty interval. The interval must span a sequence of integers
in every sampled start, using zero-based or one-based indexing. The endpoints must stay within the
sequence, allowing an empty interval. When the source takes the midpoint, the writer can use its
quotient rule without listing endpoint values. This works even for readings on an unsorted strip.

If every sampled sequence is non-empty, try a positive length. If every sequence is sorted, try
ordering each pair of adjacent elements. For each numeric field that varies across the sampled starts,
try its own minimum and maximum there as bounds, provided they still hold in the sample. Compare it
separately to every element before the interval, every element after it, and any element at a saved
position. Keep the strongest common comparison for each region that has observations. A saved position
starts at a single value below the index base and must sometimes point into the sequence. Without a
midpoint, require at least one observed comparison before trying the interval laws.

A Boolean or variant value can imply a disjunction of two facts, such as an empty interval or a
position being set. Both alternatives must be needed for that value, and some other row must satisfy
neither. The writer must prove the proposed laws on all starts and steps and derive the source assertions.

In `docks::shifts`, two docks remove light crates from the front and heavy ones from the back of an
unsorted queue. A closed yard has either finished or recorded an overload. There is no midpoint.
The load limit ranges from 0 to 7 even though crate weights range from 1 to 4. Reversing the unloading
test produces a violation.

## Guarded pairs

Two fields may exclude each other only while a third field has a particular Boolean value.
After trying ordinary pairs, the proposer uses any unused trials and exclusion slots for triples
of distinct fields in the same record. It requires a sample witness for each of the three pairs
and none for the triple, using the same index renamings as for pairs. Either value of the guard
can qualify. The writer still has to prove the clause on all starts and steps.

In `interlock::checked`, every pair of switches can be on together. The `guarded` control
checks that the proposer excludes all three being on and that bypassing the interlock trips the circuit.

## Membership in a set of records

When the existing finite observations can list a record type, the proposer can test membership of
each record. It builds the record with the declared type path and named fields. Fields can use the
same quantified variables as map keys. A clause still has to hold initially and survive every step.

In `passes::checked`, red badges and visitor badges are issued, but no badge is both. The
`records` control also checks what happens when a red visitor badge can be issued.

## Membership in a sequence

For a sequence of finite labels, keys or messages, the proposer can ask whether an element occurs
anywhere in the sequence. It uses the same variables and renamings as for a set. It skips elements
that contain a numeric quantity. A count of distinct elements uses `elements().len()`, while the
sequence length still counts repeated entries.

In `dispatch::checked` this gives the clause that every item in the queue has a label. A step that
clears the labels without emptying the queue breaks the check in `dispatch::missing`.

## When a candidate is used

Many candidates are true and most of them are of no use, but each costs the writer time in every branch. So the ordinary search starts with
the declared invariants. A failure of induction has a state from which a step fails. The first waiting candidate that is false of
that state is used, and the writer tries again. The order is: predicates of the source, what `init` requires, no repeats, pairs, guarded pairs, bounds,
laws. If the failure has no state, as when a step may fault, the next kind is used as a whole. Only when no candidate excludes the state is one dropped or a new clause
searched for. The questions of that search still assume every candidate, because each is about one step only.

A sample can miss a late event altogether, such as a commit that needs every participant. The candidate is then that it never
happens, and a step refutes that. What the candidate says of the states that do have the event can still be true, so in its place
come the clauses "where it has happened, that other thing is not so", one for each value that no known state shows together with
the event. Those that are false of the state that refuted the first one are left out.

## When the writer needs long

The writer goes through all branches in order, so a failure can be behind many that close. It first gets 10 CPU s. If that is not
enough, single changes of known states are tried, which mostly finds a failure in a second or two. If that finds none either, all
candidates that speak of every state are used at once, except the laws, and only when none of them is left does the writer get its
whole time. If time is all that was missing, the next way to treat numbers goes on with the same candidates. A bound that takes the
place of a refuted one is used at once.

## What a certificate keeps

Once the writer closes a certificate, clauses are left out while it still closes: halves first, then one by one, and then each
with those that a step loses without it. The order matters, because more than one selection can do:

- **What is said of every state goes last.** `tries >= 0` and the pair `!sealed ==> tries >= 0`, `sealed ==> tries >= 0` prove the
  same. If the plain bound went first, the pair would stay, and each proof would split on a part that no guard of the source reads.
- **A chain goes as a whole.** Two clauses may hold only because of each other, or one because of the other, while nothing that is
  claimed needs either. One at a time, the first looks needed because the second is lost without it.

This stops after half of the time that is left, so a slow model can keep more than it needs.

## Rules it keeps

- **One policy.** Every number is in `policy.py`, the same for each request. `DIGEST` binds the files that decide a proposal, those
  that make the programs, and those that run the kernel and the audits. A result counts for one digest. The other Lean modules
  are not in it, because they are the library that other lanes share. A receipt has the digest of their sources in `library`. Neither
  digest reads the compiled programs, so make them again after a change, as each hosted job does.
- **The environment has no say.** `SAMPLE` and `JOBS` are for measuring `prove.py`. Here every piece is checked, one after the other.
- **The sample only suggests.** It guesses candidates and discards those that are false. No proof mentions it, and no candidate
  lists states or excludes a point. It does not come from the finite search of the CLI.
- **The sample is counted, not timed.** Steps through `init` and states have limits, so each machine gets the same sample. If the
  clock still stops it, the receipt has `sample_cut=yes`.
- **No pinning.** An operator without a rule leaves the request open.
- **The repository is closed** while a proposal is made. A hook refuses to open any file in it.

The limits are CPU seconds and still depend on the machine: 120 to propose, 600 to replay and audit, and 8,000 MB for each process.

## Entry point for the CLI

```python
request = propose.Request(graph, model)            # the bytes of surface_ast_dump, and the name of the model
receipt = propose.attempt(request, paths, name)    # `name` is only a directory below paths["out"]
```

`propose.setting([build, out, lean, dump, native])` makes `paths`. `native` is what `just native` made, and `build` is a library of
`../build.py`. With `prove_it=False` it stops at the proposal, in `proposal.json`.

| `outcome` | Means |
|---|---|
| `safe` | The kernel checked a proof and the audits pass. `scope` is `full`, or `projected` with the settings that are left out |
| `violation` | The kernel replayed a run that breaks the model |
| `open` | Nothing is known. `kind` and `detail` say why, and `first_failed` and `last_failed` what the writer could not close |

A caller must read `scope` too: `safe` with a projected scope is no Full result. `sample_all` says whether the sample had every
state that a run reaches. `origins` says how many invariants of the proof the source declares, and how many came from the init
rule, the bounds rule, the sample or the search. `discovery_cpu_s`, `replay_cpu_s` and `audit_cpu_s` are apart.

## Commands

```
just native BUILD OUT LEAN
just propose BUILD OUT LEAN DUMP TOOLS PATH.spock::model ...
just controls BUILD OUT LEAN DUMP TOOLS
```

Hosted, from `..`: `just hosted <branch> "auto"` runs the controls, and `just hosted <branch> "auto:PATH.spock::model ..."` takes
requests, one job for each. PATH is from the root of the repository. An open request fails its job.

A pull request that changes the proposer, a certificate writer or an audit runs `needless` by itself
(`.github/workflows/general-form.yml`). It fails if the audit for general proofs does not call a fresh proof general. It is
no gate and counts nothing.

## Controls

`controls.py` checks that a proposal cannot read the repository; that names, places, layout and comments change nothing; that a
shortcut for one name would show; that a number has its values listed only where the proof needs it (`numbers`); that no clause
stays that the proof does not need, and that the audit for general proofs refuses the same model if they all stay (`needless`);
that a broken step property or refinement is left out of the claim; and that weak, foreign and
overclaimed proposals prove nothing. `kernel` hands the certificate of one model to the kernel for a broken one, without the writer.
`partial` proves models from a sample of 40 states that is known not to have all of them. `environment` sets `SAMPLE` and `JOBS`,
`spent` finds a violation when no time is left to replay it, and `unaudited` takes the audit of a ranking away.
`ranking` checks that discovery writes one safety certificate for a ranking alone and still proves the ranking after a step property fails.
`dealt` starts from every way to give each key a value, and the audit must find
one start and no other list. It also starts from two choices among a few values, and there the proof must have one start. `settles` proves the models of `development/` and finds the violations of its broken ones.
These were written for this lane, so that they settle is no evidence of coverage.
