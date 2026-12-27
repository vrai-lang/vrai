# One proof for every size (experimental)

A proof that a model is safe for **every positive number** of elements of one of its types, taken from the source alone.
`tcommit::three_rms` and `two_phase::three_rms` use the published source and invariant.
The two strengthened copies in `models/` remain separate benchmarks. The proof of
`two_phase_btm` uses the author's seven clauses and leaves fairness open.
Family results stay separate from single models. `barrier::six` is listed under **all admitted counts,
N from 1 to 16,777,216** (see "A constant that varies"). Beside it are the three models of `coffee_can`, proved in [`v11_number`](../v11_number/README.md), as

> **f0 safety + steps (partial: omits fairness & 2 eventualities), N = 1..=2^62 - 1 (Lean overflow-safe domain; Rust range cap 2^55 - 1)**

They are in no total for every size, not in the 294, and not counted as automatic discovery.

    just prove BUILD OUT LEAN DUMP spock/specs/tcommit.spock::three_rms RM=1..

names what varies and its domain, and the model file is not changed. For a type the domain is always every number from 1 up. One with an upper
bound, or that starts elsewhere, is refused. The claim records both, as `T` and `0 < N`. A request ends as `safe`, with the method,
its size and the cost, or as `open` with the reason. The two methods are those of docs/F0030-proof-direction.md:

- `symbolic-preservation`: every step preserves an inductive invariant, shown on a state that stays unknown. There is no small
  state anywhere. `just prove` tries it first.
- `cutoff-enumeration (bound=k)`: Lean proves that the states of up to `k` elements suffice for every size, computes `k` from the
  source, and goes through them.

## Symbolic sets

For a record containing one set of atoms, `FamilySet` can use a declared invariant
of the form `self.field.len() <= bound`. The set starts empty. A step chooses
an arbitrary atom and branches on membership and available space. It may keep
or clear the set, add the chosen atom while there is space, or remove it.
The bound limits the contents of the set. It places no limit on the atom count.

The proposal comes from the compiled actions. The kernel checks equality with
the actual initial run, invariant evaluation and entire transition at variable
size. In particular, a comparison with a different threshold cannot justify
an insertion. The proof checks every enabled alternative for preservation.
For deadlock freedom it uses a member when the set is nonempty and any atom
when it is empty and the bound is positive.

The CLI recipe `prove-sets` checks an entry and exit protocol and a cache with
a reset action. It also compares two broken protocols against Spock. Several
sets with related cardinalities and choices over powersets remain outside
this rule.

## The claim

`FamilyStatementV11.FamilyClaim g m T scope constraints pending deadlock` stands beside `SourceStatementV11.Claim` and changes
nothing in it. It says that, for every `N > 0` and every list `ls` of `N` names that are free in the source, model `m` of
`withAtoms g m T ls` loads, starts, and has no reachable state that fails. `withAtoms` changes the atoms of `T` and nothing else.

- `N` is a variable of the statement, and nothing in it is an upper bound. `exists_fresh` shows that each `N` has such names.
- The names must be distinct and avoid builtins, atoms of other types in the entry file, and the linker's
  visible keys and import aliases there. A local spec or model reserves its name. An unopened declaration
  in an import leaves its spelling free. These checks use the original graph. A failed load under free names blocks the proof.
- `at_source` gives today's `Claim` on the graph as it is written, and `at_size` gives it for every other size.
- `deadlock` says whether the source checks deadlock. It is `false` for `tcommit`, so a claim there says nothing about deadlock. It is `true`
  for `two_phase`, whose claim says that some step is always possible.
- The reader is `readC`, as in `Claim`.

## The bridge

    family_read p "graph.json" "model" "T"

gives the program `p.program N` with `N` as a variable, and these theorems:

| Theorem | It says |
| --- | --- |
| `p.varies` | the source gives `T` its atoms once, under free names |
| `p.described` | scope, constraints and open requests are the same at every size |
| `p.admitted` | admission passes for all free names, with the same plan |
| `p.reads` | for all names, `readC` gives `p.program N` with the states that `init` returns |
| `p.today` | `readC` gives `p.program` at the size of the source, on the graph as it is |
| `p.claimed` | `FamilyClaim` holds if `p.program N` starts and is safe for all `N > 0` (`SafeAt`) |

The command gets a graph, a model and a type, and has no other input. `FamilyReader`, `FamilyLoad` and `FamilyBridge` prove once, for any
source, the parts of the reader that look at the names: that they are distinct and not reserved, the table of constructors, and
the domain of a binder. The kernel evaluates the rest with the names as a variable, except for
assumptions of the form `!{x for x: T}.is_empty()`. For those, `populated_true` proves that collecting
the atoms and forming a set leaves at least one element whenever the list of names is nonempty.
The kernel checks the compiled function body and the complete list of assumptions. A predicate that
needs two atoms can hold at the source and marker sizes and still fail at one.

For a linked model, `FamilyRead` proves that inserting the variable list of atoms leaves the fixed keys
distinct and introduces no rival names for visible constructors. If a source quantifies over `T` in `fairness`,
or lists `T` in `symmetry`, admission also checks that `T` has atoms and that their names differ.
`FamilyEval` evaluates admission with these facts, and `p.admitted` is the result.
Such settings are not covered by the claim, which names them in its scope.

For constants, the original values are candidates. The kernel checks that loading the bindings under
every fresh list produces those values and passes their bounds. A lookup of a fixed atom scans even
the varying type for a second match. Fresh names cannot match that atom. A choice that accepts the first
element can use constructor zero because the domain is nonempty. The rest of the domain stays symbolic.
A constant that actually counts the elements cannot reuse the original count.

For `p.today`, the list of starts is taken directly from the run of `init`. For an `any` over a nonempty
domain, `FamilyRead` can prove once for an arbitrary choice that the body returns a nonempty list
without a fault. Induction over the domain then covers every branch, even for nested choices whose
product would be too large to write out. If the proof needs particular values (for example, a guard
filters some choices), the kernel evaluates the enclosing choice. Both paths must establish the same
successful run, including its full list of starts.

For the domain of a binder, the proof replaces one function inside the reader by an equal one. `abstract_constant` writes a copy of `readC` with
that function as a parameter, and the kernel checks that the copy is `readC` again when the parameter is the original. No statement mentions the copy.

Both safety methods read a tuple as a product with one constructor, just as the compiler does.
Its components keep their order and must each have a supported shape. For example,
[`controls/tuple.spock`](controls/tuple.spock) relates a map entry in `flags.0` to the Boolean in
`flags.1`. The symbolic and cutoff proofs both check this invariant for every positive node count.

## The proof by cutoff

    family_safe p "graph.json" "model" "T"

has the same input and proves what the bridge left open. It gives `p.safe` (`SafeAt` for all `N > 0`), `p.every` (`FamilyClaim`) and
`p.source` (today's `Claim` on the source as it is, which follows from `p.every`).

The first check considers every state satisfying the declared invariants. A few atoms
suffice to witness a bad step. For example, in `tcommit` these are the acting manager
and the pair compared by `consistent`. The kernel checks that the text of the
model gives this bound and that no such small view goes wrong.

Some small states are unreachable. In `two_phase`, consistency alone allows
a finished transaction manager with no decision message and no enabled step.
If the first check fails, the command explores the one-worker program from its
actual start. This search stops at a budget of 10,000 states. Exhausting it
leaves the request open. A worker's view keeps shared fields, its map entries
and set members that mention no other worker. The search supplies only a list
of these views.
Lean checks all starts and all combinations of the listed views up to the derived
bound, including steps taken by a different worker. Each combination must satisfy
the source invariants, avoid faults and gaps, have a step when required, and
keep every successor's views in the list. Missing reachable views therefore
block the proof.

For `two_phase`, a missing view needs one witness in addition to the acting
manager, and inconsistent decisions need two managers. The bound is two.
`safe_every` lifts these checks to arbitrary positive `N` using the fact that
a view retaining a given worker preserves its one-worker view. There is no
search for additional clauses. The cost grows with the combinations visited
by `pool`, which adds one atom at a time. The kernel checks the work in parts
under Lean's default heartbeat limit.

| File | What it proves |
| --- | --- |
| `FamilyShape` | what a view is, and that a view on one atom more is among finitely many (`ext`) |
| `FamilyExpr` | an expression that uses only atoms it holds gives the same on a state and on its view |
| `FamilyWindow` | how many atoms it takes to see that a condition is true, that it is false, or that it has no value |
| `FamilyAct` | the same for what a step gives, and for having no step |
| `FamilyPoint` | a retained worker has the same one-worker view |
| `FamilySafe` | `safe_every` |
| `FamilyCells` | a simultaneous assignment for each value in a finite view |
| `FamilyGuards` | checking that a guard returns a Boolean when either value suffices |
| `FamilyCarry` | transferring an invariant test when the operands are unchanged |
| `FamilyBranches` | independent checks of action alternatives, including progress |
| `FamilyCellSteps` | step preservation for all assignments in a group |

The same theorems apply to any program in the fragment. A refusal can report
a failed check at a small size even when that state is unreachable.
`family_breaks` replays a real trace when the source has one and the search finds it.

### Grouping finite views

In [the roster](controls/roster.spock), admission requires the worker's
own invitation. At each cutoff size, the same checks would run for all 64
settings of the notice board. The checker can keep all six entries symbolic,
even when an action changes one of them.

For the declared-invariant check, each record field or total map entry
can have its own finite cells. Lean checks that every value of the view
has an assignment, then uses the V11 symbolic evaluator. A split checks
every value of one cell. A leaf either rules out the precondition or checks
the entire step, including faults, the deadlock setting and the invariant
on every successor. Only a decided result can discharge a leaf.

In [a lease handoff](controls/leases.spock), the new grants replace
the old grants. When a group passes the entire successor check already,
the proof can use its hypothesis that the input satisfies the invariant
without splitting on the old grants. All starts and all successors still
have to establish the invariant. If the run needs a split or fails, the
checker can still exclude input states that violate the invariant.

In [lease renewal](controls/renewals.spock), each client's renewal
depends on its own pending bit. The checker can split several inputs
separately for each alternative, including each element of an `any`.
In [voyages](controls/voyages.spock), a sailor needs both a place on
the roster and a licence. The second question is local to sailors
on the roster. At each split the checker divides a budget of 24 local
cases among the children. A question that exceeds the remaining budget
goes back to the whole group.
Every case of every alternative must run without faults and preserve the
invariant on every successor. To rule out deadlock this way, at least
one alternative must have a successor under **every** case of its
split. Different portions of a group may use different alternatives.
For [pilot sessions](controls/sessions.spock) the start action requires
an inactive session and the end action an active one. Splitting that
flag lets each case establish its own successor while the assignment
bits stay local to the third action. Each split still covers the entire
domain, with all alternatives checked again on every child.

The independent check and the joint check share the search allowance
across all sizes. Either must cover the whole size it proves.

For [confirmation records](controls/confirmations.spock), filing and
confirming an entry writes the same value to both maps. This settles
the equality for that member directly. For other members the checker
can use equality from the input invariant. Lean checks every element
of the output domain. If a test is carried over, it must come from
an actual element of the input domain with the same operator and equal
operands. A new element cannot pass just because an old one did.

For [a shipment](controls/shipments.spock), both implications about
the parcel must hold. The checker treats conjunction and implication as
the source evaluator does, through conditional expressions. It considers
both paths that could give the required Boolean on the input. It must
establish the same guard and result on the output for each such path.
It can rule out a path only with evidence that the input guard or
result has the opposite value. An undecided test gives no such evidence.

In [the port signals](controls/signals.spock), a reverse update would
lose agreement, but it requires an input outside the authored invariant.
The checker can exclude an unsuccessful alternative only on assignments
where Lean establishes that the input fails the invariant. A pending
question about the input needs a split. Enabling that update between
distinct ports gives a violation on two ports.

In [the scanner model](controls/scanners.spock), each new reading gets
a review mark. A marked reading satisfies the implication whether or
not it differs from the baseline. Lean checks that both operands of
the comparison evaluate successfully. The guard therefore returns a
Boolean. Only then can agreement of both paths establish the result
without deciding which path runs. An unsupported or faulty guard
cannot be skipped this way.

In [reader notices](controls/notices.spock), the invariant requires
a notice when an edition changes and the reader has not muted notices.
After a notice, the implication holds for either value of the mute bit.
Lean checks that the operand of a negation yields a Boolean even when
its value depends on a cell. An invalid operand leaves the question open.

A `require` can also leave its truth value open. Lean checks that it
returns a Boolean and that the entire body is safe even when the guard
is ignored. The false case produces no successors, so this proof cannot
establish progress. For [displays](controls/displays.spock) a screen
can refresh when its message differs from the pending one. Copying its
own pending message is safe either way. The `prove-cutoff` recipe rejects
copies that can read another screen's message or deadlock at startup.

For membership and emptiness guards the checker can prove that the
collection evaluates to a list without deciding which members it
contains. This includes unions, differences and intersections when
both operands are lists. In [lines](controls/lines.spock) either
network can make a line available. Checking in must still activate
the same line. The `prove-cutoff` recipe rejects a copy that activates
a different line.

An invariant can require a key to stay in the union of two sets.
When the key is unchanged, Lean can transfer positive membership if
each possible member of either input set stays in at least one output
set. It checks this implication separately for every membership bit.
In [archives](controls/archives.spock) rotating editions swaps the
sets while keeping the featured article available. The `prove-cutoff`
recipe rejects featuring an article other than the one published.

For a set of flat values, one Boolean cell selects each possible
element in order. Every subset used by a view has such a selection.
In [the parcel model](controls/parcels.spock), this covers two sets of
couriers and a fixed set of possible badges per courier. Delivery depends
on collection by the same courier. A change to the badges can leave their
membership bits symbolic.

The evaluator can request a membership test of an unknown value, or a
comparison involving several cells. In [the readings model](controls/readings.spock),
recording the current connection flag in a set asks the first kind of
question. The checker tries every value of the flag. For a comparison it
splits a finite input with more than one value. The evaluator must still
resolve the question on each branch.

For [operator shifts](controls/shifts.spock), working requires both
training and a license. If local checks do not settle all questions,
the checker can divide a group across several proof parts. At a split
Lean checks the actual request and the complete list of child cases.
Each part checks at most 24 group nodes directly. The search has 10,000
group nodes across all sizes. If it runs out of nodes or a question
remains unresolved, the command tries the explicit pool.
The cutoff, initial-state check, lift to arbitrary size and specialization
to the original claim are shared. The `prove-cutoff` recipe also checks
the copy that admits a worker on someone else's invitation.

### Maps indexed by a fixed enumeration

A map keyed by the worker type loses the entries of workers omitted
from a view. A map keyed by a fixed enumeration keeps every key, in
constructor order. Lean restricts each entry instead. A one-worker
view takes the same entry at each fixed key, then takes that worker's
view of the entry. Extending a view extends the existing entries and
adds no keys to this map.

The cutoff checker accepts total maps over constructors without
payloads. It checks the initial list of keys against exactly those
constructors. For lookups and updates, the key must have the same tag
in both states and the tag must be in range. Keys of the varying type
continue to use the worker rule, even if both types have the same size
in the source.

The CLI recipe `prove-cutoff` varies the number of guards at two doors.
It rejects a copy in which one guard's clearance lets another through.

### Choosing from a fixed list

An `any` over a literal list can choose the same value in every view. The
checker tries Boolean and local field shapes and requires every value to be
its own view at the selected shape (`Sh.still`). It then checks the body at
that shape. A particular result, fault or gap needs only the witnesses of
that alternative. To see that no choice has a step, Lean combines the
witnesses for *all* the alternatives, including none for an empty list.

The CLI recipe `prove-cutoff` tries each subset of two fixed colors at
each station in `controls/palette.spock`. The station count varies. The
color set stays fixed. Letting another station’s readiness bypass the guard
allows a finished batch to lack its base color. This rule does not apply
to a powerset that grows with the population.

### Matching a local enum

A view keeps the constructor tag of an enum with no payloads. For an expression
such as `match self.vlc_state[v]`, the checker infers the shape of the value and
checks each arm against the same result shape. Only unguarded tags and wildcards
are allowed here. `arms_rel` follows the evaluator in source order. The same
arm runs in both states, or both evaluations report a gap. A gap still fails
the safety check.

In `voucher_life_cycle::three_vouchers`, one voucher witnesses a failure of
`consistent`. A step acts on one voucher, so the bound is two. The published
model disables deadlock checking. The controls also match inside a map update
in `lights.spock` and replay a cancellation after excluding it from the
`Done` arm of a copy of the invariant.

## The proof by an inductive invariant

    family_symbolic p "graph.json" "model" "T"

gives the same three theorems. The clauses of the invariant are the declared `invariants` and, if the source has one, the list that
its author calls `inductive`. The claim is about `invariants` alone. It names `inductive` as a setting that it does not cover, and the
clauses there serve only as the witness of the induction. The report says how many there are.

A variant with payloads can be stored in a field or a map. The checker proves that every argument evaluates before it
treats the result as an opaque constructor. This suffices for fault freedom and for preserving clauses about other fields.
It does not give a rule for pattern matching or for deciding payload equality from the tag.

`obligations` turns the model into goals: `init` gives a state, each clause holds there, each clause holds after each path of a step, and,
where deadlock is checked, some step is possible. A goal is a list of formulas that must contradict each other. They speak of two
things: that a field of the state, or an entry of one of its maps at a *named* element, is one of some constructors, and that two
names are the same element. A certificate closes a goal by five moves:

| Move | It does |
| --- | --- |
| `take` | names an element that a "some" promises |
| `use` | applies an "all" to a name at hand |
| `same` | splits on whether two names are the same element |
| `split` | splits on an "or" that stands in a guard or a clause |
| `absurd` | ends a branch: a name differs from itself, or no constructor is left for one entry |

No move goes through the values of an entry, so a certificate cannot list the states of an element. The kernel computes the
obligations and checks each certificate in a theorem of its own. The search for certificates is not trusted. It knows no name of a
source, and gives up at a fixed number of names or steps. If it fails, it says which clause and what facts are left.

| File | What it proves |
| --- | --- |
| `FamilyKind` | the kind of an expression: it has a value of that kind, without fault or gap |
| `FamilyForm` | the formula of a Boolean expression says what the expression evaluates to |
| `FamilyPath` | each result of a step comes from a path of the action, without fault or gap, and "no step" implies its formula |
| `FamilyClose` | a certificate that checks leaves no state of any size on which the goal's formulas hold |
| `FamilyInduct` | `safe_symbolic`: goals that all close give `SafeAt` for every `N > 0` |

It covers maps from `T` to variants without payload or to Booleans, and fields of such types. A state with a set, a number or a payload,
a `match` or `choose` in an expression, a comparison of two entries with each other, a count, an order and a quorum are refused.

### Partial maps with a varying key type

For a state consisting of an initially empty map from `T`, with no declared invariants or state bounds,
`FamilyControls` can check the step on an arbitrary list of entries. This case makes no assumption about
key presence or the values stored. The kernel checks initialization and every successor against the case.
An undecided Boolean guard such as `contains_key` requires proofs for both alternatives. An alternative
that can stop prevents the branch from guaranteeing a move. Reading a missing key can fault.

The CLI's `just prove-scopes` exercises insertion, a blocked full map and an undefined read.
The state proof leaves step properties out of scope.

## A constant that varies

    just prove BUILD OUT LEAN DUMP spock/specs/barrier.spock::six N=1..16777216

`barrier::six` is safe for each `N` from 1 to 16,777,216, from the source as it is published and with no clause from an author: every step
satisfies `barrier_property`, some step is always possible, and nothing faults. The report says what is and is not in the claim:

    safe     spock/specs/barrier.spock::six N=1..16777216
      listed    all admitted counts, N from 1 to 16,777,216
      proof     symbolic-preservation (clauses=0, inductive=0, goals=4, moves=11)
      checked   step_properties@3: barrier_property; deadlock; faults
      not said  N=0 (the reader refuses it); N from 16777217 (the reader refuses 16777217)
      programs  safe for every N > 0, no upper bound

`CountStatementV11.CountClaim g m o x lo hi` is a claim for each integer from `lo` to `hi` that model `o` may
give to the constant `x`, such as the `N` of `type Proc = 1..=N`. For each it says what `StepStatementV11.Claim` says with the outcome
`safe`, so step properties are in it, and it says whether deadlock is checked. Both ends are in the claim: the reader takes no empty range
and none with more than 16,777,216 values. So it is listed apart,
under "all admitted counts, N from 1 to 16,777,216" (`admitted` under `counts` in `targets.tsv`). It is not in the unbounded every-size total,
not in the 294 results for single models, and not counted as automatic discovery. If checked source semantics later cover every positive `N`,
the same entry moves over to the every-size total. That the reader refuses 0 and
16,777,217 is observed by running it, and no theorem says that it refuses all other numbers. `p.safe`, the theorem about the programs, has no upper bound.

### The bridge

    count_read p "graph.json" "model" "N" 1 16777216

proves what the reader makes of the source for each of these numbers (`p.reads`), that the claim describes the source in the same way
for each (`p.described`), and that `CountClaim` holds if the programs of `p.context n` start and are safe for each (`p.claimed`). `readS` loads
a model twice, the second time with its step properties, and both programs are in `p.context n`. The kernel evaluates a copy of the reader
in which the comparison of integers, the domain of a type and the run of `init` are variables, so it stops at each use of these. `CountEval` then gives
the value there with a proof (`CountReader` has the rules). `readS` itself does not change, and neither do its limits.

### The proof

    count_symbolic p "graph.json" "model" "N" 1 16777216

gives `p.safe`, `p.every` (`CountClaim`) and `p.source` (today's `StepStatementV11.Claim` on the source as it is). It is the proof by an inductive
invariant from above, with the same formulas, moves and search. `CountInduct` adds three things, each proved once for any program:

- **Numbers as elements.** The modules ask of an element only that comparing two of them gives what comparing their places gives (`Elems`). The
  atoms are one such list, and `lo, lo + 1, ...` is another.
- **The range check.** A state type with a range is checked after each step. `fits` compares the kind of the state with the state type and the table
  of types in the program, and `fits_within` proves that a state of a kind that fits passes the check. In that table the reader leaves out
  each part without a range, so the kind itself comes from the declared type, untrusted, and the kernel checks that it fits.
- **Goals about a step.** For each path and step property, a goal says that the property does not fail on the state before and the state
  after. The properties are in the second program only. `Fuller` proves that this one gives whatever the first gives, so a path of the first
  serves for both. A step from a state to itself is included, although today's semantics asks nothing of it.

`count_breaks` takes the same arguments. It replays a trace to a failing state or step at the number of the source, and concludes that
no `CountClaim` about that domain holds.

### How far it goes

Nothing in it is about one model, but **`barrier` is the only corpus model that `count_symbolic` proves**. Of 61 corpus files that end a range with a
constant that a model of the file sets, the bridge reads 8 at default heartbeats: `barrier`, `dining_philosophers_pcal`, `hanoi`, `history_ghost_map`,
`inner_serial`, `readers_writers`, `simple` and `simple_regular`. This was one constant and one model for each file. The proof refuses the other seven: four use
`N` in another way than through the list of its elements, two hold a type without a kind, and one has constraints. Of the files that
the bridge does not read, 25 have the constant as a number that the reader looks into, 17 exceed the heartbeats, and the rest differ.

These counts are from before the bridge kept folds and ranges that end at the number as terms. Since then it also reads `coffee_can` and
`pcr_clean`, which `v11_number` proves. The other files have not been tried again.

The proof takes a range that starts at 1 or at 0 and has `N` values. It refuses arithmetic and order on elements, an element that the source
names by its number, a range with other ends in the state, a list called `inductive`, constraints and a `terminal` predicate.

## What it does not cover

Each of these is refused, and none is read wrongly:

- a source that names an atom of `T` (`controls/named.spock`);
- a binder over a type that contains `T`, such as `(T, T)` or `Set<T>` (`controls/inner.spock`). `all a: T, b: T` is two binders, and is covered;
- a constant whose value depends on the atoms of `T` (`controls/sized.spock`);
- more than one type that varies;
- a model that has constraints or a `terminal` predicate, or, if a type varies, bounds its state type;
- by cutoff, deadlock if it takes a guard over all atoms to see that an action under `any a: T` is not enabled, and an invariant or a
  guard that is true only because of some atom among all, such as `exists a: T` as an invariant or `all` under `exists`
  (`controls/some.spock`). The other method covers both;
- a state that holds something other than Booleans, structs, variants, sets of those, and maps from `T`;
- an invariant that needs additional clauses when the one-worker views fail to
  close under steps or allow a bad combination. Authors can supply clauses
  in `inductive` or, for the cutoff, in `invariants`.

The evaluator keeps its limits on the subsets of a set, the maps between two sets and an integer range.

For example, `simple_allocator::three_clients` and
`scheduling_allocator::refinement` both choose a subset of `Resource` in
`next`. With 21 fresh resources, `readC` returns a binder budget gap before
the action can run. That one failed load rules out the every-size claim.
It says nothing about safety at the size in the file. Varying `Client`
keeps the resource domain fixed.

If the kernel rejects an equation proposed by the reader, the experimental
command can identify a failed constant-binding equation or a reachable
binder over `Set<T>` for the varying type `T`. It diagnoses the binder by
replaying the failed expression with a stop at that enumeration. This
replay runs only after failure and supplies no evidence for a verdict.

## Run it

`just build BUILD LEAN`, then `just check BUILD OUT LEAN DUMP`. On GitHub's runners it is the suite `family` of
`../v11_sym` (`just hosted <branch> family`). It takes the models of `targets.tsv`, whose sources are the pinned ones of the
census or such a source with more clauses, holds each to 600 CPU seconds and 8,000 MB, and allows Lean's three standard axioms and
no other. The controls:

- without `can_commit()` in `commit`, the invariants are not preserved with two atoms, and a failing trace of that source is replayed;
- published `two_phase` proves consistency and deadlock freedom. Removing the votes guard
  blocks both versions and gives a checked failing trace for two managers on the published version.
  The CLI recipe `prove-cutoff` checks the published version and the independent
  `controls/stages.spock` job queue, including a broken copy of each and concrete Spock traces.
- the bridge of one source is refused for the other, and so is a type that the model does not give atoms;
- `controls/late.spock` fails with three atoms and with no fewer, and is refused at three;
- `controls/stuck.spock` ends without a step, is refused for that, and its trace to the deadlock is replayed;
- each source named above is refused for its own reason;
- `two_phase_btm` is refused as published, without any one of the author's seven clauses, and without `terminating` (a state without a step);
- without `require self.tm_state == Commit` in `rs` it is refused, and a trace to two different decisions is replayed;
- a certificate of `tcommit` closes no other goal of it, and the one for `commit` does not close that goal without `can_commit()`;
- `controls/some.spock` is refused by cutoff and proved by the other method;
- five changed copies of `barrier` are refused, and then a failure at `N = 6` is replayed: two deadlocks, one with the last process
  blocked, two steps that break the step property, and one on which it faults. For each it follows that no claim about the domain holds;
- eight more copies are refused: another range as the key of a map (`1..=3`, `2..=N`), a bounded number, `p + 1`, `q < p` and `self.pc[1]` in a
  guard, an invariant that a step breaks, and a list called `inductive`. `fits` says no to a kind for a range with other ends;
- three copies are proved: one whose only steps go from a state to itself, one with `0..N`, and one with a declared invariant;
- a certificate of `barrier` closes no other goal of it, and those of `barrier` do not all close the goals of the copy without a guard;
- the bridge for a constant refuses a domain from 0 or to 16,777,217, a constant that the model does not have or has twice, a type of
  atoms, the bridge of a changed copy, and two copies that use `N` in a guard in a way that it cannot follow;
- the reader takes 4,097 atoms, one more than it once did. This is observed by running it. That it takes any number is `p.reads`.
