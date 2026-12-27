# One proof for every size (experimental)

A proof that a model is safe for **every positive number** of elements of one of its types, taken from the source alone.
`tcommit::three_rms` and `two_phase::three_rms` use the published source and invariant.
The two strengthened copies in `models/` remain separate benchmarks.
For `two_phase_btm` the cutoff proof uses just the published invariant.
The symbolic proof uses the author's seven additional clauses. Both leave fairness open.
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
suffice to witness a bad step. For example, in `tcommit` the pair compared by
`consistent` suffices for a failed successor check. If neither manager acted,
both entries are unchanged. The kernel checks that the text of the model gives
the bound and that no such small view goes wrong.

For an action that binds the result of an `if`, either branch can supply a
candidate shape. `bindingShape` checks the guard and both branches against
the local expression rules before the result becomes a local variable.
The same test applies when checking for a blocked action. The door model in
`controls/permission.spock` exercises both the map lookup and the constant
constructor, with deadlock checking on.

For an operation in a local binding, the checker first tries the result
shape. If that is unknown, the first operand with an inferable shape
supplies a candidate. The same expression check covers every operand
and the operation itself. In `controls/invitations.spock`, the old set
determines the shape of a union and the old map that of an update.
The CLI recipe `prove-cutoff` also rejects a copy that lets one guest
accept another guest's invitation.

If a field stores a worker directly, a view must keep that worker as well.
The grouped checker counts one place for a worker ID, adds places across
record fields, and takes the maximum across constructors. A vacant optional
field needs no witness, but its type still reserves one place. The bound
allows for all occupied places in addition to the witnesses of the step
and the invariant. Lean proves the resulting view exists, including when
several references name the same worker. A map with a fixed number of
keys can store references in every entry. The checker multiplies the
allowance per entry by the key count. Sets and maps keyed by the varying
type still need to admit a view on any retained workers.

In [captains](controls/captains.spock), the state stores an optional crew
member. The bound is three for the acting worker, an invariant witness and
the stored captain. The `prove-cutoff` recipe also rejects a copy where one
person's training can qualify a different captain.

In [duty](controls/duty.spock), two fixed posts can each hold a worker
ID. The cutoff is four, allowing for both occupants, the worker signing
on and the worker witnessing a violation. The same recipe rejects a
copy that lets someone sign on using another worker's training.

Some small states are unreachable. In `two_phase`, consistency alone allows
a finished transaction manager with no decision message and no enabled step.
The command normally tries the declared invariants first. When every state has a view on any one worker, it can also
explore the one-worker program from its actual start. This search stops
at a budget of 10,000 states. Exhaustion leaves that attempt open. A worker's view keeps shared fields, its map entries
and set members that mention no other worker. The search supplies only a list
of these views.
Lean checks all starts and all combinations of the listed views up to the derived
bound, including steps taken by a different worker. Each combination must satisfy
the source invariants, avoid faults and gaps, have a step when required, and
keep every successor's views in the list. Missing reachable views therefore
block the proof.

The cutoff is the larger of two limits. The first covers a false or
faulting invariant. The second covers starts, faults, gaps, successor
closure and any requested deadlock check. Lean keeps growing the
views through the larger limit. It evaluates the transition and the
invariant separately, each through its own limit. A failed check
would have survived on a view that small.

In [signup](controls/signup.spock), one worker can change only
their own entry. The closed desk admits withdrawals. Opening it
without a capacity check allows a third signup. The CLI recipe
`prove-cutoff` checks that this failure still reaches the invariant
test even above the transition limit.

If the first replay fails its closure check, the command explores a
three-worker execution graph with the same 10,000-state limit. This graph
can show a worker observing another worker's action. When the projected
individual views give a smaller cutoff than pairs, the command tries to
prove closure of all their combinations first. In
[the assembly](controls/assembly.spock), a worker can arrive after the
session opens. The `prove-cutoff` recipe checks this at cutoff two and
rejects publication with an absent worker.

The command still tries pairs when the individual views do not suffice.
A third worker can change a shared field without acting on either member
of the pair. In
`controls/meeting.spock`, for example, the two unreserved desks can see
a meeting in progress while a third desk holds the reservation.

For each observed worker view, the proposal records which other views it
occurred with. Two distinct workers may have equal views, so the proposal
records that possibility only when two workers in the same state have
that view. Seeing a single worker is insufficient. Lean checks the resulting
predicate for all small states as before. A missing pair needs at most
two witnesses. The projection lemma preserves both workers' views and
whether the indices are equal. The replay size is independent of the cutoff.

The checker can also combine full individual views with pairs of entries
from the record's top-level worker tables. A missing individual view
costs one worker plus the witnesses for the step. A missing pair costs
two workers plus the witnesses for an alternative that can change those
entries. Lean checks every return before excluding an alternative. Each
table must come from the same position in the input record. A shared
update can still break the individual check.

This combination can admit more states than full pairs. The checker
tries it only for a smaller cutoff and checks closure and the authored
invariants again. In [floor](controls/floor.spock), only one nominee may
speak and the chair can open a session after a nomination. Two candidates
suffice. Enabling discussion after adjournment lets two candidates speak
together then. Losing the session field would allow that pair during
the session too. The checker falls back to full pairs at cutoff three.
The CLI recipe `prove-cutoff` checks both and rejects two nominations
in both variants.

The replay checks use a search tree of individual views. The one-worker
check requires a nonzero entry. Lean proves that a successful lookup
implies membership even for an unsorted tree. An omitted or misplaced
entry can still block the checks of starts and successor closure.
An extension adds the highest index. The checker visits indices in
descending order, so a missing new view can rule out the extension
before checking old pairs again. A pair filter still checks every
ordered pair in each accepted state, including a worker with itself.
The `prove-cutoff` recipe checks [posters](controls/posters.spock),
where each artist can hold any subset of five colors.

The replay checks can start with the shared fields of each proposed
worker view. Every retained state has at least one worker, so Lean can
take worker zero's view and erase its own entries. The result is a
view on zero workers. It keeps the fixed keys and the set members that
mention no worker, even inside a constructor. Starting from these
views avoids the product of all possible shared fields. Each positive
size still requires all combinations allowed by the filter.

The command tries each candidate in order of increasing population,
so a failure still names the smallest size that fails. On success it
uses the same groups of retained states to divide the proof into
parts. Each parent gets the consecutive group it produced, including
an empty group if none of its extensions survived. Lean checks those
extensions again from the parent state, so the grouping and stored
subtree sizes are outside the trust boundary.

The command estimates the state product with zero workers and with
the first two workers (one if the direct bound is one). If either
exceeds the replay budget and the shape supports replay, it tries
replay before grouped checks. A successful replay can lower the bound
even when grouped checks would also close. If replay fails, grouped
checks still run before explicit enumeration. A shape with stored
worker IDs still requires grouped checks. This only orders attempts.
The CLI recipe `prove-cutoff` checks a [registry](controls/registry.spock)
with thirteen shared channels and [stations](controls/stations.spock)
with no shared fields. Two stations have 10,201 possible pairs of
readings before filtering. Only the initial reading survives replay.

An invariant can need fewer witnesses than a transition. A failure of any
clause survives in a view containing its witnesses, so Lean checks the clauses
directly up to their maximum witness count, with a minimum of one worker.
In that case it checks starts, successor closure, faults and requested
deadlock freedom through the full cutoff. In `controls/relay.spock`, certification is
a shared Boolean. One channel suffices to see its value. A send names two
channels and a failed successor filter may need one more. The CLI recipe
`prove-cutoff` also checks a copy that uses the receiver's test result in
place of the sender's. This fails only with distinct channels.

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
| `FamilyBounds` | that all states of a cutoff shape satisfy the evaluator's range checks |
| `FamilyExpr` | an expression that uses only atoms it holds gives the same on a state and on its view |
| `FamilyRows` | which members of a union of local sets survive restriction, and which worker witnesses an evaluation failure |
| `FamilySeen` | the common witness and call rules for Boolean and set expressions |
| `FamilyAvailable` | when removing workers can only enlarge the right side of a subset test |
| `FamilyRanges` | how a bounded loop can keep its exact interval when a view has fewer workers |
| `FamilyMembers` | which workers to retain to keep one flat member and how to lift a view member |
| `FamilyTests` | when a comparison always gives a Boolean on related inputs |
| `FamilyTotal` | when a test always returns a Boolean in a restricted view |
| `FamilyWindow` | how many atoms it takes to see that a condition is true, that it is false, or that it has no value |
| `FamilyAct` | the same for what a step gives, and for having no step |
| `FamilyWrites` | when a worker's writes leave a view unchanged and which alternatives preserve worker tables |
| `FamilyCover` | how to preserve every disabled choice by retaining an owner of each fixed resource |
| `FamilyIdle` | share witnesses for repeated failed guards on the same state |
| `FamilyPoint` | retained workers have the same views and pair test |
| `FamilySafe` | `safe_every` |
| `FamilyCells` | a simultaneous assignment for each value in a finite view |
| `FamilyGuards` | checking that a guard returns a Boolean when either value suffices |
| `FamilyCarry` | transferring an invariant test when the operands are unchanged |
| `FamilyBranches` | independent checks of action alternatives, including progress |
| `FamilyCellSteps` | step preservation for all assignments in a group |

The same theorems apply to any program in the fragment. A refusal can report
a failed check at a small size even when that state is unreachable.
`family_breaks` replays a real trace when the source has one and the search finds it.

### Repeated guards

For deadlock, every alternative must be idle. The ordinary bound adds
the numbers of workers needed to show this for each alternative.
`IdleCheck.best` can use a smaller bound when several alternatives test
the same predicate just before returning. In `controls/signers.spock`,
one missing signature shows that all three calls to `ready` fail. The
step and invariant still need two signers, so the overall cutoff is two.

Lean checks that the predicate gets the unchanged state and the same
evaluation budget in each occurrence. It follows choices, action calls
that forward just the state, and guards that the local expression checker
accepts. Other subtrees keep their ordinary bound. Sharing affects only
the proof that there is no step. Faults and successors keep their original
bounds, and a gap in a restricted view still fails the check.

Two guards may also use opposite answers to the same test. Suppose one
guard can fail only if `e` is false, and the other is `c && !e`. If both
returned false, `c` must have returned false. Keep the first guard's
witnesses and those for the failure of `c`. If only one returned false,
keep its own witnesses. The checker tries adjacent pairs of distinct
calls in either order. Lean checks structural identity of the repeated
expression and uses evaluation at a common larger fuel to rule out
conflicting Boolean results. A fault or gap cannot stand in for a
false guard.

In [poll](controls/poll.spock), the members can vote until someone
vetoes or everyone agrees. Two members suffice for the deadlock check.
Changing the veto test in just the polling action blocks the second
vote after a single Yes. The CLI recipe `prove-cutoff` checks this
deadlock and rejects publication after just one Yes. A second change
uses distinct tests for a veto and a withdrawal. The deadlock now
requires one Yes, one No and one outstanding vote.

### When a worker updates only its own entries

A top-level choice of worker normally costs one witness, in addition to
the witnesses for the chosen branch and for a failed successor check.
For a record, the checker follows the worker and the input state through
binders and action arguments. Every return must give back the input or
copy each field from its original position, with optional updates at
the acting worker's key.

A view retaining that worker can replay the step. On a view omitting
the worker, the input is already a view of the successor. It passed
the same filter, so the successor cannot fail on that view. This saves
one witness for successor checks. Faults, gaps, deadlock, state shapes
and initial states still have their ordinary checks.

A choice can also follow one or more `require` guards. The checker
keeps the witnesses for each guard to succeed, then checks the
chosen worker's writes in the same state. In the nomination model in
[election](controls/election.spock), every flag must be down before
a worker is nominated. That condition stays true on every view. Two
workers suffice instead of three. Requiring only one lowered flag
allows the second worker to win too.

If a guard first checks that an input set is empty, replacing it
with the singleton containing the chosen worker also changes only
that worker's view. The test must refer to the same field. In
[box office](controls/box_office.spock), one customer suffices for
the check because the ticket starts unassigned and a sale records
who paid. Testing the waiting list instead leaves the ticket open
to resale. Two customers expose the lost assignment.

A guard can also need a witness just to return the input unchanged.
For [election](controls/election.spock), trying to win when somebody
has already won takes that path. Because the input passed the filter,
only a state-changing return can break closure. Lean checks that each
such path needs no extra witness in a view retaining the actor. It
recognizes an unchanged branch only when the return refers to the
tracked input. Two workers suffice to prove uniqueness. The CLI recipe
`prove-cutoff` rejects a copy that raises a second flag on that branch.

For a choice among actions, Lean takes the largest successor cost
after checking each alternative separately. A worker updating a
single bin can save a witness even if a different action closes
the shared lock. One worker suffices for [bins](controls/bins.spock).
An alternative that closes the lock must still pay for every witness
it needs.

In [two-phase commit with a backup](../../../../../spock/specs/two_phase_btm.spock),
each resource manager writes only its own entries. A failed attempt to
become the first failed manager returns the input. The two transaction
managers can update shared state but copy both worker tables.
The two witnesses for a failed pair check therefore suffice. For
a missing individual view, one other manager can witness the decision
guard. If both decision guards fail, the common test for a committed
manager must be false. Two managers also suffice for the deadlock
check. The CLI recipe `prove-cutoff` checks fault freedom,
deadlock freedom and `State::consistency` at every positive size and
keeps `fairness@6` open. It also rejects a copy in which a resource
manager can commit before the transaction manager decides.

The CLI recipe `prove-cutoff` checks a facility where workers enter
and leave independently. One worker suffices. If a departing worker
also closes the facility, the shared field changes and this saving
does not apply. Two workers expose the violation.

### Choosing a worker from a set

An action `any t in self.opened` can choose only workers in that set.
The domain expression must give a set of the varying type on related
states, with the same membership for each worker kept in the view.
A fault or gap in the domain must also survive restriction.

To show a step or a failure, keep the chosen worker and the witnesses
for its branch. To show a deadlock, go the other way. Every choice
available on the view was also available in the full state, and its
body must stay idle without keeping any extra workers. The empty set
offers no choices. This argument uses membership, so enumeration order
does not matter.

The CLI recipe `prove-cutoff` checks tickets that can be processed
only once opened. Allowing any open ticket to authorize a different
one violates the invariant at two tickets.

### Counting the members of an atom set

For a set of the varying type, restriction keeps a subset of the old
members. Lean checks that every member belongs to the domain and occurs
once, including when a literal chooses the same member twice. A true
`s.len() <= k` then stays true on every view. A false one stays false
on any view keeping the first `k + 1` members. The check uses the same
argument with zero for `s.is_empty()`. It needs a literal nonnegative
bound. The argument applies to a computed set if Lean proves the expression
respects the same restriction, including any evaluation failure.

In [dispatch](controls/dispatch.spock), both the guard and the invariant
look at the union of the responders reached by radio or phone. The same
person reached twice counts once. A call to a different person breaks
the limit of one. The `prove-cutoff` recipe checks both versions.

In `consensus::three_values`, a transition chooses a value only when
the chosen set is empty. A view that omits this value still sees
the empty set. Two values suffice to witness a failure of the
author's `inv`, giving a cutoff of two.
The source disables deadlock checking. The CLI recipe `prove-sets` also
tries a transition choosing two values with repetition. Lean proves a
limit of two for that copy and rejects a limit of one.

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

In [a lease handoff](controls/handoff_leases.spock), the new grants replace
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

When a local case needs another split after spending its allowance,
the outer proof can return to the first finite input the action needs
in the original group. In [records](controls/records.spock) this
decides which pair of revisions matters. Each pair then needs checking
only in the case that uses it. The `prove-cutoff` recipe rejects
letting a different clerk sign.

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

If the body asks for a smaller finite split than the guard does, the
checker can try that input first. Every child checks the whole action at
the original depth. In [heating](controls/heating.spock), checking
whether a room is online suffices to verify an adjustment even if
the current and desired settings remain unknown. The `prove-cutoff`
recipe rejects applying another room's setting.

For membership and emptiness guards the checker can prove that the
collection evaluates to a list without deciding which members it
contains. This includes unions, differences and intersections when
both operands are lists. In [lines](controls/lines.spock) either
network can make a line available. Checking in must still activate
the same line. The `prove-cutoff` recipe rejects a copy that activates
a different line.

A positive membership test on either side of a union also proves
membership in the union. The proof still checks both operands at
the remaining evaluation depth. In [boarding](controls/boarding.spock)
a booking from either channel covers the flight. The `prove-cutoff`
recipe rejects updating another passenger's booking.

An invariant can require a key to stay in the union of two sets.
When the key is unchanged, Lean can transfer positive membership if
each possible member of either input set stays in at least one output
set. It checks this implication separately for every membership bit.
In [archives](controls/archives.spock) rotating editions swaps the
sets while keeping the featured article available. The `prove-cutoff`
recipe rejects featuring an article other than the one published.

An action choosing from two or more literals can check its body once
using a fresh cell ranging over the list. Lean checks that the cell
cannot affect the input state, earlier bindings or facts. It then
instantiates the proof at each literal. If the check needs a particular
choice, the evaluator can still check the alternatives separately.
In [lamps](controls/lamps.spock) the two lamps receive the same
indication at one crossing. The `prove-cutoff` recipe rejects sending
it to lamps at different crossings.

Choices in a called action can use the same checks. Lean verifies
the argument values at the call site and checks the body in its own
frame at the remaining depth. In [issued gates](controls/issued_gates.spock), a
helper can issue a pass or cancel one. The issue action can share
one proof across passes even though cancellation needs to inspect
the old pass. The `prove-cutoff` recipe rejects recording a pass
at a different gate.

For a set of flat values, one Boolean cell selects each possible
element in order. Every subset used by a view has such a selection.
In [the parcel model](controls/parcels.spock), this covers two sets of
couriers and a fixed set of possible badges per courier. Delivery depends
on collection by the same courier. Each action updates only the acting
courier’s set membership or badge entry, so one courier suffices. A change
to the badges can leave their membership bits symbolic. The weakened
guard lets one courier deliver a parcel collected by another.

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
A joint check can put up to 24 group nodes in one proof part. When
alternatives split their own inputs, a single node can already check
up to 24 local assignments per alternative. Each outer split then gets
a separate proof part so the kernel can release temporary results.
For example, [manifests](controls/manifests.spock) checks a label
against one of six possible cargo declarations before shipping.
The `prove-cutoff` recipe also rejects permission to ship based
on the label of another crate.

The search has 10,000 group nodes across all sizes. If it runs out
of nodes or a question remains unresolved, the command tries the
explicit pool.
The cutoff, initial-state check, lift to arbitrary size and specialization
to the original claim are shared. The `prove-cutoff` recipe also checks
the copy that admits a worker on someone else's invitation.

### Fixed integer ranges

In [admissions](controls/admissions.spock), each holder has a level in
`0..=2`. The number of holders varies. Their levels keep the same values
in every view. The cutoff checker includes every integer between the
declared endpoints in the finite cases.

For a bounded state, Lean checks a second obligation. It compares the
proposed shape with the program's erased state type and constructor
table at arbitrary population size. Each range must fit inside the
declared bounds. A record must have the right fields, and a table
whose key type was erased must pass the check at each entry. A part with
no declared bound is erased to `never` by the reader. This proves
the evaluator's `within` check on each state preserved by the cutoff
proof, even when the authored invariant ignores a field.

The CLI recipe `prove-cutoff` checks both endpoints. It rejects
crediting another holder, as well as writing a level below zero or
above two while the authored invariant still holds.

A bound on a computed value can be narrower than the bound on its
destination. In [snapshots](controls/snapshots.spock), holders can
choose a level in `0..=1`. Their snapshots also allow `-1`. Lean
checks both endpoints and proves that every value in the inferred
interval is a member of the expected interval. The test widens the
choice past each end in turn and checks that both writes fail.

Order comparisons can use two different intervals or a literal.
In [ceilings](controls/ceilings.spock), the reached level starts
at `-1` and must stay at or below the holder's ceiling. Each operand
keeps its integer value in the view, so Lean can use the source
comparison directly. The negative control consults another
holder's ceiling.

### Quantifying up to a stored integer

The [training](controls/training.spock) example checks each level
below a worker's next level. For a signed worker it also asks for
a witness in the inclusive range. The first range starts empty.
The second must include its last element after a step.

The endpoints may come from bounded fields, variables or literals.
Lean checks both, then proves that the interval has the same entries
in the same order on the state and on its view. The outer bounds give
a maximum length and an interval containing every entry. For `all`
and `exists`, the witness budget pays for up to that many continuing
tests plus the deciding test. The evaluator still runs the actual
interval and stops at the first deciding result, fault or gap.

In [checkoffs](controls/checkoffs.spock), the next level starts
one above the stored level. A second quantifier ends one below
it. The checker adds the lower bounds and the upper bounds for
addition. For subtraction it subtracts the largest possible
right operand from the smallest possible left operand for the
lower bound, and conversely for the upper bound.

Lean proves that every successful result lies inside that interval
and that evaluation agrees even on overflow. The source operation
still checks its signedness and bit width. The `prove-cutoff` test
increases a guard's offset so that repeating a legal step overflows.

In [passes](controls/passes.spock), the worker's last badge slot
can be `-1`, but there is no badge with that slot. The test
`n != -1` rules out that endpoint in the true arm. When a check
fails using the full interval, the checker can try again there
with a lower or upper endpoint removed. Lean uses the actual
Boolean result to justify the smaller interval. The other arm,
faults and gaps retain the original rule.

### Iterating over a group from a fixed choice

In [rosters](controls/rosters.spock), one call asks whether every
desk in a roster has signed and at least one has signed. The roster
can be empty. The outer choice is a literal list, so a view can
keep each roster exactly as written.

If the ordinary check fails, the checker tries an ordered list as
the local shape. It proposes a cap from the longest group. Lean
checks each candidate's length and every element against a common
shape. It proves that passing this local into a function preserves
the actual sequence. Either quantifier can then use the same witness
budget as a bounded interval.

An ordinary set in the state has only a membership guarantee.
That alone cannot justify reordering a test that might fail before
it reaches the deciding element.

### Sets of tuples with bounds

A [stamp](controls/stamps.spock) pairs a level with a holder.
Dropping that holder from a view drops the stamp too. Checking only
the pairs that survive could miss an out-of-range level. The set
relation therefore requires each member on each side to fit its
shape at that size and at any larger size. The latter lets an
extended view keep the stamps it already had.

Lean checks this whenever a set is built or restricted. It checks
each tuple field against the erased type in order, then proves the
evaluator's bounds test for the entire set. The `prove-cutoff`
recipe also tries a stamp below and above the interval.

### Testing members of a stored set

In [tags](controls/tags.spock), a worker may sign an empty slot or
repeat a signature already there. The tests inspect the two fields
of each pair. The set relation preserves membership but allows the
view to visit entries in another order. Both insertion and removal
use a tuple carrying the actor. A view omitting the actor therefore
sees neither edit. This lowers the cutoff from five to four. Omitting
the owner check still lets a second worker sign the same slot.

For a flat element type, Lean proves that each entry in the view
comes from an original member. To retain a particular original
member it suffices to keep its worker fields. The bound adds the
field counts of a record and takes the maximum across variants.

A separate check requires the test to return the same Boolean on
every related pair. It covers conditionals, equality and inequality
on literals, variables and projections from a single constructor.
If every entry lets the loop continue, every entry in the view does
too. Otherwise the view can keep one deciding entry. Even if another
entry stops the loop earlier it gives the same Boolean, since every
test in the view returns a Boolean. Evaluating the domain can still
fail, and the original fault and gap rules apply there.

### Stopping early on a fixed list

The [clerks](controls/clerks.spock) invariant asks whether some
desk is vacant. A view that omits a worker may find an earlier
desk vacant as well. Keeping the witnesses that establish vacancy
for one desk suffices if every test in the view returns a Boolean.
A fault or gap on the way to that desk could hide the answer.

Lean checks totality separately for the smaller view. The check
uses typed reads, set membership, comparisons of bounded integers,
Boolean branches, calls and loops over workers or ordered groups.
It allows the two views to disagree on earlier tests. The deciding
test itself must still agree by the ordinary witness rule.

This saves workers for a successful existential or a failed
universal. A full traversal keeps the old bound, as does any
test whose totality is unknown.

### Stopping early on a computed list

The same rule works when an integer range or an ordered group
supplies the list. In [ranks](controls/ranks.spock), one clearance
level must exceed every worker's level. Earlier levels may fall
short for different workers. Keeping the witnesses for one winning
level suffices, even when the upper endpoint depends on the state.

The loop still evaluates the domain first. Lean checks that both
views see the same ordered list within the proposed length bound,
or both encounter a fault or gap. The proof uses the actual list
when locating a deciding member. An empty range cannot supply one.

### A range inside an earlier test

In [levels](controls/levels.spock) each candidate threshold starts
a second loop one level higher. The deciding candidate is enough
only if computing **every** earlier interval is safe. Lean checks
the endpoints in the restricted view. For a literal or a local,
field or map read, it obtains a value and enclosing interval.
For addition or subtraction it checks both operands and requires
the enclosing result to fit the operation's width and signedness.

This check runs at each operation. An intermediate underflow can
survive even if later terms would cancel it. The `prove-cutoff`
control makes the first candidate underflow while the second would
succeed. The shorter bound is unavailable in that case.

### The witness for a fault inside a loop

A guard such as the one in [bands](controls/bands.spock) might
require different workers to rule out each of several clearances.
If the loop stops with a fault, must the proof also keep all
those workers to rule out an earlier successful clearance?

When Lean has proved totality in the smaller view, it suffices
to keep the witnesses for the stopping test itself. In every
related view keeping them, the test must agree with the original
result at that member. Since it returns a Boolean in that view,
the original result there cannot be a fault, gap or non-Boolean.
The argument needs the witnesses even for this contradiction.
It does not assume that arbitrary original environments are typed.
The domain is still checked separately before any iteration.

### Short-circuit tests

For `c || e` to be true, keeping a witness for either true operand
suffices if `c` returns a Boolean in every related view. If `c` was
false and becomes true, the view stops early with the right answer.
The same argument works for a false `c && e`. An expression checked
under a guard still needs that guard to hold in the original state.

Lean checks totality separately, including both arguments of equality
and membership in a literal list. It leaves the costs of faults, gaps
and the other Boolean result alone. The CLI recipe `prove-cutoff`
checks both cases and an overflowing left operand that precedes a
successful right operand.

### Maps indexed by a fixed enumeration

A map keyed by the worker type loses the entries of workers omitted
from a view. A map keyed by a fixed enumeration keeps every key, in
constructor order. Lean restricts each entry instead. A one-worker
view takes the same entry at each fixed key, then takes that worker's
view of the entry. Extending a view extends the existing entries and
adds no keys to this map. For replay, both the worker's view and
the shared fields use one pass over the entries. Lean checks that
mapping the values preserves the complete list of keys.

The cutoff checker accepts total maps over constructors without
payloads. It checks the initial list of keys against exactly those
constructors. For lookups and updates, the key must have the same tag
in both states and the tag must be in range. Keys of the varying type
continue to use the worker rule, even if both types have the same size
in the source.

The CLI recipe `prove-cutoff` varies the number of guards at two doors.
It rejects a copy in which one guard's clearance lets another through.
In the [office](controls/clerks.spock) control, seven desks give
16,384 possible assignments for two workers. Replay keeps only the
empty assignment. Withdrawing another worker's assignment instead
of one's own leaves an occupied desk.

### Rebuilding a map over fixed keys

A comprehension may compute a different entry for each fixed key.
The input list must contain the constructors in order and the pair
must reuse the bound key unchanged. Lean checks the value expression
with that key added to the local frame. It follows the evaluator's
ordered collection of pairs up to a fault or gap, or proves that the
result is a total table with related entries at every key. This
requires keeping all keys.

In `controls/catalog.spock` each verified editor can publish a selected
entry and sign the catalog. The invariant says a signed catalog has
at least one published entry. The `prove-cutoff` recipe rejects a copy
in which an unverified editor can sign an empty catalog.

### Rebuilding the worker map

In a returned state, a comprehension can emit a pair for each worker.
Its key must be the bound worker, and its value must pass the local
expression check in that worker's environment. On success, every view
computes the corresponding entries for the workers it retains. If a row
faults or hits a gap, the view needs to keep the first failing worker.
Restriction preserves order, so all earlier retained rows still succeed
and evaluation stops with the same kind of failure. A constructor also
stops at the first failing field. This costs at most one extra worker
for a failure across all fields and none for a successful return.

The CLI recipe `prove-cutoff` checks both a call that initializes every
member's report (`controls/reports.spock`) and an update that depends
on which clerk is issuing a form (`controls/filings.spock`). It rejects
one copy that lets a member sign a blank report based on another
member's work, and another that lets a clerk issue a receipt using
another clerk's registration.

### Function calls inside values

The local expression checker follows a call when it can infer the shape
of every argument. Lean checks the function lookup in the same program
text for each population size. It evaluates the arguments in the caller
and the body with just the arguments in reverse order. The check spends
one level of fuel for the call. A gap or fault in an argument is still a
gap or fault, even when the function ignores it.

In `controls/worker_inspections.spock` a nullary function clears a fixed map
at initialization and after each inspection. A two-argument function
updates a worker's result. The `prove-cutoff` recipe also checks that
a worker cannot sign off using another worker's result.

A lookup in a literal map can use a separate rule. Lean checks that
the key has the same value on both sides of a restriction and that
every row contains a value that can stay unchanged at the requested
shape. Both lookups follow the same rows in order. A missing key
faults on both sides and still blocks a proof of fault freedom.

In [riders](controls/riders.spock), a fixed map gives the zone for
each plan. A change of plan must update the same rider's pass. The
`prove-cutoff` recipe also tries a copy that updates another pass.

### Comparing entire maps

A difference at a fixed key survives a view if equality at that key
survives in both directions. `comparable_eq` proves this for maps with
fixed keys, recursively down to flat values. The proof uses the map's
total constructor order. A set's relation describes membership and
does not justify this equality check.

A map indexed by workers can lose its only differing entry. In a guard
or invariant, `compare_tables` keeps one worker where the two maps
differ. Equal maps need no extra worker. Lean checks both expressions
at the same map shape, including faults and gaps, and requires that
equality at each retained row survives restriction in both directions.
In [relays](controls/relays.spock), the two maps record delivery and
receipt. Marking every message as delivered while recording only one
receipt first breaks agreement at a different relay. The `prove-cutoff`
recipe checks both versions.

In `controls/panel.spock` an inspector can seal a panel if it equals the
all-off map. Resetting checks inequality. The `prove-cutoff` recipe also
tries a copy where an inspector who has yet to seal can switch on a
panel already sealed by another inspector.

### Choosing from a fixed list

An `any` over a literal list can choose the same value in every view. The
checker tries Boolean and local field shapes and requires every value to be
its own view at the selected shape (`Sh.still`). It then checks the body at
that shape. If the body fails to check, the checker tries the remaining
shapes. A particular result, fault or gap needs only the witnesses of
that alternative. To see that no choice has a step, Lean combines the
witnesses for *all* the alternatives, including none for an empty list.

The CLI recipe `prove-cutoff` tries each subset of two fixed colors at
each station in `controls/palette.spock`. The station count varies. The
color set stays fixed. Letting another station’s readiness bypass the guard
allows a finished batch to lack its base color. This rule does not apply
to a powerset that grows with the population.

In [ports](controls/ports.spock) either permission also fits the first two
tags of the status type. Updating the permission map requires the narrower
shape. The same recipe checks that only ports with permission can activate
and rejects a copy that lets a different port supply permission.

### Passing values to actions

Action arguments can include constructors such as `Some(t)` and `None`.
When an expression does not specify its own shape, the checker tries
shapes from the local context and Boolean. The same constructor tag may
fit several shapes. A candidate works only if the argument checks at that
shape and the callee checks with it in its frame. Lean checks the argument
evaluations, including a fault or gap before the callee runs. Both the
step and deadlock analyses use this rule.

In `controls/tokens.spock`, the two token colors and the optional token
share a constructor tag. An action records both grants and revocations.
The `prove-cutoff` recipe rejects a copy where one operator can obtain a
token on another operator's training.
### Set intersection and difference

For each retained element, membership agrees in both inputs. The
evaluator filters the first set by membership in the second set for
intersection, and by nonmembership for difference. `filter_rel` proves
both filters preserve the view. This does not assume that the number of
elements stays the same.

In `controls/access.spock` a grant needs a request and an approval for
the same user. Withdrawal removes that user from approvals and grants.
Adding or removing just the acting user leaves all retained memberships
unchanged when that user is omitted. Lean checks that the left operand
is the original field and the singleton names the actor. One user
therefore suffices. The CLI recipe `prove-cutoff` also tries using
another user's approval, changing the source field and intersecting
instead of subtracting. Each breaks the invariant at two users.

A singleton may also contain a message. If the constructor stores
the acting worker in an atom field, every view of that message must
include the actor. Lean looks up the constructor's row by tag and
checks the field against the action's bindings. It checks the shape
of the entire successor independently, including other fields of
the message. This applies to `PreparedMsg` in `two_phase`.

In [delivery](controls/delivery.spock), marking a recipient done
also adds a notice with a priority flag and that recipient. A view
omitting the recipient sees neither change. One recipient suffices
for the proof. Sending the notice to an independently chosen
recipient breaks the invariant with two.

### Testing sets of fixed values

A terminal can hold a set of badges whose type stays fixed as terminals
vary. Lean checks that every member of each set has a valid fixed shape.
Each such member relates to itself, so the view of a retained terminal
has exactly the same members. Emptiness and subset tests therefore need
no extra worker. This argument uses membership only, independently of
order and duplicates. It does not apply to sets of terminals.

The CLI recipe `prove-cutoff` checks the invariant that every badge used
at a terminal was issued there. Letting one terminal use a badge issued
at another breaks that invariant with two terminals.

### Collecting a set unchanged

For a comprehension such as `{t for t: Tool}`, each iteration emits its
bound variable once. Lean checks the evaluator has enough fuel for that
body and proves that the collected list equals the input list, in order.
The input must itself check as a set, and its evaluation can still fail.
The enclosing set conversion still sorts and removes duplicates.

The CLI recipe `prove-cutoff` checks a workshop that stocks every tool
before starting work. A copy that accepts a hammer at any workshop lets
another workshop start without its saw.

### Collecting a set from every worker

For `{self.bins[n] for n: Node}.flatten()`, an item occurs in a view
exactly when some retained node holds it. Lean proves this for any local
expression that checks as a set of fixed values, including when different
nodes hold identical sets. An empty union stays empty. A nonempty union
needs one owner to witness nonemptiness. A fault or gap while collecting
rows needs the first failing node, since the view preserves worker order.

The CLI recipe `prove-cutoff` checks a shared lock that can close only
if every bin is empty. A copy that tests for just one empty bin can close
while another bin holds a letter.

### Checking availability

A permission held only by a removed station can look free in the
remaining view. This can change a failed subset test to a successful
one. To keep a failed test false, Lean picks one missing permission
and retains an owner if needed. A successful test stays true without
any extra stations.

The checker follows one union of local sets through function calls,
difference from a local set and intersection with a local set. It tracks
whether each operation preserves presence or absence. The final set
must preserve presence and the requested set must be local. Each row
must have the same fixed element shape. The proof also checks argument
evaluation and preserves the first fault or gap.

The `prove-cutoff` CLI recipe checks print stations with an exclusive
permission. A copy that ignores existing owners can let two stations
hold that permission.

### When every choice is disabled

To see that no worker can reserve a seat, a view must preserve all
the failed attempts at once. A separate witness for each person would
give no bound independent of the population.

If the ordinary deadlock check has no bound, the checker tries each
state field that maps workers to sets of fixed, flat values. It adds
the size of the value domain to the witness bound for that attempt.
For each value present in the table, Lean chooses one worker whose row
contains it. Any view retaining those workers has exactly the same
union of rows. Multiple workers may hold the same value.

Only a collection reading that table directly at the bound worker
gets this stronger guarantee. Both answers to an availability test
then survive on the same view. The argument applies to the proof of
idleness alone. The checks of transitions, states and invariants still
use ordinary views.

The CLI recipe `prove-cutoff` checks a reservation system. Ignoring
current owners permits a double booking. Disabling returns can leave
everyone blocked after one reservation.

### Equality of fixed sets

For a set whose elements are flat and contain no workers, a view
preserves all memberships. The evaluator compares the underlying
lists, so the proof also needs strict order. Lean requires that
order of literals, proves it for normalized sets and filters, and
puts enumerated sets in the evaluator's order when constructing and
extending a view. A raw list of expressions with no order guarantee
qualifies only at length zero or one. This check concerns the set's
elements. A worker can index a table of these sets.

The `prove-cutoff` recipe checks [seals](controls/seals.spock). Each
worker must collect every seal. Allowing another worker to use the
completed set violates the invariant at two workers.

### Equality of worker sets

A view keeps the membership of each retained worker. For two equal
sets the resulting lists are equal too, since the worker sets on both
sides are in strictly increasing order. For unequal sets, one worker
present in exactly one set witnesses the difference. Lean also checks
the full population expression `{w for w: Worker}` against the population
of each view. This argument applies to `==` and `!=` on worker sets.
The existing evaluation checks still cover faults and gaps.

The CLI recipe `prove-cutoff` checks [release](controls/roll.spock).
A copy that lets some workers release before everyone confirms
violates the invariant at two workers.

### Quantifying over a set of workers

For `all v in self.admitted` or `exists v in self.rejected`, membership
alone cannot determine what the evaluator sees. A predicate can fault
before a later worker would have stopped the search. Lean checks that
the set contains workers of this population in strictly increasing
order, including after a union and when extending a view.

Membership for every retained worker must agree in both states. A
predicate result that continues the search must survive restriction
without any extra witnesses. The first worker to stop the search stays
in the view along with the witnesses for its result. Every earlier
member still in the view must give the continuation result. This also
handles a fault or gap at that first worker. The domain expression itself
must agree on all views.

The `prove-cutoff` recipe checks both quantifiers in a screening policy.
Allowing a rejected visitor to pass because another visitor was never
rejected breaks the invariant with two visitors.

### Choosing a fixed set

A list of groups can be literal even when no state field holds a
group. The checker also tries sets of the same local shapes after
its original candidates. It still checks that each literal is its
own view before using the shape for the body.

In [teams](controls/teams.spock) a desk indexes a table of workers.
A team is a fixed set of desks. An action chooses a team and the
invariant quantifies over the teams. The CLI recipe `prove-cutoff`
also tries counting another worker's signature.

### Quantifying over a fixed list

For `all` and `exists` over a literal list Lean checks the same condition
on the elements as for `any`. A fixed list lets the body use witnesses even
when the search continues. For each possible result the bound covers both
stopping at the head and paying for a continuing head plus the rest of
the list. Lean follows the original order up to the first deciding element,
fault or gap. An empty list needs no witness.

If the same constructor tags fit several types, the checker tries each
candidate until both the domain and the body check at the same shape.
In [inspections](controls/inspections.spock), the two checkpoint tags
also fit the first two train phases. Membership of a checkpoint in a
train's inspection record needs the checkpoint shape. The `prove-cutoff`
recipe checks the guard and the invariant and rejects a copy that lets
one train depart on another's record.

In `controls/clearances.spock` the guard asks whether any required code is
missing. The invariant checks every code for everyone who entered. Letting
a colleague's clearances count violates the invariant with two employees.
The CLI recipe `prove-cutoff` checks both versions.

An action can also choose a member of a set whose element type stays
fixed. The set may change from step to step. For a given state, Lean
checks that each choice remains available on the view. For deadlock,
every choice on the view must come from the full state, and the body
must stay idle without extra workers. An empty set gives no step even
when the body always succeeds.

In [gates](controls/gates.spock), an empty pass set enables loading passes.
The next step chooses a pass and a gate. The `prove-cutoff` recipe checks
that only prepared gates open. It also tries a copy that lets one gate use
another's preparation and a copy stuck with no passes.

### Quantifying over sets of fixed values

The evaluator stops `all` at the first false result and `exists` at the
first true one. An earlier fault or gap stops either loop. Membership
alone cannot justify visiting the same prefix. Lean checks that fixed
sets have distinct members in increasing value order. Small views also
enumerate these sets in that order. Equal membership then gives the
same list on both sides, even when the set changes from step to step.

Continuing to the next member must require no extra workers. The first
decisive member needs only the witnesses of its body. An empty domain
returns true for `all` and false for `exists`. A raw list of several
fixed values must pass through set construction before this check can
use it as a set.

In [switches](controls/switches.spock) a guard looks for a blue light.
The invariant relates each light to every switch. The `prove-cutoff`
recipe checks a set built in reverse order and rejects a copy that lets
one switch use another's latch.

### Matching a local enum

A view keeps the constructor tag of an enum with no payloads. For an expression
such as `match self.vlc_state[v]`, the checker infers the shape of the value and
checks each arm against the same result shape. Only unguarded tags and wildcards
are allowed here. `arms_rel` follows the evaluator in source order. The same
arm runs in both states, or both evaluations report a gap. A gap still fails
the safety check.

In `voucher_life_cycle::three_vouchers`, one voucher witnesses a failure of
`consistent`. A step updates only that voucher’s entries, so the bound is
one. The published model disables deadlock checking. The controls also
match inside a map update in `lights.spock` and replay a cancellation
after excluding it from the `Done` arm of a copy of the invariant.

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
- an invariant that needs additional clauses when both replay checks fail to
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
- symbolic preservation refuses published `two_phase_btm`, copies without any one of the author's seven clauses, and a copy without `terminating` (a state without a step);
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
