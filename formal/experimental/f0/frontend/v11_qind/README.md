# Experimental induction for quantified properties

Run `just build BUILD LEAN`, then `just prove BUILD OUT LEAN DUMP SOURCE MODEL` here.
Use absolute paths for the build directory, a new output directory, stock Lean 4.37.0
and Spock's `surface_ast_dump`. SOURCE is relative to the repository root.
`just controls BUILD OUT LEAN DUMP SPOCK` takes a fresh output directory and the
absolute path of the engine. The experiment contributes no CLI or ledger verdict.

## What passes

For each selected occurrence, the kernel checks the equation from the exported graph
to the program, fairness and property. The statement is `QInd.Holds` in
[QRead](QRead.lean). It uses the existing behavior reader to expand fairness and
the two-state reader for property binders. Constraints, symmetry, watched views,
vacant fairness binders and unreadable fairness cannot be dropped. The action
and property binders can range over different values.

[QActions](QActions.lean) shows that splitting choices into jobs gives exactly
the original action, including faults. [QCheck](QCheck.lean) checks one symbolic
state shape for all starts and all successor branches. Each job splits only cells
demanded by the evaluator. The generated proof checks separate jobs in separate
declarations and must consume the entire job list. Its last theorem depends on
the graph equation and [QProof](QProof.lean), with the existing root audit.

For a response P leads to Q, every step from P and not Q must preserve P or reach
Q. A single clause must stay enabled there and every outcome must establish Q.
The clause can differ by conjunct. Indefinite stuttering cannot evade it. The fair
scheduler constructs a continuation from every reachable state. All changes of
every fairness clause must be genuine next steps. The proof covers every fair
behavior, including stutters, and requires defined atoms and fair actions. It
does not establish safety, deadlock freedom or any other property slot.

The untrusted writer uses the ordinary symbolic skeleton of the state type and
a start. No model name, reference answer or corpus list selects a rule. The
same search and replay budgets as the two-state sweep apply (90 seconds per
model, 240 per proof, 8000 MB per Lean process). An open request is inconclusive.

## Evidence

* `spock/specs/simple_allocator.spock`, `three_clients`. The direct rule checks
  6.0 (`clients_will_return`). Intermittent enablement checks 6.1
  (`clients_will_obtain`) and 6.2 (`inf_often_satisfied`). The decreasing
  measures are the sizes of the clients' outstanding sets. A resource held
  by any client blocks allocation until released. Spock reports success with
  400 distinct states and nothing unchecked. Each proof uses six cells, 36
  next jobs and 15 fairness jobs, without listing reachable states.
* [Two independent signals](controls/pair.spock) exercise weak and strong
  fairness. Spock finds a violation and the kernel refuses the proof with no
  fairness, fairness for only one signal, or a disabled helper. A fair change
  missing from next also fails the kernel check.

The intended consumer is the experimental f0 temporal driver. Integration
requires accepting the source binding and proof form independently, with
the other model obligations discharged separately.

## Intermittently enabled actions

An action that requires an available resource can remain disabled for long
intervals. A rank alone cannot prove it will run. [QDrain](QDrain.lean)
proves the following rule for a finite list of outstanding items.

1. While the list is nonempty, each next step leaves it identical or shortens
   it. Every result of a particular strongly fair action shortens it.
2. For each item there is a group of blockers. Each blocker clears repeatedly
   by a fair action. No new blocker may join a nonempty group. Consequently the
   group must clear together repeatedly. If it never cleared after some point,
   each blocker would eventually disappear for good.
3. While the item is outstanding and the group is clear, an actual branch of
   the strongly fair action has a changing result. If the list stopped shrinking
   before reaching empty, strong fairness would force another decrease.

[QWindows](QWindows.lean) checks positions in the state and action witnesses
inferred by [QWriter](QWriter.lean). Every membership and rank comparison uses
the symbolic state and its real successor. The checker also verifies the
proposed item domain. [QPlan](QPlan.lean) uses recurrence of the empty list to
prove either a repeatedly true goal or a response whose premise cannot be lost
before its goal. The action may have many branches. A single enabling branch
suffices, but the decrease is required of them all.

[The shutter control](controls/window.spock) separates strong from weak
fairness. Its second negative control leaves the outstanding list unchanged.
The kernel tries the original proposal against both changed inputs.

## Counterexamples

When induction fails, [QTrace](QTrace.lean) tries a round-robin schedule of
changing fair actions, sharing 300 trace states across starts and properties.
Revisiting a state only proposes a loop. The existing two-state checker must
establish that it starts legally, takes clean steps, meets every fairness
requirement and violates the selected formula. The result is `QInd.Broken`,
bound to the same graph and occurrence as the positive statement.

Both `acp_nb::all_abort` and `acp_nb::all_commit` fail at 4.0. Spock reports
a property violation after visiting 4,284 states in each model. Independent
16-state traces pass the kernel and root audit. The search is incomplete.
For example, it misses the counterexample that Spock finds when the shutter
control uses weak fairness. That case stays open and the positive proof fails.

## Queues and repeated actions

For a sequence field with a finite element type, the writer can try the orders
of distinct elements, including the empty order, within the usual cell
budget. This is an inductive hypothesis. [The queue control](controls/queue.spock)
also runs with two copies of each new element. Spock accepts the property
in both cases. The checker must refuse the second proof because the proposed
domain no longer covers the successors.

[QTotal](QTotal.lean) checks that predicates and guards return Booleans even
when the values of comprehensions depend on many unknown cells. For universal
step obligations [QBranches](QBranches.lean) can check a guarded body on a
larger domain after proving the guard total. Enabledness still requires a real
result of the guarded action. [QShared](QShared.lean) checks a common part of
the two linked programs for next and fairness. The kernel checks equality of
each shared action and its arguments, and a sufficient fuel bound. The control
swaps the arguments of two otherwise identical actions to test this binding.
Unmatched fairness jobs still require their own legality checks.

In `scheduling_allocator::three_clients`, this proves 6.0
(`clients_will_return`) using seven cells and 37 next jobs. Thirteen of the
16 fairness jobs share a next job. Spock accepts the model with nothing
unchecked. The other two properties remain open. Allocation is weakly fair
here, so availability at arbitrarily late times alone is insufficient.

## A discriminator and its payload

A state type can permit a command to be present with no payload. In that
case evaluating a handler on the entire type may fault even though it
never faults on a reachable state. [QInfer](QInfer.lean) pairs finite
discriminators with payload fields of the same record, discards exclusions
violated by starts or updates, and selects a subset sufficient to rule out
faults. The writer may try a potential map key before deciding all the map's
values. The order changes only the case split.

[QExclusions](QExclusions.lean) checks that each forbidden pair in a
successor would force a forbidden pair in the predecessor.
[QRestricted](QRestricted.lean) can discard a fault only by proving that its
source violates an exclusion. [QGrouped](QGrouped.lean) checks the bodies
of a guarded group of fair actions against next, including a separate
totality check for the guard. The original action still has to be enabled
whenever the response is pending. [QRegion](QRegion.lean) requires that
each state in the box satisfies the premise or the goal. The kernel checks
each initial state and every branch of next under the strengthened
invariant and proves existence of fair continuations in that region.

For `flash_with_mutex::live`, nine such exclusions suffice to check 4.4
(`rp_progress`). The replay covers 60 next branches and 44 fairness branches
after splitting guarded groups. Spock accepts the model with nothing
unchecked.

The independent [delivery control](controls/payload.spock) requires a
recipient while a delivery is pending. Spock reports a failed choice if the
recipient is missing at the start or after a send. Applying the original
exclusion to each changed source fails in the kernel at the corresponding
obligation. Both cases remain open for the property checker.

## A fair action with several stages

[QLearn](QLearn.lean) looks for a field whose value determines the response.
It assigns level zero to goal values. For each candidate fair action it
first looks for values that must advance to zero, then values that must
advance to a lower level already found. [QPairs](QPairs.lean) propagates
possible pairs of cell values through symbolic updates to propose exclusions.
The writer keeps those needed to rule out faults, prove progress or justify
another exclusion. This search has no role in the soundness argument.

[QStage](QStage.lean) checks that a positive level cannot increase on any
step. [QStages](QStages.lean) checks that level zero implies the requested
goal and that the original fair action is enabled at every positive level
and strictly decreases it on every outcome. This proves recurrence of zero,
which suffices for the response regardless of when its premise holds.
When the writer splits on a potential map key, every original start must
be covered. Each case must be closed under every step. No restriction on
future states or fairness is assumed.

For `flash_with_mutex::live`, this proves 4.3 (`inv_progress`). A pending
invalidation can turn into an acknowledgment before the message clears.
The two cases for the home node use 43 exclusions each. Requests 4.0 and
4.2 remain open. The independent [phase control](controls/phases.spock)
passes. Starting blocked or cycling back to the first stage produces a
Spock violation and a checked counterexample. The kernel also refuses
the original certificate on each changed source.

The search currently needs to match all fairness jobs to next jobs for
this rule. Different amounts of unfolding of nested calls can prevent a
match even for equivalent actions. Such a failure leaves the request open.
