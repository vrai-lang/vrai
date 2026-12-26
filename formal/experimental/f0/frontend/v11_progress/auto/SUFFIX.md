# Experimental conditional recurrence

The [source driver](../README.md#checking-a-request-from-source) selects this proof for a
single property under state constraints. [The reader](../SuffixRead.lean) accepts a
universally quantified premise of the following shape, with a separate cutoff for each
assignment of the binders.

```
(all x { eventually(always(fn(s, t) { t == s || steps_to(s.action(x), t) })) })
    ==> always(eventually(goal))
```

This is schematic. The two states must have the model's state type. The reader expands
finite domains using the ordinary compiler for fairness families. Argument names come
from the binders. Both sides of the implication are named temporal formulas.
The model's fairness is read independently and may contain weak and strong clauses.

## What passes

1. Prove safety, including the state constraints and the original safety omissions.
   Exhibit an admitted start. Check the goal and all action instances for faults
   throughout the reachable states.
2. For every fair clause, check that all changing results belong to the model's
   next relation. If any clause is strong, require every such result to pass the
   state filters. [Scheduling](../ProgressSchedule.lean) then gives a fair
   continuation from every reachable state, independently of the premise.
   With only weak clauses, the checker can also prove a finite detour.
3. [Run two actions](../SuffixTasks.lean) from the same symbolic state. Prove their
   result sets disjoint by checking all pairs. The writer tries the first two
   instances. The kernel checks their membership and disjointness, along with
   totality of every remaining instance.
4. After both cutoffs, each change would have to be a result of both actions.
   [The tail is therefore constant](../ProgressSuffix.lean). At every reachable
   state, prove either the goal or the existence of a changing fair action.
   Both strengths of fairness exclude a constant tail in the latter case.

The [claim](../SuffixRead.lean) concerns the implication. It does not assert that a
behavior satisfying the premise exists. The kernel checks the binding to the source graph,
the symbolic safety proof and the proof of recurrence. The audit excludes the writer,
search and state closure proofs. As in the other experiments, the graph comes from
`surface_ast_dump`. This is an unsigned F0030 experiment. It earns no ledger credit.

## When an enabled change is excluded

[Weak service](../Recovery.lean) visits the clauses in turn. A visit ends when
the current clause is disabled or the scheduler takes an admitted change of that
clause. Until then the scheduler can take a different admitted model step, keeping
the same place in the queue. Each such step must lower a natural number. Thus every
visit ends. An action that stays enabled is served again and again. A strong
clause can be enabled infinitely often but disabled on every visit, so this proof
requires every clause to be weak.

[Search](../RecoveryHint.lean) tries a rank built from the state shape. For each
integer cell, add the sum of collection lengths minus that cell. Add the sum of
lengths once more, so shortening a collection can make progress when counters
also fall. [The checker](../RecoveryTask.lean) requires a positive old value and
a smaller new value, with successful checked arithmetic. It checks the path in
the original next relation and checks the filters on the resulting state. This
rank controls the scheduler only. The proof about **all** fair behaviors still
uses disjointness and the goal-or-enabled check.

If that last check fails, [the writer](witnesses.py) can conjecture that some
choice satisfies an action guard. It tries one nonempty domain at a time from
the existing term search, within the same shared search budget. The candidate
belongs to a separate graph for invariant discovery. The safety proof must
establish it from the original starts and preserve it under the original steps.
Only proved predicates on the unchanged predicate table can discharge readiness.

## Development evidence

The first two additional proofs over the [survey](README.md#beyond-the-temporal-search-limit)
are `replicated_log::exec_fair` and `replicated_log::effectively_false_a`. Each has
weak fairness of execution at each node. One premise restricts changes to executions
and the other restricts them to writes. Spock found both properties true on 1,363
states each. There are no hand-written parts for either request.

In the same file, Spock accepts `mc` and `effectively_false_b` on 1,363 states
each. Here a raw fair write may cross the state constraint. Direct admission
leaves both open. The detour rule can schedule other steps to make room.
The guard search proposes that some node has executed the whole log. That
node can write, so no fair run has a constant tail. Both implications hold
because their premises exclude every fair run. There are still fair runs
from every reachable state. Neither implication gives unconditional convergence.

Spock finds counterexamples to `stuttering` and `insufficiently_fair_a`, `_b`
and `_c`. The driver proves none of those four. Only the comparison with
Spock lists states. All search rules use the source structure alone.

[The controls](controls/paint.spock) require proofs under both fairness strengths.
Overlapping restrictions admit a fair cycle. A fair idle action admits a bad stutter.
Two further variants have no fair extension because a fair change violates the constraint
or is absent from the next relation. A full tray can be cleared before a fair
placement. The controls remove the clearing step, break the guessed invariant
and switch to strong fairness. They also require the kernel to reject four
misplaced certificates and a constant detour rank.
