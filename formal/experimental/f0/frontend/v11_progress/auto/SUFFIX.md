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
2. For every fair clause, check that its changing results belong to the model's
   next relation and pass the state filters. The starting state already satisfies
   those filters. [Scheduling](../ProgressSchedule.lean) then gives a fair
   continuation from every reachable state, independently of the premise.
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

## Development evidence

The two additional proofs over the [survey](README.md#beyond-the-temporal-search-limit)
are `replicated_log::exec_fair` and `replicated_log::effectively_false_a`. Each has
weak fairness of execution at each node. One premise restricts changes to executions
and the other restricts them to writes. Spock found both properties true on 1,363
states each. There are no hand-written parts for either request.

Spock also accepts `mc` and `effectively_false_b`, but a raw fair write may cross the
state constraint. Direct admission leaves both open. Spock finds counterexamples to
`stuttering` and `insufficiently_fair_a`, `_b` and `_c`. The driver proves none of
those four. Only the comparison with Spock lists states.

[The controls](controls/paint.spock) require proofs under both fairness strengths.
Overlapping restrictions admit a fair cycle. A fair idle action admits a bad stutter.
Two further variants have no fair extension because a fair change violates the constraint
or is absent from the next relation. The test also substitutes incorrect inputs into
four checked certificates and requires kernel rejection.
