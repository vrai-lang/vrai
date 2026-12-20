# In-scope F0029 refusals

Minimized programs inside the F0029 fragment (atoms, actor choices, generic helpers, checked
arithmetic, range types and aliases, maps and sets, initial choices, constraints) that the
installed driver refuses. They go to the f0029 lane. Every run includes them as `refusal.*`
cases and prints each one's current F0029 status under `REFUSAL`; a refusal that turns into a
certified result needs a review of its cells, not a change here.

Found in the run over the corpus and seeds 161:320 (driver pins `3c456940eadb7899`), then
minimized with `shrink.py` against the same F0029 status and message.

Three of the messages share one cause: the model binds an atom type that no action parameter
uses (the atom may appear in a field, an initial `any p: Port` or an inline binder in `next`).
Giving one action a `p: Port` parameter makes each of the three programs certify.

| File | F0029 answer | What triggers it |
| --- | --- | --- |
| `atom-type-without-parameter.spock` | unsupported, `F0029.Machine.Stop.declarations` (18 cells) | the shared cause alone |
| `atom-type-with-inductive.spock` | unsupported, `requested model frame, declarations or typing` (10 cells) | the shared cause with an `inductive` entry |
| `atom-type-with-constraints.spock` | unsupported, `expected a final nonempty list of resolved state constraints on an inline model` (8 cells) | the shared cause with `constraints` |
| `generic-bool-invariant.spock` | unsupported, `invariant N (Owner::chosen): open scalar` (7 cells) | an invariant returning `Choice::<Bool>::pick(..)`, a generic helper |
| `excluded-successor.spock` | inconclusive, `constraint fault or failed invariant on excluded successor` (1 cell) | the only successor breaks the invariant and the constraint; Rust reports the violation |

Cell counts are from that run and group by message; not every cell was checked for the
cause.

Not yet minimized: `no admitted initial state` (inconclusive, 1 cell, seed 250, a constrained
model).

## Evidence failure

Not a refusal: F0029 exits with an evidence failure (`InductionSafety` does not elaborate,
`apply splitOr` cannot unify with a bounded `+ 1` guard) on this program, which Rust finds
violated (`tier` reaches 2). Directed seed 37 generates it since range aliases joined the
generator, so `just pr` reports `gen.00037.m` as a `protocol` disagreement until the f0029
lane fixes the proof. It is deliberately not in `known.txt`.

```spock
struct S { tier: 0..=2 }
impl S {
    action init() -> S {
        S { tier: 0 }
    }
    action raise(self) -> S {
        require self.tier < 2;
        S { ..self, tier: self.tier + 1 }
    }
    fn tier_ok(self) -> Bool { self.tier < 2 }
    action next(self) -> S { self.raise() }
}
model m {
    init = S::init;
    next = S::next;
    invariants = [S::tier_ok];
    inductive = [S::tier_ok];
}
```

## Kept apart

Not translation refusals, so not on the list:

* **Unsupported induction.** `InductionSafety` and `InductionAdvance` inconclusive (10 cells,
  Int arithmetic and explicit strengthening) and `induction requires one closed factor in a
  product` (1 corpus cell).
* **Resource exhaustion.** `more than 1024 states` (the `fifo` three-message spec).
