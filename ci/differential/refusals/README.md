# In-scope F0029 refusals

Minimized programs inside the F0029 fragment (atoms, actor choices, generic helpers, checked
arithmetic, range types and aliases, maps and sets, initial choices, constraints) that the
installed driver refuses. They go to the f0029 lane. Every run includes them as `refusal.*`
cases and prints each one's current F0029 status under `REFUSAL`; a refusal that turns into a
certified result needs a review of its cells, not a change here.

Found in the run over the corpus and seeds 161:320 (driver pins `3c456940eadb7899`), then
minimized with `shrink.py` against the same F0029 status and message.

| File | F0029 answer | What triggers it |
| --- | --- | --- |
| `set-of-atoms-stutter.spock` | unsupported, `F0029.Machine.Stop.declarations` (18 cells in that run; not each checked for this cause) | a `Set` of atoms in the state with a `next` that stutters or builds the record inline; the same state with `next` calling an action is certified, and so is a set of a range type |
| `generic-bool-invariant.spock` | unsupported, `invariant N (Owner::chosen): open scalar` (7 cells) | an invariant returning `Choice::<Bool>::pick(..)`, a generic helper |
| `constraint-atom-start.spock` | unsupported, `expected a final nonempty list of resolved state constraints on an inline model` (8 cells) | final `constraints` on a model whose state holds an atom chosen per initial state |
| `excluded-successor.spock` | inconclusive, `constraint fault or failed invariant on excluded successor` (1 cell) | the only successor breaks the invariant and the constraint; Rust reports the violation |

Not yet minimized: `no admitted initial state` (inconclusive, 1 cell, seed 250, a constrained
model).

## Kept apart

Not translation refusals, so not on the list:

* **Outside the fragment.** `requested model frame, declarations or typing` (10 cells): the
  minimized case is a `Seq` field with an `inductive` entry, and sequences are not in the
  fragment.
* **Unsupported induction.** `InductionSafety` and `InductionAdvance` inconclusive (10 cells,
  Int arithmetic and explicit strengthening) and `induction requires one closed factor in a
  product` (1 corpus cell).
* **Resource exhaustion.** `more than 1024 states` (the `fifo` three-message spec).
