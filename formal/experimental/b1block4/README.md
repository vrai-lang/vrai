# F0029 ordered scalar helpers

Block 4 of #602 starts at c18880d8b. This experimental work supplies
premises for the certified search driver's eventual scalar reader. It
does not install a new reader or change the [source contract](../b1block2/CONTRACT.md).

## CP1. Follow original declarations through the first pass

[PassFrame](PassFrame.lean) and [PassSource](PassSource.lean) recover
one entry per original free function from `Formed`. The entry retains
the full syntax, including declaration and parameter spans, its lexical
environment, uses and measured body. The lexical and cost projections
both put the newest entry first. The original list keeps file order.
Given a ready independent load, the frame contains exactly this list
and no constructors. Scheduling moves only the lexical traversal of
the free functions ahead of methods.

[PassPrefix](PassPrefix.lean) records each successful producer step
against the layout containing exactly the preceding compiled functions.
`Compile` is the explicit induction step. For each reachable prefix,
the next recorded body must resolve to a function with its own key.
`walk` proves the pass appends these entries in order with no retries.
Key uniqueness then gives the original declaration's lookup against
its own prior layout and preserves the whole list through reorder.

[PassProduction](PassProduction.lean) checks the loop against
`Machine.resolveInline` by definitional equality, including retry
handling. `production` assumes the record and impl checks, environment,
state packing, bounds generation, an initially empty function table
without tags, constants or range aliases, and the per-body step.
Its conclusion reduces the producer to the remaining method and
action work. Success of that continuation remains open.
[PassLookup](PassLookup.lean) relates source lookup, lexical signature,
body charge and the reordered production entry.

## CP2. Prepare a real call below its body root

[PassLeaf](PassLeaf.lean) discharges the induction step for a prefix
of covered leaves. It constructs signature witnesses independently of
runtime actuals. [PassSite](PassSite.lean) inverts both frozen readings
of a positional tail call and derives the callee, use and target spans,
argument sorts, individual charges, `Leaf.Inputs` and the exact body
charge. [PassBudget](PassBudget.lean) derives `Leaf.Valid` and
`Leaf.Link` for the scoped caller and every symbolic environment.
The link uses the actual prefix lookup and original loaded frame.

[PassTail](PassTail.lean) packages this as `atTail`. Its inputs are
bounded formation, a ready independent load, a clean initial layout
with no functions, an original syntax cut, covered earlier leaves, a
statement-free call tail and `Slice` actuals. It derives the prefix
pass, the charge table, the link and the use's position in the complete
scheduled reading. The more general `prepare` accepts an already built
prefix and needs coverage only for the selected earlier helper.

The declaration reader gets its bound from the callee body root. The
use gets its bound from the enclosing body. Its height, expanded cost
and node count all decrease strictly. The expression reader starts at
256. Source evaluation spends one of 512 ticks entering the block and
one at the call. The argument and invoked body bounds therefore fit
510 ticks. The descent also holds for any enclosing fuel satisfying
the measured inequality.

[PassGraph](PassGraph.lean) projects the actual file, declaration,
designator and arguments from the exported impl-first graph. The
declaration token spans bytes [193,198) and the use spans [288,293).
The source charges are as follows.

| Syntax | Height | Action | Expanded | Nodes |
|---|---:|---:|---:|---:|
| Earlier lower body | 4 | 0 | 4 | 9 |
| Later cap body | 3 | 0 | 6 | 14 |
| Tail lower(x, 2) | 2 | 0 | 5 | 13 |

The exact inferred use size is absent from all five helper and method
roots. The original graph totals 55 nodes and 32 evaluation units.
The independent frame agreement and crossing pass. The unscheduled
`accepts` guard in `Named.check` still rejects this file.

## Reproduction and boundary

Use the [justfile](justfile) with a fresh external output directory,
the frozen experimental installation and its merged library. Run
`graphs`, `base`, `ordered`, `sites` and `freeze` in that order.
Supply absolute paths for the lane guard, compiler, library and output.
For the separate regression use the Block 1 `inventory`, `scope` and
`replay` recipes with retained captures in a separate output directory.

The author run used the equivalent single-threaded guarded probes
directly with warnings as errors and a 16 GiB limit. The regenerated
impl-first export matched the retained graph byte for byte. The 50
modules took 34.82 summed process seconds including startup, with peak
process memory of 663 MiB. The two new groups accounted for 4.50 and
4.72 seconds. These are proof build costs only.

[PassAudit](PassAudit.lean) and [PassSiteAudit](PassSiteAudit.lean)
walk 22 roots with zero forbidden constants or imports. Axiom lists
contain only propext, Classical.choice and Quot.sound. The impl-first
walk covers 9,039 constants and 1,381 modules. It requires the generic
prefix, lookup and descent proofs, excludes the standalone root lemma
and full-plan reader, and rejects sample-module dependencies.

The 15-module regression preserved the four same-row checks and
the separate #608 continuation guard. The OPS-96 freeze matched.
No installation, trust, replay or admission changes are included.

The remaining call step needs typed caller alignment and a safe
expected shape to consume `Leaf.call`, then a proof for the later
body's compilation. There is no result here for the whole chain,
general nested expressions, a method pass or an issued receipt.
