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

## CP3. Compile the call tail and retain its function

[PassCall](PassCall.lean) obtains caller type and hint alignment from
the recorded signature and related parameter values. The return column
determines the safe expression hint. `Prepared.invoke` consumes
`Leaf.call` at the original tail and relates the actual `evalBlock` to
the compiled body. It accepts every enclosing fuel at least twice the
measured expansion plus 12. A signature witness fixes a term even if
every run faults. Reader determinism identifies that term for arbitrary
related bindings, machine environments, depths and call tables.

[PassFinish](PassFinish.lean) shows that executing the same built prefix
always reaches the same layout. This recovers the required compilation
step for every cut of a constructed list. The leaf seen at the use and
the caller are both found after reorder with their own source items,
signatures, charges and code.

[PassChain](PassChain.lean) closes `Compile` for a nonempty chain
ending in the covered caller. Its inputs are bounded formation, ready
source load, selected frame input, `Setup`, a clean base with no
functions, the original free list ending in the caller, leaf coverage
of its prefix, a statement-free positional call tail and `Slice`
actuals. The proof derives the prefix, callee, lexical occurrence,
charge lookup, `Valid`, `Link` and typed binding. There is no premise
requiring successful actuals, a compiled body or a final lookup.

`Chain.execution` exports the source declaration and a single compiled
function for every related input. It retains the first-pass equation
and reorder against the same layout, plus the reduction of
`resolveInline` to its remaining work.

## CP4. Exported controls

[ChainGraphs](ChainGraphs.lean) reads only original syntax and static
inputs up to the production cut. [ChainExamples](ChainExamples.lean)
uses the same chain theorem on both exports. Independent frame
agreement and the original crossing pass in both placements.

| Impl placement | Declaration span | Use span | Old accepts |
|---|---|---|---|
| Before both helpers | [193,198) | [288,293) | false |
| After both helpers | [32,37) | [127,132) | true |

[ChainOutcomes](ChainOutcomes.lean) proves the smaller of the integer
argument and 2 for both selected functions. A third export adds two
leaves returning different parameters. Its caller passes a conditional
as an unused second argument. Reaching the overflowing subtraction gives
a source fault and machine error. Masking it returns 7. All three sites
are strictly below their body roots and absent from the root lists.

For the third export the expression reader fails at depth 4 and succeeds
at 5 and 6. At source block fuel 4 the reached branch gives a fuel gap.
At 5 and 6 it gives a construct gap labelled `set difference` during
subtraction. At 7 it faults and the other branch succeeds. Both kinds
of gaps are outside `Related`. These observations describe this input
only. The theorem uses the sufficient enclosing bound.

[ChainRefusals](ChainRefusals.lean) checks the header first. A forward
reference, self-cycle and mutual cycle fail charging and scheduled
lexical resolution. Duplicate helper names and duplicate formals can
be charged and fail lexical resolution. [ChainCross](ChainCross.lean)
rejects substituting the caller charge or compiled entry for its leaf.
With identical charges and matching machine parameter and result types,
replacing only the source or compiled body still contradicts `Listed`.
The negative control observes the production pass separately to check
that the two functions actually project different parameters.

## Reproduction and measured costs

Use the [justfile](justfile) with a fresh external output directory,
the frozen experimental installation and its merged library. Run
`graphs`, `chain-inputs`, `base`, `ordered`, `sites`, `chain`,
`controls` and `freeze` in that order. Supply absolute paths for the
lane guard, compiler, library and output. Use the Block 1 `inventory`,
`scope` and `replay` recipes with retained captures in a separate
output directory for the replay regression.

The author run invoked the equivalent guarded compiler commands directly,
single-threaded with warnings as errors and a 16 GiB limit. Both exported
placements reproduced byte for byte. Measurements sum the final successful
process times, including startup, over the 60 modules built on the merged
library. The total was 62.81 seconds with a 750 MiB largest process.
Module groups below are rounded independently.

| Category | New Lean lines | Build cost |
|---|---:|---|
| Generic expressions | 0 | 8.53 s for the 12 reused Typed and Flat proof modules |
| Generic helpers | 1,303 | 5.19 s for 12 new modules, including 1.05 s for the three call and finish modules |
| Tests and audits | 673 | 31.18 s for 10 new modules |
| Installation | 0 | No installation work or installed timing |

The reused modules, including the expression proofs above, account for
26.45 seconds. The 22 new modules account for 36.36 seconds. The separate
15-module replay regression took 11.80 seconds with a 1,450 MiB largest
process. These measurements do not set installed budgets.

[PassAudit](PassAudit.lean), [PassSiteAudit](PassSiteAudit.lean),
[PassChainAudit](PassChainAudit.lean) and [ChainAudit](ChainAudit.lean)
walk 45 Block 4 roots. No forbidden constants or imports appeared.
Axiom lists are subsets of propext, Classical.choice and Quot.sound.
The chain theorem reached 9,439 constants and 1,001 modules. Eleven
application walks require both the generic pass and call proof and
exclude the standalone root lemma, full-plan reader and legacy sample
modules. The three result walks also require `Chain.execution`.

## Remaining boundary

- Generic expressions still need fields, checked addition, equality,
  inequality and Boolean operations outside the current slice.
- Generic helpers still need nested actuals, multiple lets and calls
  inside larger expressions. An actual in `early(later(x))` or
  `f(f(x))` must keep the caller's entire prefix while descending
  through syntax. Entering a callee body can decrease the prefix while
  retaining full source lookup. This is a design for a future induction.
  No general recursion theorem follows from this block.
- Method reading, action compilation, ordered candidates, guards,
  simultaneous writes, readiness and whole-program semantics remain
  outside the result. So do ordinary-checker completeness and installed
  admission. The current `Named.check` still uses the order-sensitive
  guard. Both original crossings must survive any later integration.
- The OPS-96 freeze matched. The four same-row checks and separate #608
  guard are unchanged. No installation, policy, trust or receipt change
  is included. Independent review and further authorization are separate.
