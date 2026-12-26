# Experimental symbolic symmetry proofs

The state reader records `symmetry` among its omissions. That is appropriate
even after induction. For example, a transition that only marks the first
column of a grid satisfies the invariant that the number of marked cells is
bounded by the size of the grid. Swapping columns changes its successors.

[The orbit statement](../statement_v11/OrbitStatementV11.lean) joins a safety
proof, a graph symmetry proof and an upper bound on the number of concrete
states. Induction supplies no such bound. This experiment supplies a separate
theorem beside a proof of the same source. It leaves the old statement, scope,
limits and coverage unchanged. The new statements need Josh's approval before
any use for counting. The intended consumer is the certification driver after
a successful safety or refinement proof. See [F0030](../../../../../docs/F0030-proof-direction.md)
and [the symmetry task](https://github.com/vrai-lang/vrai/issues/664).

## What the kernel checks

* `Rename.read` uses the same source graph and model as `readC`. It requires
  one nonempty list of distinct atom types, reuses `symmetryOf` for each
  entry and preserves the list in source order, including its position.
  Each shape comes from the declared state type. Each constant must be
  invariant. The existing six-atom limit applies and the product may have
  at most 720 permutations. This reader excludes constraints and liveness.
* `Rename.Supplement` is **conditional**. Supply `SafeC` of this graph and
  model to `applySafe` to get the existing `Symmetric` law for every factor.
  `applyRefinement` retains the original `SafeR` judgment in `Combined`,
  including its route and scope. Neither theorem closes any other omission.
* `Rename.symmetric` starts from the actual initial states and proves by
  induction on reachability that the image of each state is reachable.
  It can then use safety at **both** endpoints of the renaming. A step fault,
  a gap or a failed invariant would invalidate that premise. The action law
  pairs successors in both directions, allowing duplicates and reordering.
  `product` composes these laws for any finite sequence of the permutations.
  Thus a change of keys in a table moves the associated values, even when
  another permutation changes those values.
* `RenameCheck` derives rules over arbitrary related environments. Plain
  arguments must be equal. For atoms, sets and tables, the relation also
  requires well-formed values, including strict table key order. Two
  successful quantifiers cannot give different answers, since one would
  have read every element and the other a decisive witness. Unsupported
  expressions have no rule. Only the derivation for the declared output
  shape can be used. A refusal by itself proves no violation.
* `RenameCollect` pairs each iteration of a comprehension in both directions.
  It forgets order only inside a set or map conversion. `RenameTable` uses
  successful map construction on both sides, so a key collision cannot
  silently drop a value. `RenameMatch` pairs the fields of an unguarded
  constructor pattern in binder order or skips the arm on both sides.
* `RenameGuard` applies that same test in every arm of an action match,
  including tuple bindings. If all tests miss, only a partial match
  (`require let`) can disable the action. A total match with no matching
  arm gives a gap. It also supports `choose` when the condition equates
  a local to a unary constructor of the witness, in either order. Both
  successful searches must recover the payload of that local. Merely
  finding a first match does not justify renaming a choice.

* `RenameSequence` checks sequence positions pointwise. `RenameRecursion`
  proves direct self-calls by induction on evaluator fuel. The body,
  argument shapes and result must agree, including in set iteration.
  Termination and successful evaluation still need the safety proof.
  For `enabled`, both evaluations must finish without a fault and have
  matching successor sets.
* `Rename.readFiltered` is a separate reader for state constraints only.
  It uses the same shape checks and keeps the original program, including
  the predicate functions from `readC`. Each predicate has to return the
  same Boolean on related inputs whenever both calls succeed.
  `Rename.FilteredSupplement` needs safety of this same constrained model.
  That premise gives successful tests at the start and on each raw edge
  from an admitted state. `FilterLaw` pairs those edges both ways, including
  rejected successors, and proves equality of the decision to continue.
  It does not assume safety beyond the boundary. Step constraints and
  liveness remain excluded.

These are statements about the unreduced v1.1 semantics. The result does
not attest to the Rust binary, the number of representatives, or absence of
additional errors from the stricter symmetric evaluator in
[RFD0007](../../../../../spock/docs/rfds/RFD0007-symmetry-and-views.md).
In particular that evaluator can inspect elements skipped by short-circuit
evaluation. Search, the source exporter and Spock supply no proof steps.
As with other v1.1 experiments the theorem starts at the exported graph.

## Checking whole quantifiers

A graph proof can coexist with a division by zero that the symmetric
evaluator finds. In `Visitors.spock`, the first pair has equal visitors,
so the ordinary evaluator finishes the nested quantifiers. The symmetric
evaluator must also check the unequal pair.

The stronger experimental `Rename.Eager.Checked` compares two versions of
the loaded program. The second collects the answers to each quantifier
before it uses them. `visited` proves that every body ran successfully in
a successful collection. The transformation descends into called actions,
functions, guards and enabled actions. It keeps the existing fuel. It
can refuse more sources than Spock because the lowered language no longer
distinguishes a range from an atom set. Reached choices and sums give a gap.
By default this starts after load-time evaluation. Add `--startup` to
either eager recipe to require agreement at startup too. `RenameEntry.lean`
replays the constant expressions in the loader's dependency order using
only previously replayed values. It checks every value, requires the
assumptions to hold, and compares the initializer's compacted list of
states to the original starts. An error or a gap fails the check. The
source graph, type checker and elaborator are the ones used by v1.1.

`Agreement` requires identical raw successor lists and diagnostics at every
reachable state. The proof transfers safety, reachability in both directions,
and all renaming laws. This covers the loaded state checks only. It says
nothing about additional refinement, step or fairness checks in Rust.

## A draft statement with symmetry

Add `--statement` to either eager recipe to require the startup check
and a single kernel theorem about the source. `Rename.Statement.Claim`
contains the original safe claim. On the induction route this is the
proposer's existing source, step or refinement theorem. On the finite
route it is the refinement statement, including every request, which
ones were selected and which are still pending. A separate proof covers
the complete symmetry list in the position omitted by that theorem.

The output lists the remaining omitted settings in order. For example,
fairness stays on the list even when there is no liveness property.
`remaining []` concerns the omissions of this experimental statement
only. It does not give the old orbit count, change a ledger verdict,
or cover evaluation order inside refinement maps and step predicates.

## Evaluating the selected requests

A refinement map can have a hidden quantifier error even when the model's
start and transition checks both pass. Each selected request uses a
separate program for the map, the initial states of its specification
and the steps of that specification. `RenameRequests.lean` applies the
same whole-domain transformation to all three. `Mapped` requires the
previous draft and the additional `Refined.Holds` proof for each selected
request. Other requests stay pending. No property of an unselected
request follows.

This stronger experimental check needs the finite closure. It covers
every raw start and edge, including steps that leave the image unchanged.
A failed check at an initial state rules out the stronger theorem. A
failure elsewhere on a proposed closure is a refusal, since the state
might be unreachable. The extra check concerns the verdict on each
request. It does not compare individual outputs of the two maps.

## Replaying the experiment

The opt-in recipes in this directory take absolute paths to a build directory,
a new output directory, Lean 4.37.0 and `surface_ast_dump`.

* `just symbolic` runs the source-only induction policy from `v11_sym/auto`,
  then applies the supplement to its proof and runs the symbolic audit.
  After the build directory pass the outputs of `v11_sym`'s `just build`
  and `v11_sym/auto`'s `just native`, then the new output directory, Lean,
  the exporter and one or more `PATH.spock::model` requests. The symmetry
  part checks the actual starts and all permutations of each type. It
  does not enumerate the reachable graph.
* `just experimental` takes one or more `PATH.spock::model` requests after
  those arguments. A positive result proves only the conditional supplement.
  Add `--join` to try finite safety and refinement with the existing state
  cap. Only a successful kernel proof and audit of both gives `joined`.
  The output directory keeps the graph, proposals, Lean sources and logs.
* `just controls` takes the path to Spock after the four arguments. It
  exercises two independent types, a dropped factor, changes to the starts,
  edges and predicate, and an ambiguous choice. It also asks the kernel
  to refute the changed transition law at a start. The controls alone
  compare with Spock. No model names or outside hints guide proof search.
* `just collection-controls` uses the same arguments as `just controls`.
  It checks a set filter, a table with renamed keys and values, and
  constructor matches. A sequence comprehension that would expose the
  iteration order must be refused.
* `just recursion-controls` takes the same arguments. It checks a
  recursive set of words, recursion over a sequence and an enabled
  action. Naming a letter in either recursion must change successors.
* `just guard-controls` takes those same arguments and tests a partial
  match, both orientations of the equality, an ambiguous choice and a
  guard that names an atom.
* `just pattern-controls` takes those same arguments and exercises
  tuple binding and a two-arm action match. A distinguished column in
  the second arm must change the transition graph.
* `just subset-controls` uses the same arguments and checks a subset
  guard on a set that can change order under renaming. Naming a slot on
  either side must fail, with a kernel counterexample for each mutation.
* `just filtered` has the same arguments as `just experimental`. Use
  `--join` to require a separate finite proof of constrained state safety
  for a joined result. It leaves other omissions and requests untouched.
* `just filter-controls` takes the same arguments as `just controls`.
  It compares a two-type grid under a state constraint with Spock, then
  singles out one cell in the second predicate. The kernel checks that
  the admission decision changes under a renaming.
* `just traces` takes the same four paths followed by Spock and one or more
  `PATH.spock::model` requests. The unfiltered proof requires an empty
  constraint list. A rejected constraint cannot take that path.
  Spock proposes the trace. The kernel checks it and every combination of the
  declared permutations, in source order. Each trace must start in the
  model, follow raw steps, pass every admission test and have the same
  failure after a clean prefix. `Rename.Eager.Replay` additionally checks
  the same paths with quantifiers that run to the end, including those in
  state constraints. It starts from the loaded initial states. It does
  not check the construction of those starts, other paths, or the Rust
  executable. A missing or unusable witness gives no safety result.
* `just trace-controls` takes the same arguments as `just controls`.
  It checks all images of a failure under two independent swaps, with
  and without a constraint. Reversing or truncating the trace must fail,
  as must excluding just one image with an asymmetric constraint.
  A second constraint hides division by zero behind a short circuit.
  The ordinary replay accepts those paths. The eager replay refuses them.
* `just eager` takes the same arguments as `just experimental` without
  `--join`. It tries the finite join and compares evaluation orders on
  the entire existing closure. Only `eager joined` certifies agreement.
* `just eager-symbolic` takes the same arguments as `just symbolic`.
  It proves agreement by definitional equality when the transformation
  leaves the loaded program unchanged. Any difference fails this proof.
* `just eager-controls` takes the same arguments as `just controls`. It
  compares the two quantifiers with Spock and proves both differences
  in the kernel. A nonzero divisor must pass.
* `just entry-controls` has the same arguments. It puts a failing
  quantifier in a binding, assumption and initializer in turn. The loaded
  programs alone pass all three. Spock and the additional startup check
  reject them. A forward dependency on a nonzero divisor passes.
* `just statement-controls` takes the same arguments. It checks a grid
  with an extra fairness setting against Spock. Lean proves that the
  setting cannot disappear, and neither a truncated nor a reversed
  symmetry list can be certified.
* Add `--requests` to `just eager` to include the draft statement and
  replay the selected requests under whole-domain evaluation.
  `just request-controls` takes the arguments of `just controls`. It
  tests an error in the map, specification initializer and specification
  transition independently, and checks a safe map with the same loop.
