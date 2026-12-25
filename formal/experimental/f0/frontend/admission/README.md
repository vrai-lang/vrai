# Safety admission, CP2

[Frontend.lean](Frontend.lean) defines the boundary for both upstream lanes.
Each supplies a `Frontend.Stage`, taking a decoded `Surface.Graph` and
selected model name and returning `Except String Surface.Graph`. Preserve the
selection name. Return an error on unsupported normalization. Preserve all
requests including restrictions, even when inherited. The upstream stages
own their semantic correspondence and source-position maps.

`Frontend.pipeline modules models g m` sequences module resolution, model
normalization, then `project`. First error wins. `pipeline_success` exhibits
both intermediate successes. This census runs only `project` on the original
exports. It assumes no future normalization lemmas.

## Meaning of a success

`SafetyProjection.graph` keeps the selected model's operational entries in
order. `metadata.checked` is the input to the existing loader, including
atoms, constants, init, next, assumptions, invariants and deadlock.
`metadata.excluded` contains the full excluded entries. Both lists preserve
canonical positions and expressions with spans. The loader sees compacted
positions, so use the metadata to map diagnostics back. Projection alone
does not establish a successful load or a proof.

* Validate unique settings, unique state owner, method resolution, receiver,
  argument and return signatures for supported references. Validate nonempty
  inductive lists and reject repeated references. These hints never become
  premises. An expectation must name a requested invariant, property or step
  property. It contributes no verdict.
* Keep temporal and step requests, fairness and symmetry in the exclusion
  record. Validate named methods, direct eventually predicates, named or
  listed fairness including single atom binders, and declared symmetry domains.
  These are structural checks. No temporal body, step assertion, fairness
  assumption or symmetry reduction is used in the safety proof.
* Refuse constraints, step constraints and terminal settings before projection.
  They can affect reachable behavior or deadlock interpretation. Unsupported
  metadata shapes and unknown entries also fail closed.

[Projection.lean](Projection.lean) proves the exact selection, validation,
entry partition and retention order. `ViewSafe g m` requires successful
projection **and** `SourceSem.Safe` on that projected graph. The unchanged
tuple engine proves safety over every start and all successors with generated
bounds, requested state predicates, faults and deadlocks. This covers every
finite reachable state and every position on any permitted infinite run,
including any subset selected by fairness. It gives no temporal or step
verdict and establishes no existence of fair runs.

[Compatibility.lean](Compatibility.lean) proves that selections accepted by
the old entry check have no exclusions and that a successful empty-exclusion
view has the original safety statement. For annotated inputs the frozen
loader may still reject the original graph. No equivalence to a richer
source semantics or certification eligibility is asserted.

[AdmissionControls.lean](AdmissionControls.lean) checks 19 refusals and two
positive graph equalities using kernel reduction. The [census](../census/README.md)
exercises the intended tuple proof consumer. No installed issuer is involved.
