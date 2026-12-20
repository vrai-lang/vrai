# SI-05 Stage 2, qualified selectors

[Accepted.observations](SpecializationGeneralCapacity.lean) compares any
two finite schedules drawn from a certified list of calls. They need only
share the target's qualified owner and resolved type arguments. Other
calls can be inserted, removed, permuted or repeated. The target may be
written differently and requested from a different unit.

[Selectors.independent](SpecializationGeneralAgreement.lean) gives the
same translated expression or exact error for every common translation
fuel. With a common value environment and enclosing model constructor,
[observeCode](SpecializationProfile.lean) therefore agrees on evaluation,
initial and next results (including faults and empty successor lists),
`verifyCN`, `refuteCB` and `SafeC`. This is a result for the production
passes in `Batch.check` and the selected method's `trBlockAt`. It does
not compare independently elaborated enclosing models.

## Supplying a new declaration

Provide a [catalog and a list of calls](SpecializationGeneralCatalog.lean).
[Fresh.accepted](SpecializationGeneralFresh.lean) uses the complete proof
`Infer.certify (by decide +kernel)`. No signature tables, typed trees,
checker runs or write traces are inputs. The example's two units both
declare `Relay` with `route` and `retain`, reusing names and spans. Seven
calls resolve to six specializations. The two example orders each need
12 method jobs and one empty poll.

The following boundaries apply to this source check.

* Each unit provides one generic struct with field `value : T` and an
  inherent impl. Methods have named parameters of type `T` or a fixed
  ground type and return `T`. The ground choices are Bool, Nat, Int and
  sequences or sets of Nat or Int. An optional second argument `U` can
  be a ground type or a literal integer range. It affects identity and
  allocation. Selector bodies and signatures use only `T` and fixed types.
* [Infer.accepts](SpecializationGeneralValidate.lean) checks qualified
  names, reserved names, arity, indices, method uniqueness and separation
  of emitted method keys across different resolved tuples. An exclusive
  endpoint and its predecessor must both fit signed 64-bit integers.
* [Infer.method](SpecializationGeneralAdmission.lean) checks local paths,
  Boolean literals, blocks with no statements and complete value
  conditionals. [Infer.derive](SpecializationGeneralDerive.lean) computes
  the join over the full flattened chain and checks the production depth
  costs, including the final arm. Reads must agree with the first source
  event at each relevant span, including local resolution and conversion.
  The source check is sufficient. Failure of this check alone says
  nothing about whether production would reject the input.
* `checkDepth` is 100000. Each flattened group needs room for all guards
  plus the ending expression. Search and site discovery are depth bounded
  separately. [Pending work](SpecializationGeneralDrain.lean) costs one
  poll per method of each distinct resolved tuple plus one final empty
  poll. Bodies in this grammar do not generate new requests.

[Infer.sound](SpecializationGeneralValidate.lean) gives the structural
theorem before the pending budget check. [Selectors.comparison](SpecializationGeneralAgreement.lean)
reports both required round counts on exhaustion, exactly when either
production run hits the loop limit. That case cannot count as disagreement.
`Infer.withinBudget` checks admission and capacity for the entire vocabulary.
`Accepted.room` proves this covers all its schedules, even with unbounded
repetition. A translator fuel error remains a result at the requested fuel.

## Shared bounds and their consumers

[Inputs.cached](SpecializationGeneralRaw.lean) proves that a resolved
cache hit can update only the ordinary expression log and ordinary span
types. The bound tables themselves are unchanged on that hit. Across
orders, the first writer at a key can differ. [Selectors.shared](SpecializationGeneralAgreement.lean)
preserves names and effective endpoint numbers, interpreting the stored
exclusive flag. [Regression.sharedKey](SpecializationGeneralBoundKeys.lean)
exercises both orders through `boundConstAt` in two units.

There is a separate issue with using an exclusive upper entry as a lower
bound. [Fresh.lowerComparison](SpecializationGeneralExamples.lean) evaluates
`tyDom` for `1..=3` after requesting both `0..2` and `1..=3`. With the
exclusive upper first, [boundConstAt](../../Surface/Surface/Check/Expr.lean)
stores literal 2 with its exclusive flag at key `1`. [tyDom](../../Pipeline/Pipeline/Surface/Tr/Expr.lean)
discards the lower flag and returns the set {2, 3}. Reversing the order
gives {1, 2, 3}. [tyOk](../../Pipeline/Pipeline/Surface/Tr/Model.lean)
also ignores this flag. The gate prints the comparison so a production
repair can change the result.

[Accepted.domain](SpecializationGeneralDomains.lean) proves the canonical
`tyDom` term for an ordinary context with empty function environment and
at least four units of fuel when `separate` holds. This additional source
check excludes exclusive upper keys that occur as lower keys. It allows
`0..2` and `0..=1` together. `Fresh.roles` verifies that adding the
collision fails this extra check while still passing selector admission.
The selector theorem does not require `separate`.

## Reproduction

From a clean checkout on the delivery host, run
`just --justfile formal/experimental/independence/SpecializationGeneral.just plan /private/tmp/si05-stage2-accept`.
Use a fresh absolute output path. Save stdout outside that directory and
run the emitted script separately under Bash. It includes the matrix,
three isolated controls, earlier audits and the [Stage 2 gate](SpecializationGeneralGate.lean).
The gate checks the axiom dependencies of the listed results and permits
only `propext`, `Classical.choice` and `Quot.sound`. The executable guards
and printed lower-bound comparison are separate observations.

The intended consumer is the experimental F0029 elaboration evidence
provider. Integrating it would require connecting driver requests to
the admitted catalog and using its checked methods in the enclosing
translation. This audit leaves the installed driver and the production
translator unchanged.
