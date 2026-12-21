# F0029 experimental scalar admission and lookup

This is the Block 2 checkpoint 2 review boundary for #602, based on
dcd633cc0. The intended consumer is the experimental certified search
driver. This directory adds no installed route. [The source contract](CONTRACT.md)
was frozen at b45c76829 before the lookup proofs. The CP2 review
correction below tightens the shared header. The freeze recipe pins
that one change to [B1Inventory](../b1block1/B1Inventory.lean) and
retains the original B0 checks.

## Results and premises

* [ScalarSchedule](ScalarSchedule.lean) proves that free declarations
  keep their original relative order. Moving an implementation past
  any adjacent list of helpers leaves the scheduled lexical pass equal.
  The complete free list goes first, as in ModelBlocks.resolveInline.
  This cut restricts calls between free declarations to earlier
  definitions, even where the producer can resolve a forward edge.
  The original graph and header still determine all request sites.
  The crossing theorem requires independent semantic agreement.
* [ScalarGlobals](ScalarGlobals.lean) inverts the existing resolveAll
  loop for a formed input. It recovers distinct free names and a
  successful helper check for every free declaration. Formed.lookup
  requires a frame with the source free list, a member of that list,
  related **already evaluated** arguments and a visible formal.
  It proves actual source function lookup, parameter binding without a
  receiver and the same visible value for every caller environment.
  [ScalarHelpers](ScalarHelpers.lean) extracts uniqueness of formals
  and resolution of the body in the parameter-only scope.
* [ScalarFormals](ScalarFormals.lean) relates ordered scalar arguments
  and the two binding orders. [ScalarLookup](ScalarLookup.lean) proves
  preservation under extension including same-sort shadowing. Staging
  any number of hidden actuals preserves caller lookup. Its freshness
  argument uses the grammar of identifiers. [ScalarPaths](ScalarPaths.lean)
  connects visible paths to the actual production reader and both
  evaluators under alignment, positive read fuel and a non-Nat hint.
* [ScalarPolicy](ScalarPolicy.lean) proves that any written
  `deadlock = false` site forces the B1 reader and classifier to
  return none before resource filtering. B0 requires that site in
  all six declaration orders. Every eligible installed B0 input still
  selects the B0 source provider. The two profiles are disjoint.
* [ScalarCommon](ScalarCommon.lean) proves expression agreement for
  literals, fields and Boolean negation with matching receiver layout
  and sufficient depth. It derives the common syntax from B0 Reads
  and a successful scalar measurement. Conjunction stays outside.
  [ScalarStep](ScalarStep.lean) proves simultaneous update agreement
  with SourceSem.step for every state, given a complete B0 Boolean
  assignment, the same action and record in the frame, distinct
  fields, a scalar scan of that return and RHS depth at most 509.
  The output is exactly one candidate and no fault. The 509 comes
  from the interpreter after the action block and record, not a new
  language limit. [ScalarRecord](ScalarRecord.lean) handles arbitrary
  write order. flags_exact identifies the representation with the
  declaration-ordered vector. Neither proof assumes both profiles
  accept a single program.

## Verification

Use this directory's justfile with absolute paths. In a new private
output directory run freeze with the OPS-96 root, then graphs and
schedule-inputs with its install. Run base, admit-source and agreement
with lane_lean.py, stock Lean 4.37.0, the merged cd26ecc94 library and
the same output directory. Finish with freeze again. The probe uses
one thread, a 16 GiB memory limit and warnings as errors.

[ScalarControls](ScalarControls.lean) uses 38 parser exports and three
graph mutations. [ScalarCases](ScalarCases.lean) uses 15 more parser
exports. Kernel checks include the old placement failure, exact helper
targets and original frame functions at all three placements, forward,
recursive and cyclic calls, caller and receiver capture, duplicate
formals and both policy selections. A paired two-field example changes
only the written policy. All four states compare the actual B0 advance
and observations to the enabled source frame, including reversed
constructor order. This comparison covers only expressions and
transitions. Separate executable checks run the ordinary checker,
production and independent crossing for the three placements, all four
enabled policy cases and unchanged Die Hard.

At offsets zero and one, omission and explicit true both pass B1 with
the same requests and slots. Only the latter carries the written entry
and Boolean span. Swapping those two identities in either direction,
changing the entry index or shifting the span preserves effective
agreement and fails both the independent frame match and the source
crossing. The offset-one pair
has two bounds sharing generated slot zero. The disabled variants
exercise B1 refusal both inside and outside B0 eligibility.

### Header regression

At 0387b0bc1 the exported bare model with record name `Self` passed
scope and failed production. The narrower v1 predicate already refused
it. Moving `invariants` before `init` passed both readers with request
entry 0 while the production frame parser refused the model. Three
kernel assertions in [ScalarHeaders](ScalarHeaders.lean) failed on
that baseline. Both readers now check the shared header before lookup.

The agreement recipe checks 38 additional parser exports against both
readers, Frame.selectInput and Machine.produce. The frame parser accepts
all eight reserved names, then production refuses them. Of the six
three-setting and 24 four-setting permutations, only the two prescribed
orders pass. Both keep the request at zero-based entry 2.

[ScalarAudit](ScalarAudit.lean) walks both dependency closures for 12
theorem roots and prints axioms. A first attempt using B0SemWrites
brought in 22 recording modules via B0Inspect and B0Core. The final
proof uses clean B0Actions and SemOutcome with no change to the gate.
The audit checks the existing translator and verifier exclusions. It
does not replace independent review or the separate copy audit.

## Reassessment

Strict actual evaluation, call fuel and fault propagation remain open.
The next probes include a flat pure conditional with no expected type,
comparing a formal and a let-local in ModelResolve.visit. The CP4
estimate should report observed proof costs separately from hardware
and installation work.

The existing Block 1 named check calls the original order-sensitive
scope pass. Future integration must consume the scheduled reading and
retain the independent frame crossing, all four checks on the same
rows and the outer #608 test. No B0 selection, replay, installation or
trust change is part of this checkpoint. The two width probes 256 and
257 both pass. No installed envelope is inferred.
