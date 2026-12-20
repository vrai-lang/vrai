import SemOutcome

/-!
# Corruptions of a failure receipt that must all be refused (#581, #585)

Executable controls for a consumer of `SemOutcome`. Given the receipt built from an actual
capture (the classifier's binding, the reported physical and source failure, and the
captured rows mapped to source values), `mutants` derives corrupted receipts from it and
`refusals` lists every one that `Receipt.accepts` with `evidence` still accepts. An empty
list is the passing result.

The corruptions:

* rows: each row dropped, each row repeated, each adjacent pair swapped, every proper
  prefix (the empty trace included), the trace reversed;
* physical failure: every other failure kind and slot, with its source reading taken from
  the binding so that only the semantics can refuse it;
* source failure: every other invariant occurrence, the generated checks, and a claimed
  occurrence with a corrupted name or span;
* binding: a claimed occurrence renamed or its span shifted (with the claim renamed to
  match), the generated checks renamed or their spans shifted, an occurrence dropped or
  repeated, the requests or slots reordered, the generated slot offset shifted by one
  (with the claimed slot shifted to match), and the model, options, mode, assumptions or
  deadlock policy changed.

Mutants that would equal the receipt are left out, so a valid receipt has an empty
`refusals`.

A different valid trace to the same failure is not a corruption the receipt can detect:
`Receipt.accepts` checks that the rows replay, not that they are the rows the engine
returned. That binding is the capture's custody.

Imports no fixture or control module.
-/

namespace SourceSem.Outcome.Corrupt
open Surface

/-- A named corrupted receipt. -/
structure Mutant where
  what : String
  receipt : Scope.Receipt Val

def traceMutants (tr : List Val) : List (String × List Val) :=
  let n := tr.length
  let drops := (List.range n).map fun i => (s!"row {i} dropped", tr.eraseIdx i)
  let repeats := (List.range n).map fun i => (s!"row {i} repeated", tr.take (i + 1) ++ tr.drop i)
  let swaps := (List.range (n - 1)).map fun i =>
    (s!"rows {i} and {i + 1} swapped", tr.take i ++ ((tr.drop i).take 2).reverse ++ tr.drop (i + 2))
  let prefixes := (List.range n).map fun k => (s!"first {k} rows only", tr.take k)
  (drops ++ repeats ++ swaps ++ prefixes ++ [("reversed", tr.reverse)]).filter (·.2 != tr)

def physicalMutants (b : Scope.Binding) (f : Scope.Physical) : List Scope.Physical :=
  let slots := List.range (b.slots.length + 1)
  ([Scope.Physical.stepFault, .deadlock] ++ slots.map Scope.Physical.predicateFault ++
    slots.map Scope.Physical.predicateFalse).filter (· != f)

def renameOcc (o : Scope.OccId) : Scope.OccId := { o with key := o.key.map (· ++ "_") }

def shiftOcc (o : Scope.OccId) : Scope.OccId := { o with lo := o.lo + 1, hi := o.hi + 1 }

def rewhy (g : Scope.OccId → Scope.OccId) : Scope.SourceFailure → Scope.SourceFailure
  | .invariant o => .invariant (g o)
  | w => w

def shiftSlot (d : Int) : Scope.Physical → Scope.Physical
  | .predicateFault p => .predicateFault (p + d).toNat
  | .predicateFalse p => .predicateFalse (p + d).toNat
  | f => f

def mutants (r : Scope.Receipt Val) : List Mutant :=
  match r.claim with
  | .closure _ => []
  | .failure f why tr =>
    let b := r.binding
    let rows := (traceMutants tr).map fun (w, t) => ⟨w, ⟨b, .failure f why t⟩⟩
    let physical := (physicalMutants b f).map fun f' =>
      ⟨s!"failure {repr f'}", ⟨b, .failure f' ((b.reads f').getD why) tr⟩⟩
    let others := (b.invariants.map Scope.SourceFailure.invariant ++ [Scope.SourceFailure.generated]).filter (· != why)
    let claimed := match why with | .invariant _ => true | _ => false
    let source := others.map (fun w => (⟨s!"source {repr w}", ⟨b, .failure f w tr⟩⟩ : Mutant)) ++
      (if claimed then
        [⟨"claimed name corrupted", ⟨b, .failure f (rewhy renameOcc why) tr⟩⟩,
         ⟨"claimed span shifted", ⟨b, .failure f (rewhy shiftOcc why) tr⟩⟩]
      else [])
    let onClaim (g : Scope.OccId → Scope.OccId) : List Scope.OccId :=
      b.invariants.map fun o => if Scope.SourceFailure.invariant o == why then g o else o
    let slotsShifted : List Scope.Slot × Int :=
      match b.slots with
      | .generated :: rest => (rest, -1)
      | ss => (.generated :: ss, 1)
    let renamed : List Mutant := if claimed then
      [⟨"binding name corrupted",
         ⟨{ b with invariants := onClaim renameOcc }, .failure f (rewhy renameOcc why) tr⟩⟩,
       ⟨"binding span shifted",
         ⟨{ b with invariants := onClaim shiftOcc }, .failure f (rewhy shiftOcc why) tr⟩⟩]
      else []
    let checks : List Mutant := if b.generated.isEmpty then [] else
      [⟨"generated check renamed",
         ⟨{ b with generated := b.generated.map fun c => { c with name := c.name ++ "_" } },
           .failure f why tr⟩⟩,
       ⟨"generated check span shifted",
         ⟨{ b with generated := b.generated.map fun c => { c with lo := c.lo + 1, hi := c.hi + 1 } },
           .failure f why tr⟩⟩]
    let occurrences : List Mutant := if b.invariants.isEmpty then [] else
      [⟨"occurrence dropped", ⟨{ b with invariants := b.invariants.dropLast }, .failure f why tr⟩⟩,
       ⟨"occurrence repeated",
         ⟨{ b with invariants := b.invariants ++ b.invariants.take 1 }, .failure f why tr⟩⟩]
    let reordered : List Mutant :=
      (if b.invariants.reverse != b.invariants then
        [⟨"requests reordered", ⟨{ b with invariants := b.invariants.reverse }, .failure f why tr⟩⟩]
      else []) ++
      (if b.slots.reverse != b.slots then
        [⟨"slots reversed", ⟨{ b with slots := b.slots.reverse }, .failure f why tr⟩⟩]
      else [])
    let call : List Mutant :=
      [⟨"model changed", ⟨{ b with model := b.model ++ "_" }, .failure f why tr⟩⟩,
       ⟨"option added", ⟨{ b with options := b.options ++ [("model", b.model)] }, .failure f why tr⟩⟩,
       ⟨"options reversed", ⟨{ b with options := b.options.reverse }, .failure f why tr⟩⟩,
       ⟨"mode changed", ⟨{ b with mode := match b.mode with
          | .engineLinked => .proofOnly
          | .proofOnly => .engineLinked }, .failure f why tr⟩⟩,
       ⟨"assumption added", ⟨{ b with assumptions :=
          b.assumptions ++ [⟨.assumptions, 0, 0, ["_"], 0, 0⟩] }, .failure f why tr⟩⟩,
       ⟨"deadlock policy changed", ⟨{ b with deadlock := match b.deadlock with
          | .absent => .explicit 0 false 0 0
          | .explicit .. => .absent }, .failure f why tr⟩⟩]
    let binding : List Mutant := renamed ++ checks ++ occurrences ++ reordered ++
      [⟨"generated offset shifted",
         ⟨{ b with slots := slotsShifted.1 }, .failure (shiftSlot slotsShifted.2 f) why tr⟩⟩] ++
      call.filter (·.receipt.binding != b)
    rows ++ physical ++ source ++ binding

/-- `Receipt.accepts` with the classifier's admitted binding supplied, so that it is computed
once for all mutants. -/
def acceptsWith (admitted : Option Scope.Binding) (g : Graph) (m : String)
    (r : Scope.Receipt Val) : Bool :=
  decide (admitted = some r.binding) &&
  (match r.claim with
   | .closure _ => true
   | .failure f why _ => decide (r.binding.reads f = some why)) &&
  evidence g m r.binding r.claim

theorem accepts_with (lim : Scope.Limits) (g : Graph) (call : Scope.Invocation)
    (r : Scope.Receipt Val) :
    r.accepts lim g call (evidence g call.model r.binding) =
      acceptsWith (Scope.admitted lim g call) g call.model r := by
  unfold Scope.Receipt.accepts acceptsWith
  rcases r with ⟨b, c⟩
  cases c <;> congr

/-- The mutants still accepted. -/
def refusalsWith (admitted : Option Scope.Binding) (g : Graph) (m : String)
    (r : Scope.Receipt Val) : List String :=
  (mutants r).filterMap fun x => if acceptsWith admitted g m x.receipt then some x.what else none

def refusals (lim : Scope.Limits) (g : Graph) (call : Scope.Invocation) (r : Scope.Receipt Val) :
    List String :=
  refusalsWith (Scope.admitted lim g call) g call.model r

theorem refusals_with (lim : Scope.Limits) (g : Graph) (call : Scope.Invocation)
    (r : Scope.Receipt Val) :
    refusals lim g call r = refusalsWith (Scope.admitted lim g call) g call.model r := rfl

/-- Every mutant in the list is refused. -/
theorem refused_of_refusals {lim : Scope.Limits} {g : Graph} {call : Scope.Invocation}
    {r : Scope.Receipt Val} (h : refusals lim g call r = []) :
    ∀ x ∈ mutants r, x.receipt.accepts lim g call (evidence g call.model x.receipt.binding) = false := by
  intro x hx
  rw [accepts_with]
  unfold refusals refusalsWith at h
  have := List.filterMap_eq_nil_iff.mp h x hx
  simpa using this

end SourceSem.Outcome.Corrupt

#print axioms SourceSem.Outcome.Corrupt.accepts_with
#print axioms SourceSem.Outcome.Corrupt.refusals_with
#print axioms SourceSem.Outcome.Corrupt.refused_of_refusals
