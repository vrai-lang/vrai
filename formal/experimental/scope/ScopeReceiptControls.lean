import ScopeControls
import ScopeReceipt

/-!
# Source binding controls (#581)

Each control presents a receipt binding to the verifier's own graph and invocation. The
fixture has two models, three invariants of which two are the same request
`State::bounded`, two generated bounds sharing slot 0, and repeated assumptions. A
binding is accepted only when it is the one the classifier admitted, and a failure only
when its physical slot reads as the claimed source occurrence.
-/

namespace Scope.ReceiptControls
open Surface Scope Scope.Controls Scope.Fixtures

def g : Option Graph := graph joint

def bindingOf (m : String) (opts : List (String × String) := []) : Option Binding :=
  g.bind fun g => admitted lim g (call m opts)

def bound (m : String) (b : Option Binding) (opts : List (String × String) := []) : Bool :=
  match g, b with
  | some g, some b => decide (Bound lim g (call m opts) b)
  | _, _ => false

def accepts (m : String) (b : Option Binding) (f : Physical) (why : SourceFailure) : Bool :=
  match g, b with
  | some g, some b =>
    Receipt.accepts (σ := Unit) lim g (call m) (fun _ => true) ⟨b, .failure f why []⟩
  | _, _ => false

def occ (b : Option Binding) (i : Nat) : Option OccId := b.bind (·.invariants[i]?)

def joint₀ := bindingOf "joint"

-- The admitted binding: three invariant occurrences, the duplicate kept, and slot 0 for
-- the two generated checks.
#guard bound "joint" joint₀
#guard joint₀.map (·.invariants.map (·.key)) =
  some [["State", "bounded"], ["State", "counted"], ["State", "bounded"]]
#guard joint₀.map (·.assumptions.length) = some 2
#guard joint₀.map (·.generated.length) = some 2
#guard joint₀.map (·.slots) = some [.generated, .request 0, .request 1, .request 2]
#guard joint₀.map (·.deadlock) = some .absent

-- Substituted model: the other model's binding, as is or renamed, does not bind.
#guard (bindingOf "faulty").isSome
#guard !bound "joint" (bindingOf "faulty")
#guard !bound "joint" ((bindingOf "faulty").map fun b => { b with model := "joint" })
#guard !bound "faulty" joint₀

-- Reordered requests with duplicates. Exchanging the two `State::bounded` occurrences
-- keeps the written keys in order, and still does not bind.
def swapped : Option Binding := joint₀.bind fun b => match b.invariants with
  | [x, y, z] => some { b with invariants := [z, y, x] }
  | _ => none
#guard swapped.map (·.invariants.map (·.key)) = joint₀.map (·.invariants.map (·.key))
#guard swapped != joint₀ && !bound "joint" swapped
#guard !bound "joint" (joint₀.map fun b => { b with invariants := b.invariants.take 2 })
#guard !bound "joint" (joint₀.map fun b => { b with assumptions := b.assumptions.reverse })

-- Settings are bound exactly: an added setting or a dropped generated check does not bind.
#guard !bound "joint" joint₀ [("no-cache", "")]
#guard bound "joint" (bindingOf "joint" [("no-cache", "")]) [("no-cache", "")]
#guard !bound "joint" (joint₀.map fun b => { b with generated := b.generated.drop 1 })
#guard !bound "joint" (joint₀.map fun b => { b with deadlock := .explicit 6 false 0 0 })

-- Slots. Physical slot 0 is the generated checks; slot 1 the first `State::bounded`.
#guard (occ joint₀ 0).isSome && (occ joint₀ 2).isSome
#guard accepts "joint" joint₀ (.predicateFalse 0) .generated
#guard match occ joint₀ 0 with
  | some o => accepts "joint" joint₀ (.predicateFalse 1) (.invariant o)
  | none => false
-- Wrong slot: the same request at another index, the neighbouring slot, or slot 0.
#guard match occ joint₀ 2 with
  | some o => !accepts "joint" joint₀ (.predicateFalse 1) (.invariant o)
  | none => false
#guard match occ joint₀ 0 with
  | some o => !accepts "joint" joint₀ (.predicateFalse 3) (.invariant o) &&
      !accepts "joint" joint₀ (.predicateFalse 0) (.invariant o)
  | none => false
#guard !accepts "joint" joint₀ (.predicateFalse 4) .generated
-- A fault is never read as a false invariant, and the absent policy enables deadlock.
#guard match occ joint₀ 0 with
  | some o => !accepts "joint" joint₀ (.predicateFault 1) (.invariant o) &&
      accepts "joint" joint₀ (.predicateFault 1) (.fault (some (.request 0)))
  | none => false
#guard accepts "joint" joint₀ .deadlock .deadlock && accepts "joint" joint₀ .stepFault (.fault none)

end Scope.ReceiptControls
