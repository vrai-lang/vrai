import V11StepFast
import V11RefineQuote

/-!
# Refinement maps beside the closures of this lane

A closure proves that no state and no step fails (`V11StepFast`). Here the same table also proves that every
selected request holds. `V11RefineCert` has the check of one state (`goodR`) and what it means. This file
joins that check to the closures by slot and by search tree, divides it into the slices of the first, and
reads the certificate of a request that fails.
-/

namespace F0.V11

/-! ## Safe states, safe steps and every request from one table -/

theorem Fast.safeR {g m route scope c all ns} (bound : BoundR g m route scope c)
    (free : c.steps.context.constraints = [])
    (starts : Fast.hits all c.steps.context.base.starts ns = true)
    (body : Fast.Covered c.steps.context.base all all) (steps : Held c.steps all)
    (first : opensAll c = true) (refines : Refines c all all) : SafeR g m route scope :=
  V11.safeR bound (Fast.safeS (boundS_of_boundR bound) free starts body steps) (Fast.inside starts body) first refines

theorem FastC.safeR {g m route scope c all ns} (bound : BoundR g m route scope c)
    (starts : FastC.starts c.steps.context all ns = true) (body : FastC.Covered c.steps.context all all)
    (steps : Held c.steps all) (first : opensAll c = true) (refines : Refines c all all) :
    SafeR g m route scope :=
  V11.safeR bound (FastC.safeS (boundS_of_boundR bound) starts body steps) (FastC.inside starts body) first refines

theorem Tree.safeR {g m route scope c} {all : Tree} (bound : BoundR g m route scope c)
    (free : c.steps.context.constraints = []) (starts : c.steps.context.base.starts.all all.has = true)
    (body : Clean c.steps.context.base all all) (steps : Held c.steps all) (first : opensAll c = true)
    (refines : Refines c all all) : SafeR g m route scope :=
  V11.safeR bound (Tree.safeS (boundS_of_boundR bound) free starts body steps) (V11.inside starts body) first refines

theorem Tree.safeRC {g m route scope c} {all : Tree} (bound : BoundR g m route scope c)
    (starts : startsC c.steps.context all = true) (body : CleanC c.steps.context all all)
    (steps : Held c.steps all) (first : opensAll c = true) (refines : Refines c all all) :
    SafeR g m route scope :=
  V11.safeR bound (Tree.safeSC (boundS_of_boundR bound) starts body steps) (insideC starts body) first refines

/-! ## Slices -/

open Lean Elab Command in
/-- `mapslice "01"` proves `m_01`: every request of `mapped` holds at the states of `t_01` and on the raw
steps out of them, also the steps to states that the constraints exclude. The whole table `t_` only saves
a second look at a target that is in it. -/
elab "mapslice " path:str : command => do
  let context := mkConst `mapped
  let all := mkConst (Fast.piece "t" "")
  Fast.everySlice "m" "n" path.getString (mkApp3 (mkConst ``Refines) context all) (mkApp2 (mkConst ``goodR) context all)
    fun parts => mkAppN (mkConst ``Refines.node) (#[context, all] ++ parts)

/-! ## A certificate of a request that fails -/

open Lean Elab Term

/-- A trace, last state first, that ends where a request fails. The two other certificates have no place
for this failure, so it has a file of its own. -/
structure RefineCertificate where
  model : String
  failure : RefineFailure
  states : List V

def refineFailureJson : RefineFailure → Json
  | .start k => .arr #["start", .num k.position, .num k.index]
  | .step k => .arr #["step", .num k.position, .num k.index]

def refineFailureOf : Json → Except String RefineFailure
  | .arr #[.str "start", .num ⟨.ofNat i, 0⟩, .num ⟨.ofNat k, 0⟩] => .ok (.start ⟨i, k⟩)
  | .arr #[.str "step", .num ⟨.ofNat i, 0⟩, .num ⟨.ofNat k, 0⟩] => .ok (.step ⟨i, k⟩)
  | _ => .error "refinement failure"

def RefineCertificate.toJson (c : RefineCertificate) : Json := .mkObj [
  ("policy", policy), ("model", c.model), ("refinement", refineFailureJson c.failure),
  ("states", .arr (c.states.map V.toJson).toArray)]

def RefineCertificate.ofJson (j : Json) : Except String RefineCertificate := do
  let p ← j.getObjValAs? String "policy"
  unless p == policy do throw s!"certificate policy {p}, expected {policy}"
  let .arr vs ← j.getObjVal? "states" | throw "states"
  pure ⟨← j.getObjValAs? String "model", ← refineFailureOf (← j.getObjVal? "refinement"), ← vs.toList.mapM V.ofJson⟩

def refineCertificate (path : String) : IO RefineCertificate := do
  match Json.parse (← IO.FS.readFile path) >>= RefineCertificate.ofJson with
  | .ok c => pure c
  | .error e => throw (.userError s!"{path}: {e}")

elab "mapTrace% " path:str : term => do return toExpr (← refineCertificate path.getString).states
elab "mapFailure% " path:str : term => do return toExpr (← refineCertificate path.getString).failure

end F0.V11
