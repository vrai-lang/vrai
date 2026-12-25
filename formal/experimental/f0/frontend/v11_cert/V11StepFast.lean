import V11Slice
import V11Span
import V11StepQuote

/-!
# Step properties beside the closures and traces of this lane

A closure proves that no state fails. Here the same table also proves that no step fails. `V11StepCert`
has the check of one state (`heldAt`) and what it means. This file shows that a table checked by slot
covers every state within the constraints, divides the second check into the slices of the first, and
reads the certificate of a failing step.

A model that sets `step_properties` ends in `SafeS` or `ViolationS`, never in less without saying so:
`StepStatementV11.Claim` names the properties, and the older claim lists them as omitted.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)

/-! ## A checked table covers every state within the constraints -/

theorem Fast.inside {c : Context} {all ns} (starts : Fast.hits all c.base.starts ns = true)
    (body : Fast.Covered c.base all all) : ∀ v, c.Within v → all.Mem v := by
  intro v h
  induction h with
  | start h _ => exact Fast.mem_hits starts _ h
  | step _ e _ ih =>
    obtain ⟨ws, l, k⟩ := body _ ih
    simp only [Program.edges, l, mem_dedup] at e
    exact k _ e

theorem FastC.inside {c : Context} {all ns} (first : FastC.starts c all ns = true)
    (body : FastC.Covered c all all) : ∀ v, c.Within v → all.Mem v := by
  simp only [FastC.starts, Bool.and_eq_true] at first
  have only : ∀ {from_ w}, FastC.Lands c all from_ w → c.lets from_ w = .ok true → all.Mem w := by
    intro from_ w h ok
    rcases h with h | h
    · exact h.1
    · rw [h.1] at ok; cases ok
  intro v h
  induction h with
  | start h ok => exact only (FastC.lands_all first.2.2 _ h) ok
  | step _ e ok ih =>
    obtain ⟨_, ws, l, k⟩ := body _ ih
    simp only [Program.edges, l, mem_dedup] at e
    exact only (k _ e) ok

/-! ## Safe states and safe steps from one table -/

/-- Without constraints the program alone is what `read` gives. -/
theorem bound_of_boundS {g m scope s} (bound : BoundS g m scope s) (free : s.context.constraints = []) :
    Bound g m scope s.context.base := by
  obtain ⟨⟨p, ks⟩, q, l, ps⟩ := s
  cases free
  exact ⟨read_plain.mp (readS_context bound.1), bound.2⟩

theorem Fast.safeS {g m scope s all ns} (bound : BoundS g m scope s) (free : s.context.constraints = [])
    (starts : Fast.hits all s.context.base.starts ns = true) (body : Fast.Covered s.context.base all all)
    (steps : Held s all) : SafeS g m scope :=
  V11.safeS bound (safeC_of_safe (Fast.safe (bound_of_boundS bound free) starts body))
    (Fast.inside starts body) steps

theorem FastC.safeS {g m scope s all ns} (bound : BoundS g m scope s)
    (first : FastC.starts s.context all ns = true) (body : FastC.Covered s.context all all)
    (steps : Held s all) : SafeS g m scope :=
  V11.safeS bound (FastC.safe (boundC_of_boundS bound) first body) (FastC.inside first body) steps

/-- The same from a search tree in one piece or in subtrees, as `V11Replay` checks it. -/
theorem Tree.safeS {g m scope s} {all : Tree} (bound : BoundS g m scope s)
    (free : s.context.constraints = []) (starts : s.context.base.starts.all all.has = true)
    (body : Clean s.context.base all all) (steps : Held s all) : SafeS g m scope :=
  V11.safeS bound (safeC_of_safe (safe (bound_of_boundS bound free) starts body)) (V11.inside starts body) steps

theorem Tree.safeSC {g m scope s} {all : Tree} (bound : BoundS g m scope s)
    (first : startsC s.context all = true) (body : CleanC s.context all all) (steps : Held s all) :
    SafeS g m scope :=
  V11.safeS bound (safeC (boundC_of_boundS bound) first body) (insideC first body) steps

/-! ## Slices -/

namespace Fast
open Lean Elab Command

/-- A second check on the slices that `table` has named: `good` holds for every state of one. `h_` proves
that of a slice, in the form `type`, and `r_` that of the state between two. Only `node` joins them, so
none can be left out. -/
def everySlice (h r path : String) (type : Expr → Expr) (good : Expr) (node : Array Expr → Expr) :
    CommandElabM Unit := do
  let truth (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``true)
  let add (kind at_ : String) (type value : Expr) : CommandElabM Unit :=
    liftCoreM <| addDecl <| .thmDecl { name := piece kind at_, levelParams := [], type, value }
  -- `Eq.refl` for a check. Whether it holds is left to the kernel.
  let prove (kind at_ : String) (type check : Expr) : CommandElabM Unit :=
    add kind at_ type <| mkApp2 (mkConst ``id [0]) (truth check)
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
  let root (at_ : String) : CommandElabM Unit := do
    let check := mkApp good (mkConst (piece "v" at_))
    prove r at_ (truth check) check
  let rec go (at_ : String) (depth : Nat) : CommandElabM Unit := do
    let t := mkConst (piece "t" at_)
    match depth, (← getEnv).contains (piece "v" at_) with
    | depth + 1, true =>
      go (at_ ++ "0") depth
      root at_
      go (at_ ++ "1") depth
      add h at_ (type t) <| node #[mkConst (piece "t" (at_ ++ "0")), mkConst (piece "v" at_),
        mkConst (piece "t" (at_ ++ "1")), mkConst (piece h (at_ ++ "0")), mkConst (piece r at_),
        mkConst (piece h (at_ ++ "1"))]
    | 0, true => throwError "a table deeper than 64"
    | _, false => prove h at_ (type t) (mkApp2 (mkConst ``Tree.every) good t)
  go path 64
  if let some mid := separator path then root mid

/-- `heldslice "01"` proves `h_01`: every step from the states of `t_01` satisfies the properties of
`stepped`. It also proves `r_` for the state that separates this slice from the next. -/
elab "heldslice " path:str : command => do
  let context := mkConst `stepped
  everySlice "h" "r" path.getString (mkApp2 (mkConst ``Held) context) (mkApp (mkConst ``StepContext.heldAt) context)
    fun parts => mkAppN (mkConst ``Held.node) (#[context] ++ parts)

end Fast

/-! ## A certificate of a failing step -/

open Lean Elab Term

/-- A trace, last state first, whose last step fails. `Certificate` has no place for this failure, and
`null` there means a closure. So this one has a file of its own. -/
structure StepCertificate where
  model : String
  failure : StepFailure
  states : List V

def stepFailureJson : StepFailure → Json
  | .stepPropertyFalse i => .arr #["false", .num i]
  | .stepPropertyFault i => .arr #["fault", .num i]

def stepFailureOf : Json → Except String StepFailure
  | .arr #[.str "false", .num ⟨i, 0⟩] => .ok (.stepPropertyFalse i.toNat)
  | .arr #[.str "fault", .num ⟨i, 0⟩] => .ok (.stepPropertyFault i.toNat)
  | _ => .error "step failure"

def StepCertificate.toJson (c : StepCertificate) : Json := .mkObj [
  ("policy", policy), ("model", c.model), ("step", stepFailureJson c.failure),
  ("states", .arr (c.states.map V.toJson).toArray)]

def StepCertificate.ofJson (j : Json) : Except String StepCertificate := do
  let p ← j.getObjValAs? String "policy"
  unless p == policy do throw s!"certificate policy {p}, expected {policy}"
  let .arr vs ← j.getObjVal? "states" | throw "states"
  pure ⟨← j.getObjValAs? String "model", ← stepFailureOf (← j.getObjVal? "step"), ← vs.toList.mapM V.ofJson⟩

def stepCertificate (path : String) : IO StepCertificate := do
  match Json.parse (← IO.FS.readFile path) >>= StepCertificate.ofJson with
  | .ok c => pure c
  | .error e => throw (.userError s!"{path}: {e}")

elab "edgeTrace% " path:str : term => do return toExpr (← stepCertificate path.getString).states
elab "edgeFailure% " path:str : term => do return toExpr (← stepCertificate path.getString).failure

end F0.V11
