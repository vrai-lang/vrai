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

/-! ## A single evaluation of the source per state

The three checks in a refinement slice all need the very same `Program.look`.
Splitting them across kernel declarations loses the result of that reduction.
Share the raw successor list, including duplicates and targets outside constraints.
The result projects back to the original three premises of `safeR`. -/

namespace Fast.Joint

/-- Every map and its spec have a result at this state. -/
def Seen (c : RefineContext) (v : V) : Prop :=
  ∀ r ∈ c.refined, ∃ x, r.look v = .ok x

def SeenAll (c : RefineContext) (t : Tree) : Prop := ∀ v, t.Mem v → Seen c v

/-- For targets covered by slots, the spec's transition out of the image is
checked at the target itself. The edge still has to map to an allowed step. -/
def mapsTo (r : Refined) (a : V) (xs : List V) (w : V) : Bool :=
  match r.imageOf w with
  | .ok b => a.same b || mem b xs
  | _ => false

theorem follows_of_seen {r : Refined} {a xs w all} (h : mapsTo r a xs w = true)
    (seen : ∃ x, r.look w = .ok x) : r.follows all a xs w = true := by
  obtain ⟨⟨b, ys⟩, look⟩ := seen
  obtain ⟨image, after⟩ := Refined.look_ok.mp look
  simp only [mapsTo, image] at h
  simp only [Refined.follows, image, after, h, Bool.or_true, Bool.and_self]

def images (bounded : Bool) (c : RefineContext) (all : Tree) (v : V) (ws : List V) : Bool :=
  c.refined.all fun r => match r.look v with
    | .ok (a, xs) => if bounded then ws.all (r.follows all a xs) else ws.all (mapsTo r a xs)
    | _ => false

def step (bounded : Bool) (c : RefineContext) (all : Tree) (v : V) (ns : List Nat) : Bool :=
  let s := c.steps
  match s.context.base.look v with
  | .ok (raw, none) =>
    -- Evaluate properties and maps on table literals instead of transition expressions.
    -- Constrained steps can leave the table, so they still use the raw successors.
    let ws := if bounded then raw else ns.filterMap (fetch all)
    (if bounded then admitted s.context none v && FastC.lands s.context all (some v) raw ns
     else hits all raw ns) &&
    (s.properties.isEmpty || ws.all (s.keeps v)) && images bounded c all v ws
  | _ => false

def Stepped (bounded : Bool) (c : RefineContext) (all : Tree) (v : V) : Prop :=
  (if bounded then FastC.Stepped c.steps.context all v else Fast.Stepped c.steps.context.base all v) ∧
  c.steps.heldAt v = true ∧ Seen c v ∧ (SeenAll c all → goodR c all v = true)

theorem step_sound {bounded c all v ns} (h : step bounded c all v ns = true) :
    Stepped bounded c all v := by
  simp only [step, images] at h
  split at h
  next ws look =>
    have same : (if bounded then ws else ns.filterMap (fetch all)) = ws := by
      cases bounded
      · simp only [Bool.and_eq_true] at h
        exact fetch_hits h.1.1
      · rfl
    rw [same] at h
    simp only [Bool.and_eq_true] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases bounded
      · exact Fast.step_sound (ns := ns) (by simp only [Fast.step, look]; exact h.1.1)
      · exact FastC.step_sound (ns := ns) (by simp only [FastC.step, look]; exact h.1.1)
    · simp only [StepContext.heldAt, look]
      rcases Bool.or_eq_true _ _ |>.mp h.1.2 with empty | kept
      · exact List.all_eq_true.mpr fun _ _ =>
          StepContext.keeps_iff.mpr (StepContext.judge_nil (List.isEmpty_iff.mp empty) _)
      · exact kept
    · intro r hr
      have k := List.all_eq_true.mp h.2 r hr
      split at k
      · exact ⟨_, by assumption⟩
      · cases k
    · intro seen
      apply List.all_eq_true.mpr
      intro r hr
      have k := List.all_eq_true.mp h.2 r hr
      simp only [Refined.goodAt, look]
      split at k
      · rename_i a xs found
        rw [found]
        cases bounded
        · apply List.all_eq_true.mpr
          intro w hw
          exact follows_of_seen (List.all_eq_true.mp k w hw) (seen w (mem_hits h.1.1 w hw) r hr)
        · exact k
      · cases k
  next => cases h

def cover (bounded : Bool) (c : RefineContext) (all : Tree) : Tree → Slots → Bool
  | .leaf, .leaf => true
  | .node l v r, .node a ns b =>
    cover bounded c all l a && (step bounded c all v ns && cover bounded c all r b)
  | _, _ => false

def Covered (bounded : Bool) (c : RefineContext) (all t : Tree) : Prop :=
  (if bounded then FastC.Covered c.steps.context all t else Fast.Covered c.steps.context.base all t) ∧
  Held c.steps t ∧ SeenAll c t ∧ (SeenAll c all → Refines c all t)

/-- Discharge the target checks only after joining the entire closure. -/
theorem Covered.refines {bounded c all} (h : Covered bounded c all all) : Refines c all all :=
  h.2.2.2 h.2.2.1

theorem Covered.node {bounded c all l v r} (a : Covered bounded c all l)
    (b : Stepped bounded c all v) (d : Covered bounded c all r) :
    Covered bounded c all (.node l v r) := by
  refine ⟨?_, Held.node a.2.1 b.2.1 d.2.1, ?_, fun seen =>
    Refines.node (a.2.2.2 seen) (b.2.2.2 seen) (d.2.2.2 seen)⟩
  · cases bounded
    · exact Fast.Covered.node a.1 b.1 d.1
    · exact FastC.Covered.node a.1 b.1 d.1
  · intro w hw
    rcases hw with hw | rfl | hw
    · exact a.2.2.1 _ hw
    · exact b.2.2.1
    · exact d.2.2.1 _ hw

theorem covered {bounded c all} : ∀ {t s}, cover bounded c all t s = true → Covered bounded c all t
  | .leaf, _, _ => by
    refine ⟨?_, rfl, fun _ m => False.elim m, fun _ => rfl⟩
    cases bounded <;> exact fun _ m => False.elim m
  | .node .., .leaf, h => by cases h
  | .node l v r, .node a ns b, h => by
    simp only [cover, Bool.and_eq_true] at h
    exact Covered.node (covered h.1) (step_sound h.2.1) (covered h.2.2)

/-! A wide row can retain every reduction of every step property until the
kernel finishes the declaration. Split only that universal check. The raw
transition must still hit the original slots in order, duplicates included. -/

def targets (c : RefineContext) (all : Tree) (v : V) (ns : List Nat) : Bool :=
  (ns.filterMap (fetch all)).all (c.steps.keeps v)

theorem targets_append {c all v a b} (ha : targets c all v a = true) (hb : targets c all v b = true) :
    targets c all v (a ++ b) = true := by
  simp only [targets, List.filterMap_append, List.all_append, Bool.and_eq_true]
  exact ⟨ha, hb⟩

def mappedRow (c : RefineContext) (all : Tree) (v : V) (ns : List Nat) : Bool :=
  match c.steps.context.base.look v with
  | .ok (raw, none) => hits all raw ns && images false c all v (ns.filterMap (fetch all))
  | _ => false

theorem from_targets {c all v ns} (row : mappedRow c all v ns = true)
    (checked : targets c all v ns.eraseDups = true) : Stepped false c all v := by
  have kept : targets c all v ns = true := by
    simp only [targets, List.all_eq_true, List.mem_filterMap, List.mem_eraseDups] at checked ⊢
    exact checked
  apply step_sound (ns := ns)
  unfold mappedRow at row
  split at row
  next raw look =>
    unfold targets at kept
    simp only [step, look, Bool.false_eq_true, ↓reduceIte, kept, Bool.or_true, Bool.and_true]
    exact row
  next => cases row

open Lean Elab Command in
private partial def chunks (name : Name) (args : Array Expr) (ns : List Nat) : CommandElabM Expr := do
  if ns.length ≤ 4 then
    return ← proveReduction name (mkAppN (mkConst ``targets) (args.push (toExpr ns)))
  let (a, b) := ns.splitAt (ns.length / 2)
  let left ← chunks (name ++ `left) args a
  let right ← chunks (name ++ `right) args b
  return mkAppN (mkConst ``targets_append) (args ++ #[toExpr a, toExpr b, left, right])

open Lean Elab Command in
private def listedStep (name : Name) (here : Array Expr) (ns : List Nat) : CommandElabM Expr := do
  let #[_, c, all, v] := here | throwError "expected a mapped state"
  let checked ← chunks name #[c, all, v] ns.eraseDups
  let args := #[c, all, v, toExpr ns]
  return mkAppN (mkConst ``from_targets) (args ++ #[reduces (mkAppN (mkConst ``mappedRow) args), checked])

open Lean Elab Command in
/-- Use the existing slots and slice boundaries for all three obligations. -/
elab "refineslice " bounded:ident path:str at_:str : command => do
  let (kind, mode) ← match bounded.getId with
    | `plain => pure (states, mkConst ``false)
    | `listed | `listedLeft | `listedRight => pure (perState, mkConst ``false)
    | `constrained => pure (perState, mkConst ``true)
    | _ => throwError "expected plain, listed or constrained"
  let k := { kind with
    space := `F0.V11.Fast.Joint
    claim := ``Stepped
    check := ``step
    sound := ``step_sound
    context := [mode, mkConst `mapped] }
  let child := match bounded.getId with
    | `listedLeft => some false
    | `listedRight => some true
    | _ => none
  k.slice path.getString at_.getString
    (wide := if bounded.getId == `listed || child.isSome then some listedStep else none) (child := child)

end Fast.Joint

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
