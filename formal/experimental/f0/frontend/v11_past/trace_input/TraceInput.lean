import V11Witness
import Lean.Util.CollectAxioms

/-!
# Local checks for integer tuple observations (F0019, experimental)

The file dump has no trace Change or PathStep. These operations take already
resolved inputs. They neither parse a trace nor establish that no other path
could match. V11 stores paths in reverse order, reports in chronological order.
-/

namespace F0.V11.TraceInput

set_option Elab.async false

abbrev Layout := List (String × Ty)

/-- Recover the state fields before range erasure, from the same admitted
model and init owner as the program. Program.state alone can be .never. -/
def loadLayout (g : Surface.Graph) (m : String) : Option (Program × Layout) := do
  let p ← (read g m).toOption
  let (env, .data d) ← (stateType g m).toOption | none
  let .struct fs ← (decl env d).toOption | none
  let layout ← (fieldTypes env fs).toOption
  return (p, layout)

/-- Only plain Int fields and flat tuples of Int are in this local fragment. -/
def intField : Ty → Bool
  | .int => true
  | .tuple ts => ts.all fun | .int => true | _ => false
  | _ => false

def tupleAt (layout : Layout) (name : String) (state : V) : Option (List V) :=
  match state with
  | .con 0 fields =>
    if distinct (layout.map Prod.fst) && layout.all (fun f => intField f.2) then
      match within [] typeDepth (.tuple (layout.map Prod.snd)) state with
      | .ok true =>
        match position (· == name) (layout.map Prod.fst) with
        | some i =>
          match nth layout i with
          | some (field, .tuple ts) =>
            match nth fields i with
            | some (.con 0 vs) =>
              if field = name ∧ ts.length = vs.length then some vs else none
            | _ => none
          | _ => none
        | none => none
      | _ => none
    else none
  | _ => none

/-- This is exactly V11's projection at the resolved field position. -/
theorem field_projection {fields : List V} {i v} (h : nth fields i = some v) :
    opProj i [.con 0 fields] = .ok v := by
  simp only [opProj, h]

theorem tupleAt_sound {layout name s vs} (h : tupleAt layout name s = some vs) :
    ∃ i ts, position (· == name) (layout.map Prod.fst) = some i ∧
      nth layout i = some (name, .tuple ts) ∧ ts.length = vs.length ∧
      within [] typeDepth (.tuple (layout.map Prod.snd)) s = .ok true ∧
      opProj i [s] = .ok (.con 0 vs) := by
  unfold tupleAt at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i fits
  split at h <;> try contradiction
  rename_i i pos
  split at h <;> try contradiction
  rename_i field ts slot
  split at h <;> try contradiction
  rename_i xs value
  split at h <;> try contradiction
  rename_i valid
  obtain ⟨rfl, arity⟩ := valid
  cases h
  exact ⟨i, ts, pos, slot, arity, fits, field_projection value⟩

/-- A mask never excuses an absent column or a non-integer value. -/
def cell (expected : Option Int) : V → Bool
  | .int actual => match expected with
    | none => true
    | some seen => seen == actual
  | _ => false

def column (i : Nat) (expected : Option Int) (vs : List V) : Bool :=
  match nth vs i with
  | some v => cell expected v
  | none => false

theorem column_sound {i expected vs} (h : column i expected vs = true) :
    ∃ z, opProj i [.con 0 vs] = .ok (.int z) ∧ (expected = none ∨ expected = some z) := by
  unfold column at h
  split at h
  · rename_i v found
    cases v with
    | int z =>
      refine ⟨z, field_projection found, ?_⟩
      cases expected with
      | none => exact .inl rfl
      | some seen => exact .inr (congrArg some (beq_iff_eq.mp (show (seen == z) = true from h)))
    | _ => cases h
  · cases h

/-- Interpret only scalar F0019 literals and holes, failing closed otherwise. -/
def scalar : Surface.Expr → Option (Option Int)
  | .mk .hole _ => some none
  | .mk (.int z) _ => some (some z)
  | _ => none

/-- Use the same length and positional discipline for tuple slots and rows. -/
def aligned {α β : Type} (test : α → β → Bool) (xs : List α) (ys : List β) : Bool :=
  xs.length == ys.length && (xs.zip ys).all (fun pair => test pair.1 pair.2)

theorem aligned_sound {α β : Type} {test : α → β → Bool} {xs ys}
    (h : aligned test xs ys = true) :
    xs.length = ys.length ∧ ∀ x y, (x, y) ∈ xs.zip ys → test x y = true := by
  simp only [aligned, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun x y => h.2 (x, y)⟩

/-- At an F0019 tuple element, a hole consumes exactly one slot. -/
def element (e : Surface.Expr) (v : V) : Bool :=
  match scalar e with
  | some expected => cell expected v
  | none => false

theorem mask_local (s : Surface.Span) (z : Int) (rest : List Surface.Expr) (vs : List V) :
    aligned element (.mk .hole s :: rest) (.int z :: vs) = aligned element rest vs := by
  apply Bool.eq_iff_iff.mpr
  simp [aligned, element, scalar, cell]

theorem literal_local (s : Surface.Span) (z actual : Int) (rest : List Surface.Expr) (vs : List V) :
    aligned element (.mk (.int z) s :: rest) (.int actual :: vs) = true ↔
      z = actual ∧ aligned element rest vs = true := by
  simp [aligned, element, scalar, cell, and_left_comm]

/-- Each row's tests see one state. A rejection concerns this candidate only.
V11.legal also requires a clean diagnostic at every supplied state. -/
def candidate (p : Program) (rows : List (List (V → Bool))) (states : List V) : Bool :=
  legal p states.reverse && aligned (fun (row : List (V → Bool)) v => row.all (· v)) rows states

theorem candidate_sound {p rows states} (h : candidate p rows states = true) :
    p.path states.reverse ∧ rows.length = states.length ∧
      ∀ row v, (row, v) ∈ rows.zip states → ∀ test ∈ row, test v = true := by
  simp only [candidate, Bool.and_eq_true] at h
  obtain ⟨path, paired⟩ := h
  obtain ⟨len, each⟩ := aligned_sound paired
  exact ⟨(legal_sound path).1, len, fun row v mem => List.all_eq_true.mp (each row v mem)⟩

open Lean in
run_cmd do
  for root in [``field_projection, ``tupleAt_sound, ``column_sound, ``aligned_sound,
      ``mask_local, ``literal_local, ``candidate_sound] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.TraceInput
