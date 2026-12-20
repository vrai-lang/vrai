import InstanceMethods
import InstanceSpecs
import InstanceFields
import FamilyLinks

namespace F0029.Instance.Calls
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Schema Header headers headerKey RecordScope declare_derived)
set_option maxHeartbeats 1800000
set_option Elab.async false

def locate (hs : List Header) (x : String) := hs.find? (fun h => headerKey h == x)

variable {s : Schema} {ns : Family.Decl.Names} {id : Nat}

private theorem outside (s ns id) (hs : List Header) (st : St) (x : String)
    (fresh : x ∉ hs.map headerKey) :
    let last := hs.foldl (install s ns id) st
    last.callables.get? x = st.callables.get? x ∧ last.fnDefs.get? x = st.fnDefs.get? x := by
  induction hs generalizing st with
  | nil => exact ⟨rfl,rfl⟩
  | cons h hs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at fresh
    obtain ⟨a,b⟩ := ih (install s ns id st h) fresh.2
    refine ⟨a.trans ?_,b.trans ?_⟩ <;> unfold install <;> split <;>
      simp [put,Std.HashMap.getElem?_insert,Ne.symm fresh.1]

/-- A lookup, including its definition and origin, for any key or miss. -/
def Exact (s : Schema) (ns : Family.Decl.Names) (id : Nat) (hs : List Header) (st : St) : Prop :=
  ∀ x, st.callables.get? x = (locate hs x).bind (read s ns id) ∧
    st.fnDefs.get? x = (locate hs x).map (fun h => (h.2,0))

private theorem lookup (hs : List Header) (st : St)
    (empty : st.callables = {}) (defs : st.fnDefs = {})
    (nd : (hs.map headerKey).Nodup) (valid : hs.all (fun h => (read s ns id h).isSome) = true) :
    Exact s ns id hs (hs.foldl (install s ns id) st) := by
  intro x
  suffices aux : ∀ (u : St), (hs.foldl (install s ns id) u).callables.get? x =
      ((locate hs x).bind (read s ns id)).or (u.callables.get? x) ∧
      (hs.foldl (install s ns id) u).fnDefs.get? x =
        ((locate hs x).map (fun h => (h.2,0))).or (u.fnDefs.get? x) by
    simpa [empty,defs] using aux st
  induction hs with
  | nil => intro u; exact ⟨rfl,rfl⟩
  | cons h hs ih =>
    intro u
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp one
    have wrote : install s ns id u h = put u h c := by rw [install,hc]
    rw [List.foldl_cons,wrote]
    by_cases eq : headerKey h = x
    · subst x
      obtain ⟨a,b⟩ := outside s ns id hs (put u h c) _ nd.1
      rw [a,b]
      simp [locate,put,hc]
    · have rest := ih nd.2 tail (put u h c)
      simp [locate,put,eq,Std.HashMap.getElem?_insert] at rest ⊢
      exact rest

def passes : Check.M Unit := do
  declareCallables
  declareDerived
  declareSpecs

def remaining : Check.M ModelInfo := do
  let errors := (← defineConsts) ++ (← defineCallables)
  if let some d ← firstError errors then throw d
  let info ← inUnit 0 (lowerModel false)
  if let some d ← firstError (← drainPending) then throw d
  markRecursion
  return info

def finish (st : St) : Except Diag (ModelInfo × St) := do
  let (info,u) ← remaining.run st
  return (info,{u with effects := []})

theorem continueAt {u v : St} (pass : passes.run u = .ok ((),v)) :
    Fields.finish u = finish v := by
  have eq : (passes >>= fun _ => remaining).run u = remaining.run v := by
    rw [StateT.run_bind,pass]
    rfl
  simp only [passes,bind_assoc] at eq
  have rest : Names.afterDefinitions.run u = remaining.run v := eq
  unfold Fields.finish finish
  rw [rest]

def result (s ns id) (xs : List Item) (st : St) :=
  (specs xs).foldl register ((xs.flatMap headers).foldl (install s ns id) st)

structure Built (s ns id) (xs : List Item) (st last : St) : Prop where
  run : passes.run st = .ok ((),last)
  frame : last = {st with callables := last.callables,fnDefs := last.fnDefs,specs := last.specs}
  unique : ((xs.flatMap headers).map headerKey).Nodup
  valid : (xs.flatMap headers).all (fun h => (read s ns id h).isSome) = true
  exact : Exact s ns id (xs.flatMap headers) last

theorem build {st : St} (scope : RecordScope s id st) (a : Family.Decl.Scope ns st)
    (size : st.units.size = 1) (empty : st.callables = {}) (defs : st.fnDefs = {})
    (unused : st.specs = {}) (items : st.units[0]!.file.items.all (simple s) = true)
    (unique : ((st.units[0]!.file.items.flatMap headers).map headerKey).Nodup)
    (valid : (st.units[0]!.file.items.flatMap headers).all (fun h => (read s ns id h).isSome) = true)
    (sp : ((specs st.units[0]!.file.items).map specKey).Nodup) :
    let xs := st.units[0]!.file.items
    Built s ns id xs st (result s ns id xs st) := by
  intro xs
  let mid := (xs.flatMap headers).foldl (install s ns id) st
  have same := frame s ns id (xs.flatMap headers) st
  have units : mid.units = st.units := (congrArg St.units same).trans rfl
  have size' : mid.units.size = 1 := by rw [units,size]
  have cur : mid.cur = 0 := (congrArg St.cur same).trans scope.plain.cur
  have derived := declare_derived mid size' cur (by
    rw [units]
    intro r hr
    exact single (List.all_eq_true.mp items _ hr))
  have registered := spec_pass mid size' (by rw [units]; exact scope.plain.root)
    ((congrArg St.specs same).trans unused) (by rw [units]; exact sp)
  rw [units] at registered
  have final := register_frame (specs xs) mid
  refine ⟨?_,?_,unique,valid,?_⟩
  · have ok := declare scope a size empty items unique valid
    unfold passes
    rw [StateT.run_bind,ok]
    change (declareDerived >>= fun _ => declareSpecs).run mid = _
    rw [StateT.run_bind,derived]
    exact registered
  · unfold result
    change (specs xs).foldl register mid = _
    rw [final]
    dsimp [mid] at same ⊢
    rw [same]
  · intro x
    change ((specs xs).foldl register mid).callables.get? _ = _ ∧
      ((specs xs).foldl register mid).fnDefs.get? _ = _
    rw [final]
    exact lookup _ st empty defs unique valid x

run_cmd Induction.audit ``build
end F0029.Instance.Calls
