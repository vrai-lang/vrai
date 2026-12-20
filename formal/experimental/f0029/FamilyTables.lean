import FamilyMethods

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Schema Header headers headerKey RecordScope declare_derived)

private theorem noSpecs {s : Schema} (st : St) (size : st.units.size = 1)
    (items : st.units[0]!.file.items.all (Methods.simple s) = true) :
    declareSpecs.run st = .ok ((), st) := by
  unfold declareSpecs
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons,
    StateT.run_bind, StateT.run_bind, StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  generalize stepEq : (fun (i : Item) (_ : PUnit) => _) = step
  have loop (xs : List Item) (ok : xs.all (Methods.simple s) = true) :
      (forIn xs PUnit.unit step).run st = .ok (.unit, st) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.all_cons,Bool.and_eq_true] at ok
      have skip : (step i .unit).run st = .ok (.yield .unit, st) := by
        rw [← stepEq]
        cases i <;> try rfl
        simp [Methods.simple] at ok
      rw [List.forIn_cons, StateT.run_bind, skip]
      exact ih ok.2
  rw [StateT.run_bind, loop _ items]
  rfl

def declarations : Check.M (List Check.Diag) := do
  typePasses
  declareCallables
  declareDerived
  declareSpecs
  defineConsts

def bodies : Check.M ModelInfo := do
  let errors ← defineCallables
  if let some d ← firstError errors then throw d
  let info ← inUnit 0 (lowerModel false)
  if let some d ← firstError (← drainPending) then throw d
  markRecursion
  return info

structure Tables (ns : Names) (id : Nat) (hs : List Header) (s last : St) : Prop where
  success : declarations.run s = .ok ([], last)
  rest : (Check.run false).run s = bodies.run last
  model : last.model = s.model
  scope : Scope ns last
  installed : ∀ h ∈ hs,
    last.callables.get? (headerKey h) = some (Methods.callable ns id h.2) ∧
    last.fnDefs.get? (headerKey h) = some (h.2, 0)
  absent : ∀ x ∉ hs.map headerKey,
    last.callables.get? x = none ∧ last.fnDefs.get? x = none

private theorem prefix_run {s last : St}
    (done : declarations.run s = .ok ([],last)) :
    (Check.run false).run s = bodies.run last := by
  have step : (declarations >>= fun es => do
      let errors := es ++ (← defineCallables)
      if let some d ← firstError errors then throw d
      let info ← inUnit 0 (lowerModel false)
      if let some d ← firstError (← drainPending) then throw d
      markRecursion
      return info).run s = bodies.run last := by
    rw [StateT.run_bind, done]
    rfl
  simp only [declarations, typePasses, bind_assoc] at step
  exact step

theorem table_passes {s t ns id owner hs} (types : Typed ns s t)
    (one : s.units.size = 1) (empty : s.callables = {}) (defs : s.fnDefs = {})
    (order : s.constOrder = [])
    (record : RecordScope owner id t)
    (items : s.units[0]!.file.items.all (Methods.simple owner) = true)
    (list : s.units[0]!.file.items.flatMap headers = hs)
    (unique : (hs.map headerKey).Nodup)
    (valid : hs.all (Methods.valid owner ns) = true) :
    Tables ns id hs s (hs.foldl (Methods.install ns id) t) := by
  let last := hs.foldl (Methods.install ns id) t
  have frame : last = {t with fnDefs := last.fnDefs, callables := last.callables} :=
    Methods.frame ns id hs t
  have units : t.units = s.units := by rw [types.frame]
  have keep : last.units = s.units := by rw [frame]; exact units
  have cur : last.cur = 0 := by rw [frame]; exact record.plain.cur
  have size : last.units.size = 1 := by rw [keep,one]
  have inputs : last.units[0]!.file.items.all (Methods.simple owner) = true := by rw [keep,items]
  have calls := Methods.declare record types.scope (by rw [units,one])
    (by rw [types.frame]; exact empty) (by rw [units,items])
    (by rw [units,list]; exact unique) (by rw [units,list,valid])
  rw [units,list] at calls
  have derived := declare_derived last size cur (by
    intro r hr
    have h := List.all_eq_true.mp inputs _ hr
    simpa [Methods.simple] using h)
  have specs := noSpecs last size inputs
  have consts : defineConsts.run last = .ok ([],last) := by
    have none : last.constOrder = [] := by rw [frame,types.frame]; exact order
    unfold defineConsts
    rw [StateT.run_bind,StateT.run_get,pure_bind]
    dsimp only
    rw [none]
    rfl
  have done : declarations.run s = .ok ([],last) := by
    unfold declarations
    rw [StateT.run_bind,types.success]
    change (declareCallables >>= fun _ => declareDerived >>= fun _ => declareSpecs >>= fun _ => defineConsts).run t = _
    rw [StateT.run_bind,calls]
    change (declareDerived >>= fun _ => declareSpecs >>= fun _ => defineConsts).run last = _
    rw [StateT.run_bind,derived]
    change (declareSpecs >>= fun _ => defineConsts).run last = _
    rw [StateT.run_bind,specs]
    exact consts
  refine ⟨done, prefix_run done, ?_, ?_, Methods.lookup ns id hs t unique, ?_⟩
  · change last.model = s.model
    rw [frame,types.frame]
  · change Scope ns last
    rw [frame]
    exact ⟨⟨types.scope.cur,types.scope.root,types.scope.subs,types.scope.structs,
      types.scope.types⟩,types.scope.names⟩
  · intro x hx
    obtain ⟨a,b⟩ := Methods.outside ns id hs t x hx
    rw [a,b,types.frame]
    simp [empty,defs]

run_cmd F0029.Induction.audit ``table_passes

theorem Tables.same {ns id hs s t u v} (a : Tables ns id hs s t) (b : Tables ns id hs u v)
    (x : String) : t.names.get? x = v.names.get? x ∧
    t.callables.get? x = v.callables.get? x ∧ t.fnDefs.get? x = v.fnDefs.get? x := by
  refine ⟨(a.scope.names x).trans (b.scope.names x).symm,?_⟩
  by_cases mem : x ∈ hs.map headerKey
  · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ac,ad⟩ := a.installed h hh
    obtain ⟨bc,bd⟩ := b.installed h hh
    exact ⟨ac.trans bc.symm,ad.trans bd.symm⟩
  obtain ⟨ac,ad⟩ := a.absent x mem
  obtain ⟨bc,bd⟩ := b.absent x mem
  exact ⟨ac.trans bc.symm,ad.trans bd.symm⟩

run_cmd F0029.Induction.audit ``Tables.same

end F0029.Family.Decl
