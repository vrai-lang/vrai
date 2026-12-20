import B0Callables

namespace F0029.B0
open Surface Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (headerKey declare_derived)
set_option Elab.async false

variable {g : Graph} {m : String} {s : Source} {rs : List Reference} {p : Program}

theorem table_frame (g : Graph) (s : Source) (record : Bool) :
    let last := tableState g s record
    last = {typeState g s record with fnDefs := last.fnDefs, callables := last.callables} :=
  Methods.frame _ _ _ _

private theorem no_specs (d : Declared g m s rs) (record : Bool) :
    declareSpecs.run (tableState g s record) = .ok ((),tableState g s record) := by
  let last := tableState g s record
  have size : last.units.size = 1 := by unfold last; rw [table_frame]; rfl
  have items : last.units[0]!.file.items = s.file.ast.items := by unfold last; rw [table_frame]; rfl
  change declareSpecs.run last = _
  unfold declareSpecs
  rw [StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons,
    StateT.run_bind, StateT.run_bind, StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [items]
  generalize stepEq : (fun (i : Item) (_ : PUnit) => _) = step
  have loop : (forIn s.file.ast.items PUnit.unit step).run last = .ok (.unit,last) := by
    have t := d.items
    generalize s.file.ast.items = xs at t ⊢
    rw [← stepEq]
    cases t <;> rfl
  rw [StateT.run_bind,loop]; rfl

theorem Declared.tables (d : Declared g m s rs) (plain : Plain g m)
    (h : (program s rs).Yields p) (record : Bool) :
    Tables (namesOf s) 0 (methodsOf s) (start g s record) (tableState g s record) := by
  have types := d.type_passes plain record
  have calls : declareCallables.run (typeState g s record) = .ok ((),tableState g s record) :=
    (Or.resolve_right (d.callables plain h record) (fun bad => bad.1 (d.no_width plain h))).2
  let last := tableState g s record
  have frame : last = {typeState g s record with fnDefs := last.fnDefs, callables := last.callables} :=
    table_frame g s record
  have cur : last.cur = 0 := by rw [frame]; rfl
  have size : last.units.size = 1 := by rw [frame]; rfl
  have items : last.units[0]!.file.items = s.file.ast.items := by rw [frame]; rfl
  have derived := declare_derived last size cur (by
    rw [items]
    intro r hr
    simpa [Methods.simple] using List.all_eq_true.mp d.headers.2.1 _ hr)
  have consts : defineConsts.run last = .ok ([],last) := by
    have none : last.constOrder = [] := by rw [frame]; rfl
    unfold defineConsts
    rw [StateT.run_bind,StateT.run_get,pure_bind]
    dsimp only
    rw [none]; rfl
  have done : Family.Decl.declarations.run (start g s record) = .ok ([],last) := by
    unfold Family.Decl.declarations
    rw [StateT.run_bind,types.success]
    change (declareCallables >>= fun _ => declareDerived >>= fun _ =>
      declareSpecs >>= fun _ => defineConsts).run (typeState g s record) = _
    rw [StateT.run_bind,calls]
    change (declareDerived >>= fun _ => declareSpecs >>= fun _ => defineConsts).run last = _
    rw [StateT.run_bind,derived]
    change (declareSpecs >>= fun _ => defineConsts).run last = _
    rw [StateT.run_bind,no_specs d record]
    exact consts
  refine ⟨done,?_,?_,?_,Methods.lookup _ _ _ _ d.headers.2.2,?_⟩
  · have step : (Family.Decl.declarations >>= fun es => do
        let errors := es ++ (← defineCallables)
        if let some d ← firstError errors then throw d
        let info ← inUnit 0 (lowerModel false)
        if let some d ← firstError (← drainPending) then throw d
        markRecursion
        return info).run (start g s record) = bodies.run last := by
      rw [StateT.run_bind, done]; rfl
    simp only [Family.Decl.declarations,typePasses,bind_assoc] at step
    exact step
  · rw [table_frame]; rfl
  · rw [table_frame]
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,types.scope.names⟩
  · intro x hx
    obtain ⟨a,b⟩ := Methods.outside (namesOf s) 0 (methodsOf s) (typeState g s record) x hx
    unfold tableState
    rw [a,b]
    change ({} : Std.HashMap String Callable).get? x = none ∧
      ({} : Std.HashMap String (FnItem × Nat)).get? x = none
    simp

theorem Declared.checker_bodies (d : Declared g m s rs) (plain : Plain g m)
    (h : (program s rs).Yields p) (record : Bool) :
    checkModel g m record = do
      let (_,last) ← bodies.run (tableState g s record)
      return if record then {last with effects := []} else last := by
  rw [d.checker,finish,(d.tables plain h record).rest]

run_cmd Induction.audit ``Declared.checker_bodies
#print axioms Declared.checker_bodies
end F0029.B0
