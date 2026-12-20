import B0Reserve

namespace F0029.B0
open Surface Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (run_root)
set_option Elab.async false

variable {g : Graph} {m : String} {s : Source} {rs : List Reference}

def namesOf (s : Source) : Names := [(s.record.name.text,0)]

def columnsOf (s : Source) : List Check.Field :=
  s.record.fields.map fun f => ⟨f.name.text,.bool⟩

def typeState (g : Graph) (s : Source) (record : Bool) : St :=
  install 0 (.struct (columnsOf s)) (reservedState g s record)

theorem Declared.columns (d : Declared g m s rs) :
    Family.Decl.layout (namesOf s) s.record.fields = some (columnsOf s) := by
  have nodup := of_decide_eq_true (Bool.and_eq_true_iff.mp d.fields).2
  unfold Family.Decl.layout Family.Decl.collect
  rw [ite_eq_left nodup]
  apply mapM_as
  intro f mem
  have t := d.types _ mem
  unfold namedType at t
  split at t <;> try contradiction
  rename_i eq
  rw [field,eq]
  simp only [column,scalar,eq_of_beq t,↓reduceIte]
  rfl

private theorem plain_fields {ds : List FieldDecl}
    (ok : ∀ f ∈ ds, namedType "Bool" f.ty = true)
    (step : FieldDecl → PUnit → Check.M (ForInStep PUnit))
    (idle : ∀ x p t y sp, step ⟨y,.mk (.path ⟨[x],p⟩ []) t,sp⟩ .unit = pure (.yield .unit)) :
    forIn ds PUnit.unit step = pure PUnit.unit := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have head : step d .unit = pure (.yield .unit) := by
      have h := ok d (.head _)
      obtain ⟨y,ty,sp⟩ := d
      change namedType "Bool" ty = true at h
      unfold namedType at h
      split at h <;> first | apply idle | contradiction
    rw [List.forIn_cons,head,pure_bind]
    exact ih fun x hx => ok _ (.tail _ hx)

theorem Declared.define (d : Declared g m s rs) (plain : Plain g m) (record : Bool) :
    defineTypes.run (reservedState g s record) = .ok ((),typeState g s record) := by
  let st := reservedState g s record
  have a : Family.Decl.Scope (namesOf s) st := (d.allocate_record plain record).2.toScope
  have size : st.units.size = 1 := rfl
  have hit : (namesOf s).lookup s.record.name.text = some 0 := by simp [namesOf]
  have items : st.units[0]!.file.items = s.file.ast.items := rfl
  change defineTypes.run st = _
  unfold defineTypes
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons]
  generalize stepEq : (fun (item : Item) (_ : PUnit) => _) = step
  have act : (step (.struct s.record) .unit).run st = .ok (.yield .unit,typeState g s record) := by
    rw [← stepEq]
    simp only [Check.q, Check.unit, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
      a.cur, a.root, String.empty_append, a.names, hit, Option.map_some, fields_run a d.columns,
      beq_self_eq_true, ↓reduceIte]
    rw [plain_fields d.types]
    · rfl
    · intros; rfl
  have loop : (forIn s.file.ast.items PUnit.unit step).run st = .ok (.unit,typeState g s record) := by
    have h := d.items
    have i : ∀ u, (step (.impl s.methods) .unit).run u = pure (.yield .unit,u) := by
      rw [← stepEq]; intros; rfl
    have j : ∀ u, (step (.model s.model) .unit).run u = pure (.yield .unit,u) := by
      rw [← stepEq]; intros; rfl
    have act' : (step (.struct s.record) .unit).run st = pure (.yield .unit,typeState g s record) := act
    generalize s.file.ast.items = xs at h ⊢
    cases h <;> simp only [List.forIn_cons,List.forIn_nil,StateT.run_bind,i,j,act',pure_bind] <;> rfl
  rw [StateT.run_bind,StateT.run_bind,StateT.run_bind,run_root () _ st (typeState g s record) a.cur rfl]
  · rfl
  · rw [StateT.run_bind,Check.unit,StateT.run_bind,StateT.run_get,
        pure_bind,StateT.run_pure,pure_bind,a.cur,items,StateT.run_bind,loop]
    rfl

theorem Declared.no_constants (d : Declared g m s rs) (record : Bool) :
    (declareConsts false).run (reservedState g s record) = .ok ((),reservedState g s record) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,entries⟩ := d.settings
  let st := reservedState g s record
  have cur : st.cur = 0 := rfl
  have size : st.units.size = 1 := rfl
  have e : st.model.entries = s.model.entries := rfl
  have empty : constItems st.units[0]!.file = [] := by
    change constItems s.file.ast = []
    have t := d.items
    unfold constItems
    generalize s.file.ast.items = xs at t ⊢
    cases t <;> rfl
  change (declareConsts false).run st = _
  unfold declareConsts
  rw [StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  rw [e]
  generalize entryEq : (fun (e : ModelEntry) (g : List (String × Expr)) => _) = read
  have skip : forIn s.model.entries ([] : List (String × Expr)) read = pure [] := by
    rw [← entryEq,entries]; rfl
  rw [skip, StateT.run_bind, StateT.run_pure, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons]
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, run_root #[] _ st st cur cur]
  · simp only [Bind.bind, Except.bind, StateT.bind, StateT.run, StateT.pure,
      pure, Except.pure, List.forIn_nil, Array.empty_append, Array.mapM_empty]
    rfl
  · rw [StateT.run_bind, Check.unit, StateT.run_bind, StateT.run_get,
      pure_bind, StateT.run_pure, pure_bind, cur, empty]
    rfl

theorem Declared.type_passes (d : Declared g m s rs) (plain : Plain g m) (record : Bool) :
    Typed (namesOf s) (start g s record) (typeState g s record) := by
  obtain ⟨first,a⟩ := d.allocate_record plain record
  let t := reservedState g s record
  have givens : checkGivens.run t = .ok ((),t) := rfl
  refine ⟨?_,Changes.scope (s := t) rfl a.toScope,rfl⟩
  unfold typePasses
  rw [StateT.run_bind,first]
  change (declareConsts false >>= fun _ => checkGivens >>= fun _ => defineTypes).run t = _
  rw [StateT.run_bind,d.no_constants record]
  change (checkGivens >>= fun _ => defineTypes).run t = _
  rw [StateT.run_bind,givens]
  exact d.define plain record

run_cmd Induction.audit ``Declared.type_passes
#print axioms Declared.type_passes

end F0029.B0
