import B0Signatures

namespace F0029.B0
open Surface Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (RecordScope Header headerKey CheckedHeader checkedHeader
  SimpleItem formulaResult owner_type fn_items run_root fixedWidth)
set_option Elab.async false

variable {g : Graph} {m : String} {s : Source} {rs : List Reference} {p : Program}

/-- Describe the failing path as well, so that ordinary success can
    discharge the spelling side condition without changing admission. -/
def Outcome (P : Prop) (r : Except Diag α) (x : α) : Prop :=
  (P ∧ r = .ok x) ∨ (¬P ∧ ∃ e, r = .error e)

private structure Context (s : Source) (st : St) : Prop where
  record : RecordScope (schema s) 0 st
  names : Family.Decl.Scope (namesOf s) st
  returns : st.plainReturns = {}

private theorem Context.put {st : St} (a : Context s st) (h : Header) :
    Context s (Methods.install (namesOf s) 0 st h) := by
  have sc := a.record
  have plain : Pipeline.Surface.Tr.Fragment.PlainScope (Methods.install (namesOf s) 0 st h) :=
    ⟨sc.plain.cur,sc.plain.root,sc.plain.subs,sc.plain.structs,sc.plain.types⟩
  exact ⟨⟨plain,sc.other,sc.hit,sc.layout⟩,⟨plain,a.names.names⟩,a.returns⟩

private abbrev Step := CheckedHeader → PUnit → Check.M (ForInStep PUnit)

private theorem loop {step : Step} (hs : List Header)
    (act : ∀ h ∈ hs, ∀ st, Context s st → st.callables.contains (headerKey h) = false →
      Outcome (compatible s h.2) ((step (checkedHeader h) .unit).run st)
        (.yield .unit, Methods.install (namesOf s) 0 st h))
    (nd : (hs.map headerKey).Nodup) (st : St) (a : Context s st)
    (fresh : ∀ h ∈ hs, st.callables.contains (headerKey h) = false) :
    Outcome (∀ h ∈ hs, compatible s h.2) ((forIn (hs.map checkedHeader) PUnit.unit step).run st)
      (.unit, hs.foldl (Methods.install (namesOf s) 0) st) := by
  induction hs generalizing st with
  | nil => exact Or.inl ⟨by simp,rfl⟩
  | cons h hs ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp fresh
    obtain ⟨ty,rest⟩ := List.forall_mem_cons.mp act
    simp only [List.map_cons,List.nodup_cons] at nd
    rw [List.map_cons,List.forIn_cons,StateT.run_bind,List.forall_mem_cons]
    rcases ty st a one with ⟨good,run⟩ | ⟨bad,e,run⟩
    · have remain : ∀ x ∈ hs, (Methods.install (namesOf s) 0 st h).callables.contains
          (headerKey x) = false := by
        intro x hx
        have ne : headerKey h ≠ headerKey x :=
          fun e => nd.1 (List.mem_map.mpr ⟨x,hx,e.symm⟩)
        simp only [Methods.install,Std.HashMap.contains_insert,tail x hx,beq_eq_false_iff_ne.mpr ne]
        rfl
      rw [run,and_iff_right good]
      exact ih rest nd.2 _ (a.put h) remain
    · rw [run]
      exact Or.inr ⟨fun h => bad h.1,e,rfl⟩

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Diag β} :
    (Except.ok x >>= k) = k x := rfl

private abbrev Returns := Std.HashMap (String × String) TypeExpr

private theorem prepass {st : St} (a : Context s st) (d : Declared g m s rs) :
    (builtinHead s.methods).run st = .ok (false,st) ∧ (monoImpl s.methods).run st = .ok (false,st) := by
  have i := d.impl
  simp at i
  obtain ⟨⟨⟨⟨⟨name,ps⟩,_⟩,trait⟩,args⟩,tyArgs⟩ := i
  have other : s.record.name.text ∉ builtinTypes := a.record.other
  have no : s.record.name.text ∉ implBuiltins := by
    simp [builtinTypes] at other
    simp [implBuiltins,other]
  have hit : st.names[s.record.name.text]? = some (.def_ 0) := by
    simpa [schema] using a.record.hit
  have first : (builtinHead s.methods).run st = .ok (false,st) := by
    simp [builtinHead,trait,name,no,q,Check.unit,a.names.cur,a.names.root,StateT.run_bind,hit]
    rfl
  refine ⟨first,?_⟩
  rw [monoImpl,StateT.run_bind,first,ok_bind]
  simp [StateT.run_bind,ps,tyArgs,args,q,Check.unit,name,a.names.cur,a.names.root,a.names.structs]
  rfl

def tableState (g : Graph) (s : Source) (record : Bool) : St :=
  (methodsOf s).foldl (Methods.install (namesOf s) 0) (typeState g s record)

private theorem in_root {α : Type} {P : Prop} {st last : St} {v : α} {act : Check.M α}
    (cur : st.cur = 0) (done : last.cur = 0) (h : Outcome P (act.run st) (v,last)) :
    Outcome P ((inUnit 0 act).run st) (v,last) := by
  rcases h with ⟨ok,run⟩ | ⟨bad,e,run⟩
  · exact Or.inl ⟨ok,run_root _ _ _ _ cur done run⟩
  · refine Or.inr ⟨bad,?_⟩
    have upd : {st with cur := 0} = st := by rw [← cur]
    have caught (k : Diag → Check.M α) :
        (tryCatch act k).run st = (k e).run st := by
      change tryCatch (act.run st) (fun d => (k d).run st) = _
      rw [run]; rfl
    simp only [inUnit,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,upd,caught]
    exact ⟨_,rfl⟩

theorem Declared.callables (d : Declared g m s rs) (plain : Plain g m)
    (programOk : (program s rs).Yields p) (record : Bool) :
    Outcome (fixedWidth s.record.name.text = false)
      (declareCallables.run (typeState g s record)) ((),tableState g s record) := by
  let st := typeState g s record
  have a : Context s st := ⟨d.record_scope plain record,(d.type_passes plain record).scope,rfl⟩
  have size : st.units.size = 1 := rfl
  have items : st.units[0]!.file.items = s.file.ast.items := rfl
  have simple : ∀ i ∈ st.units[0]!.file.items, SimpleItem (schema s) i := by
    rw [items]; exact fun i mem => (Methods.simple_item (List.all_eq_true.mp d.headers.2.1 i mem)).1
  have cur : (tableState g s record).cur = 0 :=
    (congrArg St.cur (Methods.frame (namesOf s) 0 (methodsOf s) st)).trans a.names.cur
  obtain ⟨sigs,f,hf,act⟩ := d.signatures programOk
  have iff : (∀ h ∈ methodsOf s, compatible s h.2) ↔
      fixedWidth s.record.name.text = false :=
    ⟨fun h => h (header s f) (List.mem_map_of_mem hf) act,fun h _ _ _ => h⟩
  change Outcome _ (declareCallables.run st) _
  unfold declareCallables
  rw [StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  rw [size,show List.range 1 = [0] by rfl,List.forIn_cons]
  generalize preEq : (fun (_ : Item) (_ : Returns) => _) = pre
  have skip : (forIn s.file.ast.items ({} : Returns) pre).run st = .ok ({},st) := by
    have im : (pre (.impl s.methods) {}).run st = pure (.yield {},st) := by
      obtain ⟨first,second⟩ := prepass a d
      rw [← preEq,StateT.run_bind,first,ok_bind]
      dsimp only
      rw [ite_eq_right (by decide : ¬ false = true),StateT.run_bind,second,ok_bind]
      simp only [Bool.and_false,Bool.false_eq_true,↓reduceIte]
      rfl
    have r : (pre (.struct s.record) {}).run st = pure (.yield {},st) := by rw [← preEq]; rfl
    have j : (pre (.model s.model) {}).run st = pure (.yield {},st) := by rw [← preEq]; rfl
    have h := d.items
    generalize s.file.ast.items = xs at h ⊢
    cases h <;> simp only [List.forIn_cons,List.forIn_nil,StateT.run_bind,im,r,j,pure_bind] <;> rfl
  rw [StateT.run_bind,StateT.run_bind,StateT.run_bind]
  generalize bodyEq : (Check.unit >>= _) = body
  have work : Outcome (fixedWidth s.record.name.text = false) (body.run st)
      ((),tableState g s record) := by
    rw [← bodyEq,StateT.run_bind,Check.unit,StateT.run_bind,StateT.run_get,pure_bind,
      StateT.run_pure,pure_bind,a.names.cur,items,StateT.run_bind,skip,ok_bind,StateT.run_bind,
      fn_items a.record simple,ok_bind,items,d.headers.1,StateT.run_bind]
    generalize stepEq : (fun (_ : CheckedHeader) (_ : PUnit) => _) = step
    have one : ∀ h ∈ methodsOf s, ∀ cur, Context s cur → cur.callables.contains (headerKey h) = false →
        Outcome (compatible s h.2) ((step (checkedHeader h) .unit).run cur)
          (.yield .unit, Methods.install (namesOf s) 0 cur h) := by
      intro h mem cur sc fresh
      obtain ⟨f,memf,rfl⟩ := List.mem_map.mp mem
      have sig := sigs _ memf
      let mid := {cur with fnDefs := cur.fnDefs.insert (headerKey (header s f)) (f,0)}
      have key : (callableKey (some s.methods.ty) f).run cur = .ok (headerKey (header s f),cur) := by
        simp [callableKey,q,Check.unit,sc.names.cur,sc.names.root,headerKey,header]; rfl
      have scope : Family.Decl.Scope (namesOf s) mid :=
        ⟨⟨sc.names.cur,sc.names.root,sc.names.subs,sc.names.structs,sc.names.types⟩,sc.names.names⟩
      have owner : ((some s.methods.ty).mapM Check.namedType).run mid = .ok (some (.def_ 0),mid) := by
        have i := d.impl
        simp only [Bool.and_eq_true,beq_iff_eq] at i
        have hit : mid.names.get? s.methods.ty.text = some (.def_ 0) := by
          rw [i.1.1.1.1.1]; exact sc.record.hit
        simp only [Option.mapM,StateT.run_map,owner_type mid scope.toPlainScope _ 0 hit]; rfl
      have self : s.record.name.text ≠ "Self" := by
        have h := d.reserved; simp at h; exact h.1
      obtain ⟨no,t,ret,result⟩ := sig.result_type sc.record.other self scope
      rw [← stepEq]
      dsimp only [checkedHeader,header]
      simp only [sig.mono,List.isEmpty_nil,↓reduceIte]
      rw [StateT.run_bind,key,ok_bind,StateT.run_bind,StateT.run_get,pure_bind]
      dsimp only
      rw [fresh]
      simp only [Bool.false_eq_true,↓reduceIte,StateT.run_bind,StateT.run_modify,pure_bind]
      split
      · rename_i fair e
        change formulaResult f.ret = some fair at e
        rw [no] at e
        contradiction
      rw [StateT.run_bind,owner,ok_bind]
      have recTy : ∃ fs, (structFields (.def_ 0)).run mid = .ok (some (0,fs),mid) := by
        obtain ⟨fs,slot⟩ := sc.record.layout
        obtain ⟨lt,atId⟩ := Array.getElem?_eq_some_iff.mp slot
        refine ⟨fs,?_⟩
        simp only [structFields,defOf,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind]
        erw [getElem!_pos cur.types 0 lt,atId]
        rfl
      obtain ⟨fs,isStruct⟩ := recTy
      have args := Methods.arguments scope (some (.def_ 0)) f.params [] (by rw [sig.args];rfl)
      cases recv : f.selfParam
      all_goals
        dsimp only
        erw [StateT.run_bind,args,ok_bind]
        simp only [StateT.run_bind,ret,ok_bind]
        rcases result with ⟨good,rfl⟩ | ⟨bad,k,sign,n,rfl⟩
        · refine Or.inl ⟨good,?_⟩
          cases k : f.kind <;> simp only [Methods.install,Methods.callable,Methods.parameterTypes,
            k,recv,sig.args] <;> try rfl
          erw [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_bind,isStruct,ok_bind]
          simp only [Option.isNone_some,Bool.and_false,Bool.false_eq_true,↓reduceIte]
          rfl
        · refine Or.inr ⟨bad,?_⟩
          have move := sig.move
          rw [recv] at move
          have empty : mid.plainReturns = {} := sc.returns
          rw [k]
          simp only [StateT.run_bind,StateT.run_get,pure_bind,structFields,
            move,empty,Std.HashMap.contains_empty]
          exact ⟨_,rfl⟩
    have result := loop (methodsOf s) one d.headers.2.2 st a (by
      have empty : st.callables = {} := rfl
      simp [empty])
    rw [← iff]
    rcases result with ⟨ok,run⟩ | ⟨bad,e,run⟩
    · rw [run]; exact Or.inl ⟨ok,rfl⟩
    · rw [run]; exact Or.inr ⟨bad,e,rfl⟩
  rcases in_root a.names.cur cur work with ⟨ok,run⟩ | ⟨bad,e,run⟩
  · rw [run]; exact Or.inl ⟨ok,rfl⟩
  · rw [run]; exact Or.inr ⟨bad,e,rfl⟩

theorem Declared.no_width (d : Declared g m s rs) (plain : Plain g m)
    (h : (program s rs).Yields p) : fixedWidth s.record.name.text = false := by
  rcases d.callables plain h false with ⟨ok,_⟩ | ⟨_,e,err⟩
  · exact ok
  have run : (Check.run false).run (start g s false) = .error e := by
    have step : (do
        typePasses
        declareCallables
        declareDerived
        declareSpecs
        let errors := (← defineConsts) ++ (← defineCallables)
        if let some d ← firstError errors then throw d
        let info ← inUnit 0 (lowerModel false)
        if let some d ← firstError (← drainPending) then throw d
        markRecursion
        return info : Check.M ModelInfo).run (start g s false) = .error e := by
      rw [StateT.run_bind,(d.type_passes plain false).success,ok_bind]
      dsimp only
      rw [StateT.run_bind,err]; rfl
    simp only [typePasses,bind_assoc] at step
    exact step
  obtain ⟨last,ok⟩ := plain
  rw [d.checker] at ok
  unfold finish at ok
  rw [run] at ok
  contradiction

run_cmd Induction.audit ``Declared.no_width
#print axioms Declared.no_width

end F0029.B0
