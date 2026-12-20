import InstanceSignatures

/- Adapt the two loops in FamilyMethods to arbitrary column signatures
and to files containing constants and specifications. The lookup proof
requires a successful read for every header. -/
namespace F0029.Instance.Calls
open _root_.Surface _root_.Surface.Check
open Family.Decl
open Pipeline.Surface.Tr.Fragment
  (Schema Header headers headerKey CheckedHeader checkedHeader receiver RecordScope
    SimpleItem formulaResult owner_type fn_items run_root)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option Elab.async false

private theorem ordinary_impl {s id st} (scope : RecordScope s id st)
    {i : ImplItem} (simple : SimpleItem s (.impl i)) :
    (builtinHead i).run st = .ok (false, st) ∧ (monoImpl i).run st = .ok (false, st) := by
  obtain ⟨name, ps, trait, args, tyArgs⟩ := simple
  have other := scope.other
  have no : s.state ∉ implBuiltins := by
    simp [builtinTypes] at other
    simp [implBuiltins, other]
  have first : (builtinHead i).run st = .ok (false, st) := by
    simp [builtinHead, trait, name, no, q, Check.unit, scope.plain.cur, scope.plain.root,
      StateT.run_bind]
    rw [show st.names[s.state]? = some (.def_ id) by simpa using scope.hit]
    rfl
  refine ⟨first, ?_⟩
  rw [monoImpl, StateT.run_bind, first]
  change (pure (false, st) >>= _) = _
  rw [pure_bind]
  simp [StateT.run_bind, ps, tyArgs, args, q, Check.unit, name,
    scope.plain.cur, scope.plain.root, scope.plain.structs]
  rfl

private abbrev Returns := Std.HashMap (String × String) TypeExpr

private theorem idle {s : Schema} (st : St) (xs : List Item)
    (items : ∀ i ∈ xs, simple s i = true)
    (step : Item → Returns → Check.M (ForInStep Returns))
    (act : ∀ i, simple s i = true → (step i {}).run st = .ok (.yield {},st)) :
    (forIn xs ({} : Returns) step).run st = .ok ({},st) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons, StateT.run_bind, act _ (items i (.head _))]
    exact ih (List.forall_mem_cons.mp items).2

private theorem is_struct {s id st} (scope : RecordScope s id st) :
    ∃ fs, (structFields (.def_ id)).run st = .ok (some (id, fs), st) := by
  obtain ⟨fs, slot⟩ := scope.layout
  obtain ⟨lt, atId⟩ := Array.getElem?_eq_some_iff.mp slot
  refine ⟨fs, ?_⟩
  simp only [structFields, defOf, StateT.run_bind, StateT.run_get,
    StateT.run_pure, pure_bind, getElem!_pos st.types id lt, atId]
  rfl

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem frame (s ns id) (hs : List Header) (st : St) :
    let last := hs.foldl (install s ns id) st
    last = {st with fnDefs := last.fnDefs, callables := last.callables} := by
  induction hs generalizing st with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.foldl_cons,install]
    cases read s ns id h <;> exact ih _

private theorem walk {s id ns} (hs : List Header)
    (step : CheckedHeader → PUnit → Check.M (ForInStep PUnit))
    (act : ∀ h c st, RecordScope s id st → Family.Decl.Scope ns st → read s ns id h = some c →
      st.callables.contains (headerKey h) = false →
      (step (checkedHeader h) .unit).run st = .ok (.yield .unit,put st h c))
    (nd : (hs.map headerKey).Nodup)
    (valid : ∀ h ∈ hs, (read s ns id h).isSome = true)
    (st : St) (scope : RecordScope s id st) (a : Family.Decl.Scope ns st)
    (fresh : ∀ h ∈ hs, st.callables.contains (headerKey h) = false) :
    (forIn (hs.map checkedHeader) PUnit.unit step).run st =
      .ok (.unit, hs.foldl (install s ns id) st) := by
  induction hs generalizing st with
  | nil => rfl
  | cons h hs ih =>
    obtain ⟨ty,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp ty
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp fresh
    simp only [List.map_cons, List.nodup_cons] at nd
    have next : RecordScope s id (put st h c) :=
      ⟨⟨scope.plain.cur,scope.plain.root,scope.plain.subs,scope.plain.structs,
        scope.plain.types⟩,scope.other,scope.hit,scope.layout⟩
    have remain : ∀ x ∈ hs, (put st h c).callables.contains (headerKey x) = false := by
      intro x hx
      have ne : headerKey h ≠ headerKey x :=
        fun e => nd.1 (List.mem_map.mpr ⟨x,hx,e.symm⟩)
      simp only [put, Std.HashMap.contains_insert,tail x hx,beq_eq_false_iff_ne.mpr ne]
      rfl
    rw [List.map_cons,List.forIn_cons,StateT.run_bind,act h c st scope a hc one,List.foldl_cons]
    have wrote : install s ns id st h = put st h c := by rw [install,hc]
    rw [wrote]
    exact ih nd.2 rest _ next ⟨next.plain,a.names⟩ remain

private theorem enabled {α} {p : Prop} [Decidable p] {v : Option α} {x}
    (ok : (if p then v else none) = some x) : p ∧ v = some x := by
  split at ok <;> first | contradiction | exact ⟨by assumption,ok⟩

theorem declare {s id st ns} (scope : RecordScope s id st) (a : Family.Decl.Scope ns st)
    (size : st.units.size = 1) (empty : st.callables = {})
    (items : st.units[0]!.file.items.all (simple s) = true)
    (unique : ((st.units[0]!.file.items.flatMap headers).map headerKey).Nodup)
    (valid : (st.units[0]!.file.items.flatMap headers).all
      (fun h => (read s ns id h).isSome) = true) :
    declareCallables.run st = .ok ((), (st.units[0]!.file.items.flatMap headers).foldl
      (install s ns id) st) := by
  have inputs := List.all_eq_true.mp items
  unfold declareCallables
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons]
  generalize preEq : (fun (item : _root_.Surface.Item) (_ : Returns) => _) = pre
  have skip : ∀ i, simple s i = true → (pre i {}).run st = .ok (.yield {}, st) := by
    intro i ok
    have h := single ok
    rw [← preEq]
    cases i <;> try rfl
    all_goals try contradiction
    obtain ⟨first, second⟩ := ordinary_impl scope h
    rw [StateT.run_bind, first, ok_bind]
    dsimp only
    rw [ite_eq_right (by decide : ¬ false = true), StateT.run_bind, second, ok_bind]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  have cur : ((st.units[0]!.file.items.flatMap headers).foldl (install s ns id) st).cur = 0 := by
    exact (congrArg St.cur (frame s ns id _ st)).trans scope.plain.cur
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, run_root () _ st _ scope.plain.cur cur]
  · rfl
  rw [StateT.run_bind, Check.unit, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_pure, pure_bind, scope.plain.cur, StateT.run_bind, idle _ _ inputs pre skip,
        ok_bind, StateT.run_bind, fn_items scope (fun i hi => single (inputs i hi)), ok_bind, StateT.run_bind]
  generalize stepEq : (fun (_ : CheckedHeader) (_ : PUnit) => _) = step
  have act : ∀ h c cur, RecordScope s id cur → Family.Decl.Scope ns cur → read s ns id h = some c →
      cur.callables.contains (headerKey h) = false →
      (step (checkedHeader h) .unit).run cur = .ok (.yield .unit,put cur h c) := by
    rintro ⟨o,f⟩ c cur sc names good fresh
    unfold read at good
    dsimp only at good
    obtain ⟨base,good⟩ := enabled good
    obtain ⟨mono,own⟩ := Bool.and_eq_true_iff.mp base
    rw [List.isEmpty_iff] at mono
    let mid := {cur with fnDefs := cur.fnDefs.insert (headerKey (o, f)) (f, 0)}
    have sc' : RecordScope s id mid :=
      ⟨⟨sc.plain.cur, sc.plain.root, sc.plain.subs, sc.plain.structs, sc.plain.types⟩,
        sc.other, sc.hit, sc.layout⟩
    have key : (callableKey o f).run cur = .ok (headerKey (o,f),cur) := by
      cases o <;> simp [callableKey,q,Check.unit,sc.plain.cur,sc.plain.root,headerKey] <;> rfl
    have owner : (o.mapM namedType).run mid = .ok (receiver id o.isSome,mid) := by
      cases o with
      | none => rfl
      | some x =>
        have h : x.text = s.state := eq_of_beq own
        have hit : mid.names.get? x.text = some (.def_ id) := by rw [h,sc'.hit]
        simp only [Option.mapM, StateT.run_map, owner_type mid sc'.plain x id hit]
        rfl
    rw [← stepEq]
    dsimp only [checkedHeader]
    simp only [mono, List.isEmpty_nil, ↓reduceIte]
    rw [StateT.run_bind, key, ok_bind, StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only
    rw [fresh]
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify,
      pure_bind]
    split
    · rename_i fair eq
      change formulaResult f.ret = some fair at eq
      rw [eq] at good
      dsimp only at good
      split at good <;> try contradiction
      rename_i allowed
      cases Option.some.inj good
      rw [ite_eq_right allowed]
      simp only [StateT.run_bind,StateT.run_get,pure_bind,sc.plain.cur,put]
      rfl
    · rename_i no
      have nf : formulaResult f.ret = none := by
        cases eq : formulaResult f.ret with
        | none => rfl
        | some fair => exact False.elim (no fair eq)
      rw [nf] at good
      dsimp only at good
      obtain ⟨ts,params,rest⟩ := Option.bind_eq_some_iff.mp good
      obtain ⟨t,ht,kind⟩ := Option.bind_eq_some_iff.mp rest
      have types : Family.Decl.Scope ns mid := ⟨sc'.plain,names.names⟩
      have ret := withColumn types (receiver id o.isSome) ht
      have args := arguments types (receiver id o.isSome) params
      obtain ⟨fs,record⟩ := is_struct sc'
      rw [StateT.run_bind,owner,ok_bind]
      cases self : f.selfParam
      case' some sp =>
        have recv : receiver id o.isSome = some (.def_ id) := by
          cases o with
          | none => simp [self] at own
          | some _ => rfl
        rw [recv] at ret args ⊢
      all_goals
        dsimp only
        erw [StateT.run_bind,args,ok_bind]
        simp only [StateT.run_bind,ret,ok_bind]
        cases k : f.kind <;> simp only [self,k,Option.isSome_none,Option.isSome_some,
          Bool.false_eq_true,↓reduceIte] at kind
        · cases Option.some.inj kind
          rfl
        · split at kind <;> try contradiction
          rename_i state
          cases stateType state
          cases Option.some.inj kind
          erw [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_bind,record,ok_bind]
          simp only [Option.isNone_some,Bool.and_false,Bool.false_eq_true,↓reduceIte]
          rfl
  rw [walk _ step act unique (List.all_eq_true.mp valid) st scope a (by simp [empty])]
  rfl

run_cmd F0029.Induction.audit ``declare
end F0029.Instance.Calls
