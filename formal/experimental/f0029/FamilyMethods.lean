import FamilyTypes

/- Extend FragmentCallables to signatures with extra arguments such as
the actor chosen by an action. Reuse the production fragment's extraction
and result-type proofs. The temporary receiver does not escape. -/
namespace F0029.Family.Decl.Methods
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment
  (Schema Header headers headerKey CheckedHeader checkedHeader receiver RecordScope
   SimpleItem ordinary resultSort formulaResult signature_ty owner_type fn_items run_root)

def simple (s : Schema) : Item → Bool
  | .trait _ | .interface _ | .use _ | .const _ | .spec _ => false
  | .impl i => i.ty.text == s.state && i.typeParams.isEmpty && i.traitPath.isNone &&
      i.traitArgs.isEmpty && i.tyArgs.isEmpty && i.bounds.isEmpty
  | .struct r => r.derived.isEmpty
  | _ => true

theorem simple_item {s i} (h : simple s i = true) : SimpleItem s i ∧ Pipeline.Surface.Tr.Fragment.ordinary i := by
  cases i <;> simp [simple, SimpleItem, Pipeline.Surface.Tr.Fragment.ordinary] at * <;> simp_all [and_assoc]

def param (ns : Names) : Param → Option Ty
  | .mk _ te _ => column ns te

def valid (s : Schema) (ns : Names) (h : Header) : Bool :=
  h.2.typeParams.isEmpty &&
  (match h.1 with
   | some o => o.text == s.state
   | none => h.2.selfParam.isNone) &&
  decide (s.resolve h.1.isSome h.2.ret = some (resultSort h.2)) &&
  (h.2.params.mapM (param ns)).isSome

def parameterTypes (ns : Names) (id : Nat) (f : FnItem) : List Ty :=
  (if f.selfParam.isSome then [Ty.def_ id] else []) ++
    (f.params.mapM (param ns)).getD []

def callable (ns : Names) (id : Nat) (f : FnItem) : Callable :=
  match f.kind with
  | .fn => .fn (parameterTypes ns id f) .bool
  | .action => .action (parameterTypes ns id f) (.def_ id)

def install (ns : Names) (id : Nat) (st : St) (h : Header) : St :=
  { st with
    fnDefs := st.fnDefs.insert (headerKey h) (h.2, 0)
    callables := st.callables.insert (headerKey h) (callable ns id h.2) }

private theorem with_type {st : St} {o : Option Check.Ty} {te t}
    (run : (Check.ty te).run {st with selfTy? := o} = .ok (t, {st with selfTy? := o})) :
    (withSelfTy o (Check.ty te)).run st = .ok (t, st) := by
  let inner := {st with selfTy? := o}
  have caught (k : Check.Diag → Check.M Check.Ty) :
      (tryCatch (Check.ty te) k).run inner = pure (t, inner) := by
    change tryCatch ((Check.ty te).run inner) (fun d => (k d).run inner) = _
    rw [run]
    rfl
  simp only [withSelfTy, StateT.run_bind, StateT.run_get, StateT.run_modify,
    StateT.run_pure, pure_bind]
  rw [caught]
  rfl

theorem arguments {ns st} (a : Scope ns st) (o : Option Ty) (ps : List Param) (ts : List Ty)
    (ok : ps.mapM (param ns) = some ts) (out : List Ty) :
    (forIn ps out (fun (.mk _ pt _) types => do
      return .yield (types ++ [← withSelfTy o (ty pt)]) :
      Param → List Ty → Check.M (ForInStep (List Ty)))).run st = .ok (out ++ ts,st) := by
  induction ps generalizing ts out with
  | nil => cases ok; simp; rfl
  | cons p ps ih =>
    rw [List.mapM_cons] at ok
    cases h : param ns p <;> simp [h] at ok
    rename_i t
    cases tail : ps.mapM (param ns) <;> simp [tail] at ok
    subst ts
    have inner : Scope ns {st with selfTy? := o} :=
      ⟨⟨a.cur,a.root,a.subs,a.structs,a.types⟩,a.names⟩
    cases p
    have arg := with_type (st := st) (o := o) (column_run inner h)
    rw [List.forIn_cons, StateT.run_bind]
    dsimp only
    rw [StateT.run_bind, arg]
    have more := ih _ tail (out ++ [t])
    rw [List.append_assoc,List.singleton_append] at more
    exact more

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

private abbrev Returns := Std.HashMap (String × String) _root_.Surface.TypeExpr

private theorem idle {s : Schema} (st : St) (xs : List _root_.Surface.Item)
    (simple : ∀ i ∈ xs, SimpleItem s i ∧ Pipeline.Surface.Tr.Fragment.ordinary i)
    (step : _root_.Surface.Item → Returns → Check.M (ForInStep Returns))
    (act : ∀ i, SimpleItem s i ∧ Pipeline.Surface.Tr.Fragment.ordinary i → (step i {}).run st = .ok (.yield {}, st)) :
    (forIn xs ({} : Returns) step).run st = .ok ({}, st) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forIn_cons, StateT.run_bind, act _ (simple i (.head _))]
    exact ih (List.forall_mem_cons.mp simple).2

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

theorem frame (ns : Names) (id : Nat) (hs : List Header) (st : St) :
    let last := hs.foldl (install ns id) st
    last = {st with fnDefs := last.fnDefs, callables := last.callables} := by
  induction hs generalizing st with
  | nil => rfl
  | cons h hs ih => exact ih (install ns id st h)

private theorem walk {s id ns} (hs : List Header)
    (step : CheckedHeader → PUnit → Check.M (ForInStep PUnit))
    (act : ∀ (h : Header) st, RecordScope s id st → Scope ns st → valid s ns h = true → st.callables.contains (headerKey h) = false →
      (step (checkedHeader h) .unit).run st = .ok (.yield .unit, install ns id st h))
    (nd : (hs.map headerKey).Nodup) (typed : ∀ h ∈ hs, valid s ns h = true)
    (st : St) (scope : RecordScope s id st)
    (a : Scope ns st) (fresh : ∀ h ∈ hs, st.callables.contains (headerKey h) = false) :
    (forIn (hs.map checkedHeader) PUnit.unit step).run st = .ok (.unit, hs.foldl (install ns id) st) := by
  induction hs generalizing st with
  | nil => rfl
  | cons h hs ih =>
    obtain ⟨ty, rest⟩ := List.forall_mem_cons.mp typed
    obtain ⟨one, tail⟩ := List.forall_mem_cons.mp fresh
    simp only [List.map_cons, List.nodup_cons] at nd
    have next : RecordScope s id (install ns id st h) :=
      ⟨⟨scope.plain.cur, scope.plain.root, scope.plain.subs, scope.plain.structs,
        scope.plain.types⟩, scope.other, scope.hit, scope.layout⟩
    have remain : ∀ a ∈ hs, (install ns id st h).callables.contains (headerKey a) = false := by
      intro a ha
      have ne : headerKey h ≠ headerKey a :=
        fun e => nd.1 (List.mem_map.mpr ⟨a, ha, e.symm⟩)
      simp only [install, Std.HashMap.contains_insert, tail a ha, beq_eq_false_iff_ne.mpr ne]
      rfl
    rw [List.map_cons, List.forIn_cons, StateT.run_bind, act h st scope a ty one]
    exact ih nd.2 rest _ next ⟨next.plain,a.names⟩ remain

theorem declare {s id st ns} (scope : RecordScope s id st) (a : Scope ns st)
    (size : st.units.size = 1) (empty : st.callables = {})
    (items : st.units[0]!.file.items.all (simple s) = true)
    (unique : ((st.units[0]!.file.items.flatMap headers).map headerKey).Nodup)
    (typed : (st.units[0]!.file.items.flatMap headers).all (valid s ns) = true) :
    declareCallables.run st = .ok ((), (st.units[0]!.file.items.flatMap headers).foldl
      (install ns id) st) := by
  have inputs := fun i hi => simple_item (List.all_eq_true.mp items i hi)
  unfold declareCallables
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons]
  generalize preEq : (fun (item : _root_.Surface.Item) (_ : Returns) => _) = pre
  have skip : ∀ i, SimpleItem s i ∧ Pipeline.Surface.Tr.Fragment.ordinary i → (pre i {}).run st = .ok (.yield {}, st) := by
    rintro i ⟨h, ok⟩
    rw [← preEq]
    cases i <;> try rfl
    all_goals try contradiction
    obtain ⟨first, second⟩ := ordinary_impl scope h
    rw [StateT.run_bind, first, ok_bind]
    dsimp only
    rw [ite_eq_right (by decide : ¬ false = true), StateT.run_bind, second, ok_bind]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  have cur : ((st.units[0]!.file.items.flatMap headers).foldl (install ns id) st).cur = 0 := by
    exact (congrArg St.cur (frame ns id _ st)).trans scope.plain.cur
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, run_root () _ st _ scope.plain.cur cur]
  · rfl
  rw [StateT.run_bind, Check.unit, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_pure, pure_bind, scope.plain.cur, StateT.run_bind, idle (s := s) _ _ inputs pre skip,
        ok_bind, StateT.run_bind, fn_items scope (fun i hi => (inputs i hi).1), ok_bind, StateT.run_bind]
  generalize stepEq : (fun (_ : CheckedHeader) (_ : PUnit) => _) = step
  have act : ∀ (h : Header) cur, RecordScope s id cur → Scope ns cur →
      valid s ns h = true → cur.callables.contains (headerKey h) = false →
      (step (checkedHeader h) .unit).run cur = .ok (.yield .unit, install ns id cur h) := by
    rintro ⟨o,f⟩ cur sc names good fresh
    simp only [valid,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,Option.isSome_iff_exists] at good
    obtain ⟨⟨⟨mono,own⟩,result⟩,ts,params⟩ := good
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
    obtain ⟨no,ret⟩ := signature_ty sc' (f.kind == .action) result
    rw [← stepEq]
    dsimp only [checkedHeader]
    simp only [mono, List.isEmpty_nil, ↓reduceIte]
    rw [StateT.run_bind, key, ok_bind, StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only
    rw [fresh]
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify,
      pure_bind]
    split
    · rename_i fair e
      change formulaResult f.ret = some fair at e
      rw [no] at e
      contradiction
    rw [StateT.run_bind, owner, ok_bind]
    obtain ⟨fs,record⟩ := is_struct sc'
    have args := arguments (st := mid) (ns := ns) ⟨sc'.plain,names.names⟩
      (receiver id o.isSome) _ _ params
    dsimp only at ret ⊢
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
      cases k : f.kind <;> simp only [install,callable,parameterTypes,k,self,params] <;> try rfl
      erw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, record, ok_bind]
      simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rfl
  have loop := walk _ step act unique (List.all_eq_true.mp typed) st scope a (by simp [empty])
  rw [loop]
  rfl

theorem outside (ns : Names) (id : Nat) (hs : List Header) (st : St) (x : String)
    (fresh : x ∉ hs.map headerKey) :
    let last := hs.foldl (install ns id) st
    last.callables.get? x = st.callables.get? x ∧ last.fnDefs.get? x = st.fnDefs.get? x := by
  induction hs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons h hs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at fresh
    obtain ⟨a, b⟩ := ih (install ns id st h) fresh.2
    exact ⟨a.trans (by simp [install, Std.HashMap.getElem?_insert, Ne.symm fresh.1]),
      b.trans (by simp [install, Std.HashMap.getElem?_insert, Ne.symm fresh.1])⟩

theorem lookup (ns : Names) (id : Nat) (hs : List Header) (st : St) (nd : (hs.map headerKey).Nodup)
    (h : Header) (mem : h ∈ hs) :
    let last := hs.foldl (install ns id) st
    last.callables.get? (headerKey h) = some (callable ns id h.2) ∧
      last.fnDefs.get? (headerKey h) = some (h.2, 0) := by
  induction hs generalizing st with
  | nil => contradiction
  | cons a hs ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨x, y⟩ := outside ns id hs (install ns id st h) _ nd.1
      exact ⟨x.trans (by simp [install]), y.trans (by simp [install])⟩
    exact ih _ nd.2 tail

run_cmd F0029.Induction.audit ``declare
run_cmd F0029.Induction.audit ``lookup

end F0029.Family.Decl.Methods
