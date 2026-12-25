import ProgramRule

/- The producer always emits the transition that the rules read. A source
   check replaces the comparison of the two for each program. -/
namespace B1.V1.Actions.Rules
open Surface F0029 Receiver SetupProof SourceSem

/-! What the loaded frame takes from the file. -/

private theorem res_bind {α β} {x : Res α} {f : α → Res β} {y} :
    (x >>= f) = .ok y ↔ ∃ v, x = .ok v ∧ f v = .ok y := by
  cases x <;> simp [bind,Res.bind]

private theorem opt_ok {α} {w} {x : Option α} {y} (h : opt w x = .ok y) : x = some y := by
  cases x <;> simp_all [opt]

private theorem mapped_nil {α β} {f : α → Res β} {xs ys} (none : xs = []) (h : mapM' f xs = .ok ys) :
    ys = [] := by
  subst none
  cases h
  rfl

theorem framed {g m fr} (h : readFrame g m = .ok fr) :
    ∃ f io im nm, g.files = [f] ∧
      f.ast.items.findSome? (fun
        | .struct s => if s.name.text = io ∧ s.typeParams = [] then some s else none
        | _ => none) = some fr.state ∧
      fr.methods = f.ast.items.foldr (fun it acc => match it with
        | .impl i => if i.ty.text = io ∧ i.traitPath.isNone ∧ i.typeParams = [] then i.items ++ acc else acc
        | _ => acc) [] ∧
      fr.methods.find? (·.name.text = im) = some fr.init ∧
      fr.methods.find? (·.name.text = nm) = some fr.next ∧
      (f.ast.items.filterMap (fun | .const c => some c | _ => none) = [] → fr.consts = []) := by
  unfold readFrame at h
  obtain ⟨⟨unit,items⟩,e,h⟩ := res_bind.mp h
  obtain ⟨_,_,h⟩ := res_bind.mp h
  obtain ⟨model,_,h⟩ := res_bind.mp h
  obtain ⟨_,_,h⟩ := res_bind.mp h
  obtain ⟨consts,hc,h⟩ := res_bind.mp h
  obtain ⟨_,_,h⟩ := res_bind.mp h
  obtain ⟨_,_,h⟩ := res_bind.mp h
  obtain ⟨⟨io,im⟩,_,h⟩ := res_bind.mp h
  obtain ⟨⟨no,nm⟩,_,h⟩ := res_bind.mp h
  dsimp only at h
  split at h
  · contradiction
  obtain ⟨st,hs,h⟩ := res_bind.mp h
  split at h
  · obtain ⟨_,bad,_⟩ := res_bind.mp h; contradiction
  split at h
  · obtain ⟨_,bad,_⟩ := res_bind.mp h; contradiction
  obtain ⟨init,hi,h⟩ := res_bind.mp h
  obtain ⟨next,hn,h⟩ := res_bind.mp h
  have one : ∃ f, g.files = [f] ∧ f.ast.items = items := by
    unfold entryItems at e
    split at e
    · cases e; exact ⟨_,by assumption,rfl⟩
    · contradiction
  obtain ⟨f,files,rfl⟩ := one
  refine ⟨f,io.text,im.text,nm.text,files,?_⟩
  repeat' first
    | split at h
    | obtain ⟨_,_,h⟩ := res_bind.mp h
  all_goals first
    | contradiction
    | cases h; exact ⟨opt_ok hs,rfl,opt_ok hi,opt_ok hn,fun none => mapped_nil none hc⟩

/-! The two passes over functions and methods change nothing else in the layout. -/

private theorem Grows.refl (a) : Grows a a := ⟨_,_,rfl⟩
private theorem Grows.trans {a b c} (x : Grows a b) (y : Grows b c) : Grows a c := by
  obtain ⟨_,_,rfl⟩ := x
  obtain ⟨_,_,rfl⟩ := y
  exact ⟨_,_,rfl⟩

def reached {β} : ForInStep β → β | .done b | .yield b => b

private theorem kept {ε α β} {P : β → Prop} {step : α → β → Except ε (ForInStep β)}
    (one : ∀ a s r, P s → step a s = .ok r → P (reached r)) {xs : List α} {s out}
    (start : P s) (run : forIn xs s step = .ok out) : P out := by
  induction xs generalizing s with
  | nil => cases run; exact start
  | cons a xs ih =>
    rw [List.forIn_cons] at run
    cases eq : step a s with
    | error => rw [eq] at run; contradiction
    | ok r =>
      rw [eq] at run
      have next := one a s r start eq
      cases r with
      | done b => cases run; exact next
      | yield b => exact ih next run

private theorem ok_bind {ε α β} {x : Except ε α} {f : α → Except ε β} {y} :
    (x >>= f) = .ok y ↔ ∃ v, x = .ok v ∧ f v = .ok y := by
  cases x <;> simp [bind,Except.bind]

private theorem need_ok {α} {e} {x : Option α} {y} (h : Machine.need e x = .ok y) : x = some y := by
  cases x with
  | none => cases h
  | some => cases h; rfl

private theorem rounds_grows {l fs out} (run : Pass.rounds l fs = .ok out) : Grows l out.1 := by
  have inner {l fs out} (run : Pass.first l fs = .ok out) : Grows l out.1 := by
    refine kept (P := fun st : Pass.State => Grows l st.1) (fun f st r now eq => ?_) (.refl l) run
    unfold Pass.step at eq
    split at eq <;> cases eq
    · exact now.trans ⟨_,_,rfl⟩
    · exact now
  refine kept (P := fun st : Pass.State => Grows l st.1) (fun f st r now eq => ?_) (.refl l) run
  unfold Pass.iteration at eq
  obtain ⟨v,first,eq⟩ := ok_bind.mp eq
  have more := now.trans (inner first)
  dsimp only at eq
  split at eq
  · cases eq; exact more
  split at eq
  · obtain ⟨_,_,eq⟩ := ok_bind.mp eq; cases eq
  · cases eq; exact more

private theorem methods_grow {fs : List FnItem} {l out} (run : forIn fs l B0.methodStep = .ok out) : Grows l out := by
  refine kept (P := Grows l) (fun f st r now eq => ?_) (.refl l) run
  unfold B0.methodStep at eq
  dsimp only at eq
  repeat' split at eq
  all_goals cases eq; exact now.trans ⟨_,_,rfl⟩

def helper (u : Frame.Input) (f : FnItem) : Bool :=
  f.kind == .action && f.selfParam.isSome &&
    ![u.init.member.text,u.next.member.text].contains f.name.text

private theorem helpers_resolve {u l} {fs : List FnItem} {hs out} (run : forIn fs hs (Methods.extra u l) = .ok out) :
    resolve l (fs.filter (helper u)) hs = some out := by
  induction fs generalizing hs with
  | nil => cases run; rfl
  | cons f fs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,one,run⟩ := ok_bind.mp run
    unfold Methods.extra at one
    dsimp only at one
    split at one
    · next yes =>
      obtain ⟨h,read,one⟩ := ok_bind.mp one
      cases one
      rw [List.filter_cons_of_pos (by exact yes),resolve,need_ok read]
      exact ih run
    · next no =>
      cases one
      rw [List.filter_cons_of_neg (by exact no)]
      exact ih run

theorem remaining_next {u fs l state gen p} (run : Pass.remaining u fs l state gen = .ok p) :
    ∃ l' hs f h, Grows l l' ∧ resolve l' (fs.filter (helper u)) [] = some hs ∧
      fs.find? (·.name.text == u.next.member.text) = some f ∧
      Machine.runBlock l' hs true l'.owner f = some h ∧ h.body = p.next := by
  unfold Pass.remaining at run
  obtain ⟨l',ms,run⟩ := ok_bind.mp run
  dsimp only at run
  obtain ⟨hs,helps,run⟩ := ok_bind.mp run
  obtain ⟨i,_,run⟩ := ok_bind.mp run
  obtain ⟨n,read,run⟩ := ok_bind.mp run
  have read := need_ok read
  obtain ⟨f,found,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨h,body,read⟩ := Option.bind_eq_some_iff.mp read
  refine ⟨l',hs,f,h,methods_grow ms,helpers_resolve helps,found,body,?_⟩
  cases read
  repeat' split at run
  all_goals first
    | cases run; rfl
    | obtain ⟨_,bad,_⟩ := ok_bind.mp run; cases bad

/-! The declarations of a file with one state and no types or constants. -/

section
variable {items : List Item} {u : Frame.Input} {st : StructItem} {i : ImplItem}
  {l : Machine.Layout} {p : Machine.Program}

private theorem inventory (ok : items.all Pass.allowedItem = true) :
    items.filterMap (fun | .type ⟨k,[],.atoms,_⟩ => some k.text | _ => none) = [] ∧
    items.filterMap (fun | .type t => some t.name.text | _ => none) = [] ∧
    items.filterMap (fun | .const a => some a.name.text | _ => none) = [] ∧
    items.filterMap (fun | .struct r => some r.name.text | _ => none) =
      (records items).map (·.name.text) := by
  induction items with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨head,tail⟩ := ok
    obtain ⟨p,r,s,t⟩ := ih tail
    cases a <;> try contradiction
    all_goals first | exact ⟨p,r,s,t⟩ | exact ⟨p,r,s,congrArg (_ :: ·) t⟩

private theorem skips {f : Item → Machine.Layout → Except Machine.Stop (ForInStep Machine.Layout)}
    (ok : ∀ a ∈ items, f a l = .ok (.yield l)) : forIn items l f = .ok l := by
  induction items with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forIn_cons,ok a List.mem_cons_self]
    exact ih (fun x h => ok x (List.mem_cons_of_mem a h))

private theorem stored (fs : List FieldDecl) (all : ∀ a ∈ fs.map make, SetupProof.Direct a.decl.ty a.kind) :
    fs.mapM (fun f => do
      let t ← Machine.need (.column f.name.text) (Machine.storedColumn (seed st) f.ty)
      return (f.name.text,t)) = .ok ((fs.map make).map fun a => (a.key,a.slot)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have head := all (make f) (by simp)
    have ok : Machine.storedColumn (seed st) f.ty = some (make f).slot := by
      change SetupProof.Direct f.ty (make f).kind at head
      unfold Column.slot
      generalize (make f).kind = k at head ⊢
      generalize f.ty = t at head ⊢
      cases head <;> rfl
    rw [List.mapM_cons,ih (fun a m => all a (List.mem_cons_of_mem _ m))]
    simp only [ok]
    rfl

set_option maxHeartbeats 1400000 in
/-- The declaration layout is the state's own, for every file without types and constants. -/
theorem environment (allowed : items.all Pass.allowedItem = true) (one : records items = [st])
    (domains : u.domains = []) (given : u.given = [])
    (direct : ∀ a ∈ columns st, SetupProof.Direct a.decl.ty a.kind)
    (run : Machine.environment u items st = .ok l) : l = base st := by
  obtain ⟨atoms,types,cs,rs⟩ := inventory allowed
  rw [one,List.map_cons,List.map_nil] at rs
  unfold Machine.environment at run
  erw [atoms,types,cs,rs,domains,given] at run
  simp only [Option.map_none,Option.toList_none,List.append_nil,List.map_nil,List.all_nil,
    beq_self_eq_true] at run
  split at run
  · generalize eq : (fun (item : Item) (l : Machine.Layout) => _) = step at run
    have skip : forIn items (seed st) step = .ok (seed st) := by
      apply skips
      intro x m
      have ok := List.all_eq_true.mp allowed x m
      rw [← eq]
      cases x <;> try first | contradiction | rfl
      next r =>
        have same : r ∈ records items := List.mem_filterMap.mpr ⟨_,m,rfl⟩
        rw [one] at same
        rw [List.mem_singleton.mp same]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rfl
    erw [skip] at run
    have read := stored (st := st) st.fields direct
    change (do
      let cols ← st.fields.mapM fun f => do
        let t ← Machine.need (.column f.name.text) (Machine.storedColumn (seed st) f.ty)
        return (f.name.text,t)
      pure {seed st with columns := cols}) = (Except.ok (ε := Machine.Stop) l) at run
    rw [read] at run
    cases run
    rfl
  · obtain ⟨_,bad,_⟩ := ok_bind.mp run
    cases bad

private theorem chosen (items : List Item) (key : String) :
    items.filterMap (fun | .struct r => if r.name.text == key then some r else none | _ => none) =
      (records items).filter (·.name.text == key) := by
  induction items with
  | nil => rfl
  | cons a xs ih =>
    unfold records at ih ⊢
    cases a <;> simp only [List.filterMap_cons,List.filter_cons,ih]
    next s => cases s.name.text == key <;> rfl

set_option maxHeartbeats 1000000 in
/-- What a successful run of the producer passed through, before the methods. -/
theorem cut (one : records items = [st]) (impl : impls items = [i])
    (env : ∀ l, Machine.environment u items st = .ok l → l = base st)
    (run : Machine.resolveInline items u = .ok p) :
    ∃ l state gen, Grows (base st) l ∧ Pass.remaining u i.items l state gen = .ok p ∧
      (i.ty.text = st.name.text ∧ i.typeParams = [] ∧ i.traitPath.isNone = true) := by
  have impl : items.filterMap (fun | .impl i => some i | _ => none) = [i] := impl
  unfold Machine.resolveInline at run
  erw [chosen,one,impl] at run
  by_cases own : (st.name.text == u.init.owner.text) = true
  · simp only [List.filter_cons,own,ite_true,List.filter_nil] at run
    split at run
    · next checks =>
      simp only [Bool.and_eq_true,and_assoc] at checks
      obtain ⟨l,first,run⟩ := ok_bind.mp run
      cases env l first
      obtain ⟨state,_,run⟩ := ok_bind.mp run
      obtain ⟨gen,_,run⟩ := ok_bind.mp run
      change (do
        let p ← Pass.rounds (base st) (globals items)
        let ordered ← Pass.reorder p.1 (globals items)
        Pass.remaining u i.items {p.1 with functions := ordered} state gen) = .ok p at run
      obtain ⟨a,loop,run⟩ := ok_bind.mp run
      obtain ⟨fs,_,run⟩ := ok_bind.mp run
      exact ⟨_,_,_,(rounds_grows loop).trans ⟨fs,_,rfl⟩,run,eq_of_beq checks.2.2.1,
        List.isEmpty_iff.mp checks.2.2.2.2.1,checks.2.2.2.2.2.1⟩
    · obtain ⟨_,bad,_⟩ := ok_bind.mp run
      cases bad
  · simp only [List.filter_cons,own] at run
    cases run
end

/-! The whole path, from the graph to the transition of the core model. -/

section
variable {g : Graph} {m : String} {u : Frame.Input} {fr : SourceSem.Frame} {f : SourceFile}
  {st : StructItem} {p : Machine.Program}

/-- The transition check, and the shape of file for which the producer takes
its inline path. All of it is read from the requested source. -/
def accepted (g : Graph) (m : String) : Bool :=
  match g.files, Frame.selectInput g m, readFrame g m with
  | [f], some u, .ok fr =>
    f.ast.items.all Pass.allowedItem && (records f.ast.items).length == 1 &&
      (impls f.ast.items).length == 1 && u.domains.isEmpty && u.given.isEmpty &&
      u.assumptions.entries.isEmpty && u.init.member.text == fr.init.name.text &&
      u.next.member.text == fr.next.name.text && fr.init.selfParam.isNone && (admit ⟨fr,[]⟩).isSome
  | _,_,_ => false

theorem inline (files : g.files = [f]) (one : records f.ast.items = [st])
    (plain : st.typeParams = []) (allowed : f.ast.items.all Pass.allowedItem = true)
    (domains : u.domains = []) (given : u.given = []) (closed : u.assumptions.entries = []) :
    Machine.resolveInput g m u = Machine.resolveInline f.ast.items u := by
  have noTypes : (f.ast.items.takeWhile fun | .type _ => true | _ => false) = [] := by
    generalize f.ast.items = items at allowed
    cases items with
    | nil => rfl
    | cons a xs =>
      rw [List.all_cons,Bool.and_eq_true] at allowed
      have := allowed.1
      cases a <;> first | rfl | contradiction
  have noFamily : Machine.genericPrefix g 0 f.ast.items = some (none,f.ast.items) := by
    unfold Machine.genericPrefix
    split
    · next eq =>
      rw [eq] at one
      simp [records] at one
      rw [← one.1] at plain
      contradiction
    · rfl
  unfold Machine.resolveInput Machine.resolveSingle
  rw [files]
  simp only [domains,given,closed]
  erw [noTypes]
  simp only [List.length_nil,List.drop_zero,noFamily]
  rfl

private theorem single {α} {xs : List α} (h : (xs.length == 1) = true) : ∃ x, xs = [x] :=
  List.length_eq_one_iff.mp (eq_of_beq h)

private theorem of_impl {items : List Item} {i : ImplItem} (allowed : impls items = [i]) (io : String)
    (own : i.ty.text = io ∧ i.traitPath.isNone = true ∧ i.typeParams = []) :
    items.foldr (fun it acc => match it with
      | .impl i => if i.ty.text = io ∧ i.traitPath.isNone ∧ i.typeParams = [] then i.items ++ acc else acc
      | _ => acc) [] = i.items := by
  have none {items : List Item} (h : impls items = []) : items.foldr (fun it acc => match it with
      | .impl i => if i.ty.text = io ∧ i.traitPath.isNone ∧ i.typeParams = [] then i.items ++ acc else acc
      | _ => acc) [] = [] := by
    induction items with
    | nil => rfl
    | cons a xs ih => cases a <;> first | contradiction | exact ih h
  induction items with
  | nil => contradiction
  | cons a xs ih =>
    cases a <;> try exact ih allowed
    next j =>
      obtain ⟨rfl,rest⟩ := List.cons.inj allowed
      rw [List.foldr_cons,none rest]
      simp only [own,and_self,ite_true,List.append_nil]

private theorem named {fs : List FnItem} {key} {f} (h : fs.find? (·.name.text = key) = some f) :
    fs.find? (·.name.text == f.name.text) = some f := by
  have eq : f.name.text = key := by simpa using List.find?_some h
  rw [eq,← h]
  rfl

/-- The producer's transition is the one that the rules read, in the layout it reached. -/
theorem linked (ok : accepted g m = true) (read : readFrame g m = .ok fr)
    (s : Machine.Source g m) : ∃ l, Grows (base fr.state) l ∧
      compiled l ⟨fr,[]⟩ = some s.plan.next ∧ (admit ⟨fr,[]⟩).isSome = true := by
  obtain ⟨f,io,im,nm,files,state,methods,first,next,_⟩ := framed read
  unfold accepted at ok
  rw [files,s.frame.origin,read] at ok
  simp only [Bool.and_eq_true,and_assoc,List.isEmpty_iff] at ok
  obtain ⟨allowed,one,impl,domains,given,closed,initial,step,free,hit⟩ := ok
  obtain ⟨st,one⟩ := single one
  obtain ⟨i,impl⟩ := single impl
  obtain ⟨it,mem,pick⟩ := List.exists_of_findSome?_eq_some state
  have fact : st = fr.state ∧ st.name.text = io ∧ st.typeParams = [] := by
    split at pick <;> try contradiction
    split at pick <;> try contradiction
    next r both =>
    cases pick
    have same : fr.state ∈ records f.ast.items := List.mem_filterMap.mpr ⟨_,mem,rfl⟩
    rw [one] at same
    cases List.mem_singleton.mp same
    exact ⟨rfl,both⟩
  obtain ⟨rfl,rfl,plain⟩ := fact
  have shape := hit
  obtain ⟨_,shape⟩ := Option.isSome_iff_exists.mp shape
  simp only [admit,bind,Option.bind_eq_some_iff,guard_ok] at shape
  obtain ⟨_,both,_⟩ := shape
  obtain ⟨fields,nd⟩ := Bool.and_eq_true_iff.mp both
  have decl := s.declarations
  rw [inline files one plain allowed domains given closed] at decl
  have run : Machine.resolveInline f.ast.items s.frame.header = .ok s.plan := by
    generalize Machine.resolveInline f.ast.items s.frame.header = x at decl
    cases x <;> cases decl
    rfl
  obtain ⟨l,_,_,grown,run,own⟩ := cut one impl
    (fun l => environment allowed one domains given (directs fields)) run
  obtain ⟨l',hs,n,h,more,helps,found,body,eq⟩ := remaining_next run
  have methods := methods.trans (of_impl impl _ ⟨own.1,own.2.2,own.2.1⟩)
  rw [← methods] at helps found
  rw [eq_of_beq step,named next] at found
  cases found
  have same : fr.methods.filter (helper s.frame.header) = actions ⟨fr,[]⟩ := by
    refine List.filter_congr fun f mem => ?_
    unfold helper
    rw [eq_of_beq initial,eq_of_beq step]
    by_cases start : f.name.text = fr.init.name.text
    · have eq : f = fr.init := by
        have hit := Pass.found (fun f : FnItem => f.name.text) (of_decide_eq_true nd) mem
        rw [start,named first] at hit
        exact (Option.some.inj hit).symm
      have none : f.selfParam.isSome = false := by rw [eq]; simpa using free
      simp [none]
    · simp [start,bne]
      rfl
  rw [same] at helps
  exact ⟨l',grown.trans more,by simp [compiled,helps,body,eq],hit⟩

private theorem bounds {ctx starts} (ts : List TypeExpr) :
    SourceSem.checkBounds ts ≠ some (.ready ctx starts) := by
  induction ts with
  | nil => intro h; cases h
  | cons t ts ih =>
    rcases t with ⟨kind,sp⟩
    cases kind <;> first | exact ih | rw [SourceSem.checkBounds]; split <;> first | exact ih | simp

private theorem assumed {ctx here starts} (rows : List (Scope.RequestOcc × FnItem)) :
    SourceSem.checkAssumptions here rows ≠ some (.ready ctx starts) := by
  induction rows with
  | nil => intro h; cases h
  | cons t ts ih =>
    unfold SourceSem.checkAssumptions
    repeat' split
    all_goals first | exact ih | (intro h; cases h)

theorem loaded {ctx starts} (ok : accepted g m = true) (load : SourceSem.load g m = .ready ctx starts) :
    ∃ fr, readFrame g m = .ok fr ∧ ctx = ⟨fr,[]⟩ := by
  unfold SourceSem.load at load
  cases read : readFrame g m with
  | fault => rw [read] at load; contradiction
  | gap => rw [read] at load; contradiction
  | ok fr =>
    obtain ⟨f,_,_,_,files,_,_,_,_,consts⟩ := framed read
    unfold accepted at ok
    rw [files,read] at ok
    have allowed : f.ast.items.all Pass.allowedItem = true := by
      split at ok <;> try contradiction
      next eq _ _ =>
      cases eq
      simp only [Bool.and_eq_true,and_assoc] at ok
      exact ok.1
    have none : f.ast.items.filterMap (fun | .const c => some c | _ => none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro a mem
      have := List.all_eq_true.mp allowed a mem
      cases a <;> first | rfl | contradiction
    have empty : SourceSem.evalConsts fr [] (SourceSem.constOrder fr.consts) = .inr ⟨fr,[]⟩ := by
      rw [consts none]; rfl
    rw [read] at load
    simp only [empty] at load
    refine ⟨fr,rfl,?_⟩
    split at load
    · next l stop =>
      cases load
      simp only [Option.orElse_eq_or,Option.or_eq_some_iff] at stop
      rcases stop with (bad | ⟨_,bad⟩) | ⟨_,bad⟩
      · exact absurd bad (bounds _)
      · rw [consts none] at bad; cases bad
      · exact absurd bad (assumed _)
    · repeat' split at load
      all_goals first | contradiction | exact (SourceSem.Loaded.ready.inj load).1.symm

/-- For every accepted source, every core model that the producer issues has
the source transition in every state of the declared types. -/
theorem emitted {ctx starts} (ok : accepted g m = true)
    (load : SourceSem.load g m = .ready ctx starts) (c : Machine.Checked g m)
    (σ : State (columns ctx.frame.state)) (same : Receiver.Matches σ) :
    Agrees (columns ctx.frame.state) ctx
      (SourceSem.step ctx (record ctx.frame.state.name.text σ))
      (c.model.evA (Pipeline.Model.env (value σ)) c.model.next) := by
  obtain ⟨fr,read,rfl⟩ := loaded ok load
  obtain ⟨l,grown,eq,hit⟩ := linked ok read c.source
  obtain ⟨step,read,all⟩ := translated grown hit
  cases Option.some.inj (read.symm.trans eq)
  rw [c.successors]
  exact all σ same _

theorem translates {ctx starts} (ok : accepted g m = true)
    (load : SourceSem.load g m = .ready ctx starts) {c} (made : Machine.produce g m = some c) :
    Translates g m := ⟨ctx,starts,load,c,made,emitted ok load c⟩
end

#print axioms linked
#print axioms emitted
#print axioms translates
end B1.V1.Actions.Rules
