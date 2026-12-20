import FamilyBounds

/- Simulate Check.defineTypes by a list of table updates. Unlike the
nullary tags in FragmentDefine, a constructor may have a checked record
payload. The atom type has its final layout already at allocation. -/
namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (run_root)

abbrev Tag := CtorDecl × Nat

def tag (ns : Names) (d : Tag) : Option Check.Ctor :=
  match d.1.payload with
  | .none => some ⟨d.1.name.text,[]⟩
  | .named ds => (layout ns ds).map (⟨d.1.name.text,·⟩)
  | .positional _ => none

def tags (ns : Names) := collect (fun d : Tag => d.1.name.text) (tag ns)

def register (id : Nat) (s : St) (d : Tag) : St :=
  let key := d.1.name.text
  {s with ctors := s.ctors.insert key (s.ctors.getD key [] ++ [(id,d.2)])}

def install (id : Nat) (kind : DefKind) (s : St) : St :=
  {s with types := s.types.modify id fun t => {t with kind}}

def edit (ns : Names) : Item → Option (St → St)
  | .struct r => do
    let id ← ns.lookup r.name.text
    let fields ← recordLayout ns r.fields
    return fun s => install id (.struct fields) (r.fields.foldl noteField s)
  | .type t => do
    if !t.typeParams.isEmpty then none else match t.def_ with
    | .atoms => return id
    | .variant cs =>
      let id ← ns.lookup t.name.text
      let ds := cs.zip (List.range cs.length)
      let result ← tags ns ds
      return fun s => install id (.variant result) (ds.foldl (register id) s)
    | .alias _ => none
  | _ => some id

def Changes (s last : St) : Prop :=
  last = {s with
    types := last.types, ctors := last.ctors, typed := last.typed, tyAt := last.tyAt,
    boundNames := last.boundNames, boundExprs := last.boundExprs}

theorem Changes.scope {s last ns} (h : Changes s last) (a : Scope ns s) : Scope ns last := by
  rw [h]
  exact ⟨⟨a.cur,a.root,a.subs,a.structs,a.types⟩,a.names⟩

theorem Changes.trans {s t u} (h : Changes s t) (h' : Changes t u) : Changes s u := by
  unfold Changes at *
  rw [h',h]

theorem registered (id : Nat) (ds : List Tag) (s : St) :
    Changes s (ds.foldl (register id) s) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact Changes.trans (t := register id s d) rfl (ih _)

theorem noted (ds : List FieldDecl) (s : St) : Changes s (ds.foldl noteField s) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    apply Changes.trans (t := noteField s d) _ (ih _)
    unfold noteField
    split
    · unfold remember noteInt; rfl
    · rfl

theorem edit_ready {i e ns s} (a : BoundReady s) (h : edit ns i = some e) : BoundReady (e s) := by
  cases i <;> try (cases h; exact a)
  · rename_i t
    unfold edit at h
    cases hp : t.typeParams <;> simp [hp] at h
    cases hc : t.def_ <;> simp [hc] at h
    · subst e; exact a
    rename_i cs
    cases hit : ns.lookup t.name.text <;> simp [hit] at h
    rename_i id
    cases parsed : tags ns (cs.zip (List.range cs.length)) <;> simp [parsed] at h
    subst e
    suffices ∀ ds : List Tag, BoundReady (ds.foldl (register id) s) by
      have r := this (cs.zip (List.range cs.length))
      exact ⟨r.cur,r.record,r.mono,r.synth,r.types⟩
    intro ds
    induction ds generalizing s with
    | nil => exact a
    | cons d ds ih => exact ih ⟨a.cur,a.record,a.mono,a.synth,a.types⟩
  · rename_i r
    unfold edit at h
    cases hit : ns.lookup r.name.text <;> simp [hit] at h
    cases parsed : recordLayout ns r.fields <;> simp [parsed] at h
    subst e
    suffices ∀ ds : List FieldDecl, BoundReady (ds.foldl noteField s) by
      have b := this r.fields
      exact ⟨b.cur,b.record,b.mono,b.synth,b.types⟩
    intro ds
    induction ds generalizing s with
    | nil => exact a
    | cons d ds ih => exact ih (note_ready _ d a)

private theorem plain_fields {ns ds fs} (ok : recordLayout ns ds = some fs)
    (step : FieldDecl → PUnit → Check.M (ForInStep PUnit))
    (idle : ∀ x p t args, ∀ y sp,
      step ⟨y,.mk (.path ⟨[x],p⟩ args) t,sp⟩ .unit = pure (.yield .unit))
    (interval : ∀ lo hi t y sp,
      step ⟨y,.mk (.range lo hi true) t,sp⟩ .unit = pure (.yield .unit)) :
    forIn ds PUnit.unit step = pure PUnit.unit := by
  have plain : ∀ d ∈ ds, step d .unit = pure (.yield .unit) := by
    unfold recordLayout collect at ok
    split at ok <;> try contradiction
    rename_i nodup
    clear nodup
    intro d hd
    have one : ∃ f, boundField ns d = some f := by
      cases bad : boundField ns d
      case some f => exact ⟨f,rfl⟩
      induction ds generalizing fs with
      | nil => contradiction
      | cons x xs ih =>
        rw [List.mapM_cons] at ok
        rcases List.mem_cons.mp hd with rfl | ht
        · simp [bad] at ok
        cases hx : boundField ns x <;> simp [hx] at ok
        cases tail : xs.mapM (boundField ns) <;> simp [tail] at ok
        exact ih tail ht
    obtain ⟨f,hf⟩ := one
    obtain ⟨y,ty,sp⟩ := d
    unfold boundField at hf
    dsimp only at hf
    split at hf
    · subst_vars; apply interval
    obtain ⟨t, h, _⟩ := Option.map_eq_some_iff.mp hf
    change column ns ty = some t at h
    unfold column at h
    split at h
    · apply idle
    · apply idle
    · unfold scalar at h
      split at h <;> first | apply idle | contradiction
  clear ok
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.forIn_cons,plain _ (.head _),pure_bind]
    exact ih fun x hx => plain _ (.tail _ hx)

def applyEdits (s : St) (es : List (St → St)) := es.foldl (fun st e => e st) s

private theorem walk {ns : Names} (step : Item → PUnit → Check.M (ForInStep PUnit))
    (act : ∀ i e s, Scope ns s → BoundReady s → edit ns i = some e →
      (step i .unit).run s = .ok (.yield .unit,e s) ∧ Changes s (e s))
    {xs : List Item} {es} (ok : xs.mapM (edit ns) = some es) {s} (a : Scope ns s) (b : BoundReady s) :
    (forIn xs PUnit.unit step).run s = .ok (.unit, applyEdits s es) ∧
      Changes s (applyEdits s es) := by
  induction xs generalizing es s with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    rw [List.mapM_cons] at ok
    cases first : edit ns i <;> simp [first] at ok
    cases more : xs.mapM (edit ns) <;> simp [more] at ok
    subst es
    obtain ⟨run,h⟩ := act _ _ _ a b first
    obtain ⟨tail,done⟩ := ih more (h.scope a) (edit_ready b first)
    rw [List.forIn_cons,StateT.run_bind,run]
    exact ⟨tail,h.trans done⟩

theorem define_types {ns s es} (scope : Scope ns s) (ready : BoundReady s) (size : s.units.size = 1)
    (ok : s.units[0]!.file.items.mapM (edit ns) = some es) :
    Check.defineTypes.run s = .ok ((),applyEdits s es) ∧ Changes s (applyEdits s es) := by
  unfold Check.defineTypes
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons]
  generalize stepEq : (fun (item : Item) (_ : PUnit) => _) = step
  have act : ∀ i e st, Scope ns st → BoundReady st → edit ns i = some e →
      (step i PUnit.unit).run st = .ok (.yield .unit,e st) ∧ Changes st (e st) := by
    intro i e st a b valid
    rw [← stepEq]
    cases i <;> try (cases valid; exact ⟨rfl,rfl⟩)
    · rename_i t
      unfold edit at valid
      cases hp : t.typeParams <;> simp [hp] at valid
      cases hc : t.def_ <;> simp [hc] at valid
      · subst e
        simp only [hp, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc]
        exact ⟨rfl,rfl⟩
      rename_i cs
      cases hit : ns.lookup t.name.text <;> simp [hit] at valid
      rename_i id
      cases parsed : tags ns (cs.zip (List.range cs.length)) <;> simp [parsed] at valid
      subst e
      refine ⟨?_, Changes.trans (registered id _ st) rfl⟩
      simp only [hp, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc,
        Check.q, Check.unit, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
        a.cur, a.root, String.empty_append, a.names, hit, Option.map_some]
      generalize ctorEq : (fun (_ : Tag) (_ : List Check.Ctor) => _) = add
      have addOk : ∀ d b out u, Scope ns u → d.1.name.text ∉ out.map Check.Ctor.name →
          tag ns d = some b → b.name = d.1.name.text ∧ Scope ns (register id u d) ∧
          (add d out).run u = .ok (.yield (out ++ [b]),register id u d) := by
        rintro ⟨d,i⟩ b out u p fresh hb
        have no : (out.any fun c => c.name == d.name.text) ≠ true := by
          simp [List.any_eq_true]
          exact fun c mem e => fresh (List.mem_map.mpr ⟨_,mem,e⟩)
        rw [← ctorEq]
        dsimp only
        rw [ite_eq_right no]
        have root : Scope ns (register id u (d,i)) := Changes.scope (s := u) rfl p
        cases payload : d.payload <;> simp [tag,payload] at hb
        · subst b
          refine ⟨rfl,root,?_⟩
          simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
            p.cur, p.root, String.empty_append]
          rfl
        · obtain ⟨fs,hfs,rfl⟩ := hb
          refine ⟨rfl,root,?_⟩
          rw [StateT.run_bind,fields_run p hfs]
          have pass {α β} (x : α) (k : α → Except Diag β) : (Except.ok x >>= k) = k x := rfl
          rw [pass]
          simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
            p.cur, p.root, String.empty_append]
          rfl
      have run := collect_run (fun d : Tag => d.1.name.text) Check.Ctor.name (tag ns)
        (register id) (Scope ns) add addOk parsed st a
      rw [run]
      rfl
    · rename_i r
      unfold edit at valid
      cases hit : ns.lookup r.name.text <;> simp [hit] at valid
      cases parsed : recordLayout ns r.fields <;> simp [parsed] at valid
      subst e
      refine ⟨?_,Changes.trans (noted r.fields st) rfl⟩
      simp only [Check.q, Check.unit, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
        a.cur, a.root, String.empty_append, a.names, hit, Option.map_some, record_fields a b parsed,
        beq_self_eq_true, ↓reduceIte]
      rw [plain_fields parsed]
      · rfl
      · intros; rfl
      · intros; rfl
  obtain ⟨loop,result⟩ := walk step act ok scope ready
  refine ⟨?_,result⟩
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, run_root () _ s (applyEdits s es)
      scope.cur (result.scope scope).cur]
  · rfl
  · rw [StateT.run_bind, Check.unit, StateT.run_bind, StateT.run_get,
        pure_bind, StateT.run_pure, pure_bind, scope.cur, StateT.run_bind, loop]
    rfl

end F0029.Family.Decl
