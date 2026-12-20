import FamilyDefine
import Frame

/- Effect of the abstract carrier on production declaration identities.
The pending atom binding is consumed exactly once. Type indices count
declarations, while the atom loop only writes the label table. -/
namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (run_root)

abbrev Given := List (String × ModelEntry)

def binding (d : Frame.Domain) (pending : Bool) : Given :=
  if pending then [(d.name.text,d.entry)] else []

abbrev Index := Names × Bool

def add (ns : Names) (x : String) : Option Names :=
  if builtinTypes.contains x || (ns.lookup x).isSome then none else some ((x,ns.length)::ns)

def index (carrier : String) (acc : Index) : Item → Option Index
  | .struct r => do
    if !r.typeParams.isEmpty then none else return (← add acc.1 r.name.text, acc.2)
  | .type t => do
    if !t.typeParams.isEmpty then none else
      match t.def_ with
      | .alias _ => none
      | .variant _ => return (← add acc.1 t.name.text, acc.2)
      | .atoms => do
        if acc.2 && t.name.text == carrier then return (← add acc.1 t.name.text,false)
        else none
  | _ => some acc

def allocate (s : St) (x : String) (kind : DefKind) : St :=
  {s with
    types := s.types.push ⟨x,kind⟩, typeUnits := s.typeUnits.push 0,
    names := s.names.insert x (.def_ s.types.size)}

abbrev Atoms := Std.HashMap String (List (Nat × Nat))

def pushAtom (id : Nat) (m : Atoms) (p : Ident × Nat) : Atoms :=
  m.insert p.1.text (m.getD p.1.text [] ++ [(id,p.2)])

def allocateAtoms (s : St) (x : String) (xs : List Ident) : St :=
  {allocate s x (.atoms (xs.map Ident.text)) with
    atoms := (xs.zip (List.range xs.length)).foldl (pushAtom s.types.size) s.atoms}

def reserve (xs : List Ident) (s : St) : Item → St
  | .struct r => allocate s r.name.text (.struct [])
  | .type t => match t.def_ with
    | .atoms => allocateAtoms s t.name.text xs
    | _ => allocate s t.name.text (.variant [])
  | _ => s

theorem atom_loop (id : Nat) (ps : List (Ident × Nat))
    (step : Ident × Nat → PUnit → Check.M (ForInStep PUnit))
    (act : ∀ p st, (step p .unit).run st =
      .ok (.yield .unit,{st with atoms := pushAtom id st.atoms p})) (s : St) :
    (forIn ps PUnit.unit step).run s =
      .ok (.unit,{s with atoms := ps.foldl (pushAtom id) s.atoms}) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forIn_cons, StateT.run_bind, act]
    exact ih _

structure Allocated (ns : Names) (s : St) : Prop extends Scope ns s where
  size : s.types.size = ns.length

theorem extend {ns next s x} (a : Allocated ns s) (ok : add ns x = some next)
    (kind : DefKind) :
    builtinTypes.contains x = false ∧ s.names.contains x = false ∧
    Allocated next (allocate s x kind) := by
  unfold add at ok
  split at ok <;> try contradiction
  rename_i h
  simp at h
  cases ok
  refine ⟨by simpa using h.1, ?_, ⟨⟨⟨a.cur,a.root,a.subs,a.structs,a.types⟩,?_⟩,?_⟩⟩
  · rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,a.names]
    simp
    rintro _ b mem rfl
    exact h.2 b mem
  · intro y
    simp only [allocate, Std.HashMap.get?_insert, List.lookup, a.size, a.names]
    rw [BEq.comm]
    cases y == x <;> rfl
  · simp [allocate,a.size]

private theorem pass {α β : Type} {x : α} {k : α → Except Diag β} :
    (pure x >>= k) = k x := rfl

theorem ordinary {ns next s} (a : Allocated ns s) (x : Ident)
    (ok : add ns x.text = some next) (kind : DefKind) (given : Given) :
    (do
      let id ← pushType ⟨← q x.text,kind⟩
      declareTypeName x (.def_ id)
      pure (.yield given) : Check.M (ForInStep Given)).run s =
      .ok (.yield given,allocate s x.text kind) ∧ Allocated next (allocate s x.text kind) := by
  obtain ⟨free,absent,ext⟩ := extend a ok kind
  refine ⟨?_,ext⟩
  simp only [q, Check.unit, pushType, declareTypeName, free, a.cur, a.root,
    Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_modify,
    StateT.run_pure, String.empty_append, absent, pass, allocate]
  rfl

private abbrev Step := Item → Given → Check.M (ForInStep Given)

private theorem reserve_loop (d : Frame.Domain) (step : Step)
    (act : ∀ i ns pending s out b, Allocated ns s →
      index d.name.text (ns,pending) i = some (out,b) →
      (step i (binding d pending)).run s = .ok (.yield (binding d b), reserve d.labels s i) ∧
      Allocated out (reserve d.labels s i))
    {xs : List Item} {ns pending next s} (a : Allocated ns s)
    (ok : xs.foldlM (index d.name.text) (ns,pending) = some next) :
    (forIn xs (binding d pending) step).run s =
      .ok (binding d next.2,xs.foldl (reserve d.labels) s) ∧
    Allocated next.1 (xs.foldl (reserve d.labels) s) := by
  induction xs generalizing ns pending s with
  | nil => cases ok; exact ⟨rfl,a⟩
  | cons i xs ih =>
    rw [List.foldlM_cons] at ok
    cases e : index d.name.text (ns,pending) i with
    | none => simp [e] at ok
    | some p =>
      obtain ⟨out,b⟩ := p
      rw [e] at ok
      obtain ⟨run,h⟩ := act _ _ _ _ _ _ a e
      rw [List.forIn_cons,StateT.run_bind,run]
      exact ih h ok

theorem declare_types {s : St} (a : Allocated [] s) (size : s.units.size = 1)
    (h : Frame.Header) (one : h.more = []) (entries : s.model.entries = h.entries)
    {ns : Names} (ok : s.units[0]!.file.items.foldlM (index h.carrier.text) ([],true) =
      some (ns,false)) :
    let last := s.units[0]!.file.items.foldl (reserve h.labels) s
    declareTypes.run s = .ok ((),last) ∧ Allocated ns last := by
  let d : Frame.Domain := ⟨h.carrier,h.labels,h.atomSpan⟩
  unfold declareTypes
  rw [StateT.run_bind, StateT.run_get, pass]
  dsimp only
  rw [entries]
  generalize entryEq : (fun (e : ModelEntry) (g : Given) => _) = read
  have collected : forIn h.entries ([] : Given) read = pure (binding d true) := by
    rw [← entryEq,Frame.Header.entries,one]
    cases h.tail <;> rfl
  rw [collected,StateT.run_bind,StateT.run_pure,pass,StateT.run_bind,StateT.run_get,pass]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl,List.forIn_cons]
  generalize stepEq : (fun (i : Item) (g : Given) => _) = step
  have act : ∀ i ns pending st out b, Allocated ns st →
      index d.name.text (ns,pending) i = some (out,b) →
      (step i (binding d pending)).run st = .ok (.yield (binding d b), reserve d.labels st i) ∧
      Allocated out (reserve d.labels st i) := by
    intro i ns pending st out b scope valid
    rw [← stepEq]
    cases i <;> try (cases valid; exact ⟨rfl,scope⟩)
    · rename_i t
      cases hp : t.typeParams <;> simp [index,hp] at valid
      cases hc : t.def_ <;> simp [hc] at valid
      · obtain ⟨⟨rfl,name⟩,valid⟩ := valid
        cases extra : add ns t.name.text <;> simp [extra] at valid
        obtain ⟨rfl,rfl⟩ := valid
        obtain ⟨free,absent,ext⟩ := extend scope extra (.atoms (d.labels.map Ident.text))
        simp only [reserve,hc]
        refine ⟨?_,⟨⟨⟨ext.cur,ext.root,ext.subs,ext.structs,ext.types⟩,ext.names⟩,ext.size⟩⟩
        simp only [hp,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,
          binding, Frame.Domain.entry,List.lookup,← name,beq_self_eq_true,List.filter_cons,
          bne_self_eq_false,List.filter_nil,scope.cur,StateT.run_bind,StateT.run_get,
          StateT.run_pure,pass, q, Check.unit, pushType, declareTypeName, scope.root,
          StateT.run_modify,String.empty_append,free,absent,allocateAtoms,allocate]
        rw [atom_loop st.types.size]
        · rfl
        · rintro ⟨_,_⟩ _
          rfl
      · cases extra : add ns t.name.text <;> simp [extra] at valid
        obtain ⟨rfl,rfl⟩ := valid
        simp only [hp,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,hc,reserve]
        exact ordinary scope _ extra (.variant []) _
    · rename_i r
      cases hp : r.typeParams <;> simp [index,hp] at valid
      cases extra : add ns r.name.text <;> simp [extra] at valid
      obtain ⟨rfl,rfl⟩ := valid
      simp only [hp,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,reserve]
      exact ordinary scope _ extra (.struct []) _
  obtain ⟨loop,result⟩ := reserve_loop d step act a ok
  refine ⟨?_,result⟩
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, run_root [] _ s
    (s.units[0]!.file.items.foldl (reserve h.labels) s) a.cur result.cur]
  · rfl
  · rw [StateT.run_bind,Check.unit,StateT.run_bind,StateT.run_get,pass,
      StateT.run_pure,pass,a.cur,StateT.run_bind,loop]
    rfl

theorem reserve_frame (s : St) (xs : List Item) (labels : List Ident) :
    let last := xs.foldl (reserve labels) s
    last = {s with
      types := last.types, typeUnits := last.typeUnits, names := last.names, atoms := last.atoms} := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons]
    specialize ih (reserve labels s i)
    cases i <;> try exact ih
    rename_i t
    cases e : t.def_ <;> simp only [reserve,e] at ih ⊢ <;> exact ih

theorem no_constants {s : St} (size : s.units.size = 1)
    (h : Frame.Header) (one : h.more = []) (entries : s.model.entries = h.entries)
    (cur : s.cur = 0) (empty : Check.constItems s.units[0]!.file = []) :
    (Check.declareConsts false).run s = .ok ((),s) := by
  unfold Check.declareConsts
  rw [StateT.run_bind, StateT.run_get, pass]
  dsimp only
  rw [entries]
  generalize entryEq : (fun (e : ModelEntry) (g : List (String × Expr)) => _) = read
  have skip : forIn h.entries ([] : List (String × Expr)) read = pure [] := by
    rw [← entryEq,Frame.Header.entries,one]
    cases h.tail <;> rfl
  rw [skip, StateT.run_bind, StateT.run_pure, pass]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons]
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, run_root #[] _ s s cur cur]
  · simp only [Bind.bind, Except.bind, StateT.bind, StateT.run, StateT.pure,
      pure, Except.pure, List.forIn_nil, Array.empty_append, Array.mapM_empty]
    rfl
  · rw [StateT.run_bind, Check.unit, StateT.run_bind, StateT.run_get,
      pass, StateT.run_pure, pass, cur, empty]
    rfl

end F0029.Family.Decl
