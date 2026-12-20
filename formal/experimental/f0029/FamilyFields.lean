import Pipeline.Surface.Tr.FragmentFields

/- The direct family models use one root unit. Reflect just the declaration
lookups in a list. No reduction of a string hash or of an entire checker
state is needed to use the equations below. -/
namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (PlainScope)

abbrev Names := List (String × Nat)

structure Scope (ns : Names) (s : St) : Prop extends PlainScope s where
  names : ∀ x, s.names.get? x = (ns.lookup x).map TypeName.def_

def scalar (ns : Names) : TypeExpr → Option Ty
  | .mk (.path ⟨[x],_⟩ []) _ => do
    if x.text = "Bool" then return .bool
    if x.text = "Int" then return .int
    if x.text != "Self" && !builtinTypes.contains x.text &&
        !Pipeline.Surface.Tr.Fragment.fixedWidth x.text then
      (ns.lookup x.text).map Ty.def_
    else none
  | _ => none

-- FragmentFields.named_type uses the full depth. Collection arguments
-- run one step deeper, so keep the remaining depth explicit.
theorem named (s : St) (x : Ident) (id d : Nat)
    (hit : s.names.get? x.text = some (.def_ id)) :
    (typeNamedAt (d + 1) x.text x).run s = .ok (.def_ id, s) := by
  rw [typeNamedAt]
  dsimp only
  erw [Std.Legacy.Range.forIn_eq_forIn_range']
  have steps : ([:checkDepth] : Std.Legacy.Range).size = 99999 + 1 := by decide
  rw [steps, List.range'_succ, List.forIn_cons]
  simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure,
    pure_bind, hit, List.foldl_nil, List.contains_nil, Bool.not_false, ↓reduceIte]
  rw [List.filter_eq_self.mpr (by simp)]
  rfl

theorem scalar_run {s ns te t} (a : Scope ns s) (d : Nat)
    (ok : scalar ns te = some t) : (tyAt (d+3) te).run s = .ok (t,s) := by
  unfold scalar at ok
  split at ok <;> try contradiction
  rename_i x p sp
  rw [tyAt]
  dsimp only
  by_cases b : x.text = "Bool"
  · simp [b] at ok
    simp [scopedPath, scopedPath.go, List.head!, StateT.run_bind, a.cur, a.root, a.subs,
      a.structs, a.types, b, bvType?, ← ok]
    rfl
  by_cases i : x.text = "Int"
  · simp [i] at ok
    simp [scopedPath, scopedPath.go, List.head!, StateT.run_bind, a.cur, a.root, a.subs,
      a.structs, a.types, i, bvType?, ← ok]
    rfl
  simp only [b, i, ↓reduceIte] at ok
  split at ok <;> try contradiction
  rename_i legal
  simp at legal
  obtain ⟨id, eq, rfl⟩ := Option.map_eq_some_iff.mp ok
  have lookup : s.names.get? x.text = some (.def_ id) := by rw [a.names,eq]; rfl
  have decl : x.text ∈ s.names := by
    rw [Std.HashMap.get?_eq_getElem?] at lookup
    exact (Std.HashMap.getElem?_eq_some_iff.mp lookup).1
  have getName : (namedTypeAt (d+2) x).run s = .ok (.def_ id,s) := by
    rw [namedTypeAt]
    simp [q, Check.unit, StateT.run_bind, a.cur, a.root]
    exact named s x id d lookup
  have bv := Pipeline.Surface.Tr.Fragment.no_bv _ legal.2
  simp [scopedPath, scopedPath.go, List.head!, StateT.run_bind, a.cur, a.root, a.subs,
    a.structs, a.types, legal.1.1, bv, decl]
  have h := legal.1.2
  split <;> simp_all [builtinTypes]

def column (ns : Names) : TypeExpr → Option Ty
  | .mk (.path ⟨[⟨"Set",_⟩],_⟩ [v]) _ => Ty.set <$> scalar ns v
  | .mk (.path ⟨[⟨"Map",_⟩],_⟩ [k,v]) _ => do return .map (← scalar ns k) (← scalar ns v)
  | other => scalar ns other

theorem column_run {ns s te t} (a : Scope ns s) (ok : column ns te = some t) :
    (Check.ty te).run s = .ok (t,s) := by
  unfold column at ok
  split at ok
  · obtain ⟨tv, hv, rfl⟩ := Option.map_eq_some_iff.mp ok
    unfold Check.ty
    rw [show checkDepth = 99999 + 1 from rfl, tyAt]
    dsimp only
    have vr := scalar_run a 99996 hv
    simp [scopedPath, scopedPath.go, List.head!, bvType?, StateT.run_bind, a.cur, a.root,
      a.structs, a.types, vr]
    rfl
  · simp [Option.bind_eq_some_iff] at ok
    obtain ⟨tk, hk, tv, hv, rfl⟩ := ok
    unfold Check.ty
    rw [show checkDepth = 99999 + 1 from rfl, tyAt]
    dsimp only
    have kr := scalar_run a 99996 hk
    have vr := scalar_run a 99996 hv
    simp [scopedPath, scopedPath.go, List.head!, bvType?, StateT.run_bind, a.cur, a.root,
      a.structs, a.types, kr]
    simp only [Bind.bind, Except.bind, vr]
    rfl
  · exact scalar_run a 99997 ok

-- The two production loops reject repeated names, append in source order
-- and may update a separate table (the constructor index).
def collect {α β : Type} (name : α → String) (parse : α → Option β)
    (xs : List α) : Option (List β) :=
  if (xs.map name).Nodup then xs.mapM parse else none

theorem collect_run {α β : Type} (name : α → String) (label : β → String)
    (parse : α → Option β) (put : St → α → St) (P : St → Prop)
    (step : α → List β → Check.M (ForInStep (List β)))
    (act : ∀ x b out s, P s → name x ∉ out.map label → parse x = some b →
      label b = name x ∧ P (put s x) ∧
      (step x out).run s = .ok (.yield (out ++ [b]),put s x))
    {xs ys} (ok : collect name parse xs = some ys) (s : St) (h : P s) :
    (forIn xs [] step).run s = .ok (ys,xs.foldl put s) := by
  unfold collect at ok
  split at ok <;> try contradiction
  rename_i nd
  suffices ∀ out : List β, (∀ x ∈ xs, name x ∉ out.map label) →
      (forIn xs out step).run s = .ok (out ++ ys,xs.foldl put s) from this [] (by simp)
  induction xs generalizing s ys with
  | nil => cases ok; intro out _; simp; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases px : parse x <;> simp [px] at ok
    rename_i b
    cases tail : xs.mapM parse <;> simp [tail] at ok
    subst ys
    intro out fresh
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp fresh
    obtain ⟨hx,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨eq,h',run⟩ := act x b out s h head px
    rw [List.forIn_cons,StateT.run_bind,run]
    have next : (∀ y ∈ xs, name y ∉ (out ++ [b]).map label) := by
      intro y hy
      have ne : name y ≠ name x := fun e => hx (List.mem_map.mpr ⟨_,hy,e⟩)
      simp [eq,ne,rest y hy]
    have more := ih _ h' nd tail _ next
    rw [List.append_assoc,List.singleton_append] at more
    exact more

def field (ns : Names) (d : FieldDecl) : Option Check.Field :=
  (column ns d.ty).map (⟨d.name.text,·⟩)

def layout (ns : Names) := collect (fun d => d.name.text) (field ns)

theorem fields_run {s ns ds fs} (a : Scope ns s) (ok : layout ns ds = some fs) :
    (Check.fields ds).run s = .ok (fs,s) := by
  unfold Check.fields
  rw [StateT.run_bind]
  generalize stepEq : (fun (d : FieldDecl) (out : List Check.Field) => _) = step
  have act : ∀ d f out s, Scope ns s → d.name.text ∉ out.map Check.Field.name →
      field ns d = some f → f.name = d.name.text ∧ Scope ns s ∧
      (step d out).run s = .ok (.yield (out ++ [f]),s) := by
    intro d f out st hs fresh hd
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hd
    refine ⟨rfl,hs,?_⟩
    have no : (out.any fun x => x.name == d.name.text) ≠ true := by
      simp [List.any_eq_true]
      exact fun x hx eq => fresh (List.mem_map.mpr ⟨_,hx,eq⟩)
    rw [← stepEq]
    dsimp only
    rw [ite_eq_right no, StateT.run_bind, column_run hs ht]
    rfl
  have run := collect_run (fun d : FieldDecl => d.name.text) Check.Field.name (field ns)
    (fun s _ => s) (Scope ns) step act (xs := ds) (ys := fs) ok s a
  have idle : ds.foldl (fun st _ => st) s = s := by
    clear run ok
    induction ds <;> simp_all only [List.foldl_cons,List.foldl_nil]
  rw [run, idle]
  rfl

end F0029.Family.Decl
