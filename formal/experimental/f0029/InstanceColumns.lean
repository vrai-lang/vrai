import FamilyFields

/- Production reads of direct nominal names, builtin types and nested
collections. The root table may also contain unrelated aliases. -/
namespace F0029.Instance.Columns
open _root_.Surface _root_.Surface.Check Family.Decl
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option Elab.async false

theorem traverse {α β : Type} (read : α → Option β) (check : α → Check.M β)
    {s : St} (one : ∀ a b, read a = some b → (check a).run s = .ok (b,s))
    {xs : List α} {ys : List β} (ok : xs.mapM read = some ys) :
    (xs.mapM check).run s = .ok (ys,s) := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok ⊢
    cases hx : read x <;> simp [hx] at ok
    cases rest : xs.mapM read <;> simp [rest] at ok
    subst ys
    rw [StateT.run_bind,one _ _ hx]
    have pass {γ δ} (x : γ) (k : γ → Except Diag δ) : (Except.ok x >>= k) = k x := rfl
    rw [pass]
    dsimp only
    rw [StateT.run_bind,ih rest]
    rfl

def layer (ns : Names) (sub : TypeExpr → Option Ty) : TypeExpr → Option Ty
  | .mk (.path ⟨[⟨"Set",_⟩],_⟩ [v]) _ => Ty.set <$> sub v
  | .mk (.path ⟨[⟨"Seq",_⟩],_⟩ [v]) _ => Ty.seq <$> sub v
  | .mk (.path ⟨[⟨"Option",_⟩],_⟩ [v]) _ => Ty.option <$> sub v
  | .mk (.path ⟨[⟨"Map",_⟩],_⟩ [k,v]) _ => do return .map (← sub k) (← sub v)
  | .mk (.tuple xs) _ => Ty.tuple <$> xs.mapM sub
  | e => scalar ns e

def read (ns : Names) : Nat → TypeExpr → Option Ty
  | 0 => scalar ns
  | n+1 => layer ns (read ns n)

/-- Successful direct reads only need their own definitions. Requiring an
exact table of nominal IDs also rules out an unrelated range alias. -/
structure Visible (ns : Names) (s : St) : Prop extends Pipeline.Surface.Tr.Fragment.PlainScope s where
  names : ∀ x i, ns.lookup x = some i → s.names.get? x = some (.def_ i)

theorem visible {ns s} (a : Scope ns s) : Visible ns s := by
  refine ⟨a.toPlainScope,?_⟩
  intro x i hit
  rw [a.names,hit]
  rfl

-- The named branch of FamilyFields.scalar_run only uses a successful
-- lookup. Retain the explicit fuel for recursive calls under collections.
theorem Visible.scalar {ns s e t} (a : Visible ns s) (d : Nat)
    (ok : Family.Decl.scalar ns e = some t) : (tyAt (d+3) e).run s = .ok (t,s) := by
  unfold Family.Decl.scalar at ok
  split at ok <;> try contradiction
  rename_i x p sp
  rw [tyAt]
  dsimp only
  split at ok
  · rename_i b
    cases Option.some.inj ok
    simp [scopedPath,scopedPath.go,List.head!,StateT.run_bind,a.cur,a.root,a.subs,
      a.structs,a.types,b,bvType?]
    rfl
  rename_i b
  split at ok
  · rename_i i
    cases Option.some.inj ok
    simp [scopedPath,scopedPath.go,List.head!,StateT.run_bind,a.cur,a.root,a.subs,
      a.structs,a.types,i,bvType?]
    rfl
  split at ok <;> try contradiction
  rename_i legal
  simp at legal
  obtain ⟨id,idx,rfl⟩ := Option.map_eq_some_iff.mp ok
  have hit := a.names _ _ idx
  have decl : x.text ∈ s.names := by
    rw [Std.HashMap.get?_eq_getElem?] at hit
    exact (Std.HashMap.getElem?_eq_some_iff.mp hit).1
  have run : (namedTypeAt (d+2) x).run s = .ok (.def_ id,s) := by
    rw [namedTypeAt]
    simp [q,Check.unit,StateT.run_bind,a.cur,a.root]
    exact named s x id d hit
  have fixed := Pipeline.Surface.Tr.Fragment.no_bv _ legal.2
  simp [scopedPath,scopedPath.go,List.head!,StateT.run_bind,a.cur,a.root,a.subs,
    a.structs,a.types,legal.1.1,fixed,decl]
  have other := legal.1.2
  split <;> simp_all [builtinTypes]

theorem checked {ns s e t} (a : Visible ns s) {n} (d : Nat)
    (ok : read ns n e = some t) : (tyAt (d+n+3) e).run s = .ok (t,s) := by
  induction n generalizing e t with
  | zero => exact a.scalar d ok
  | succ n ih =>
    change (tyAt (d+n+3+1) e).run s = .ok (t,s)
    rw [read] at ok
    unfold layer at ok
    split at ok
    · obtain ⟨tv,hv,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [tyAt]
      dsimp only
      simp [scopedPath, scopedPath.go, List.head!, bvType?, StateT.run_bind, a.cur, a.root,
        a.structs, a.types, ih hv]
      rfl
    · obtain ⟨tv,hv,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [tyAt]
      dsimp only
      simp [scopedPath, scopedPath.go, List.head!, bvType?, StateT.run_bind, a.cur, a.root,
        a.structs, a.types, ih hv]
      rfl
    · obtain ⟨tv,hv,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [tyAt]
      dsimp only
      simp [scopedPath, scopedPath.go, List.head!, bvType?, StateT.run_bind, a.cur, a.root,
        a.structs, a.types, ih hv]
      rfl
    · simp [Option.bind_eq_some_iff] at ok
      obtain ⟨tk,hk,tv,hv,rfl⟩ := ok
      rw [tyAt]
      dsimp only
      simp [scopedPath, scopedPath.go, List.head!, bvType?, StateT.run_bind, a.cur, a.root,
        a.structs, a.types, ih hk]
      simp only [Bind.bind, Except.bind, ih hv]
      rfl
    · obtain ⟨ts,ht,rfl⟩ := Option.map_eq_some_iff.mp ok
      rw [tyAt]
      dsimp only
      rw [StateT.run_bind,traverse (read ns n) _ (fun _ _ h => ih h) ht]
      rfl
    · exact a.scalar (d+n+1) ok

def field (ns : Names) (d : FieldDecl) : Option Check.Field :=
  (read ns 8 d.ty).map (⟨d.name.text,·⟩)

def layout (ns : Names) := collect (fun d => d.name.text) (field ns)

theorem fields {s ns ds fs} (a : Scope ns s) (ok : layout ns ds = some fs) :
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
    have tyOK : (Check.ty d.ty).run st = .ok (t,st) := checked (visible hs) 99989 ht
    rw [← stepEq]
    dsimp only
    rw [ite_eq_right no, StateT.run_bind, tyOK]
    rfl
  have run := collect_run (fun d : FieldDecl => d.name.text) Check.Field.name (field ns)
    (fun s _ => s) (Scope ns) step act (xs := ds) (ys := fs) ok s a
  have idle : ds.foldl (fun st _ => st) s = s := by
    clear run ok
    induction ds <;> simp_all only [List.foldl_cons,List.foldl_nil]
  rw [run, idle]
  rfl

end F0029.Instance.Columns
