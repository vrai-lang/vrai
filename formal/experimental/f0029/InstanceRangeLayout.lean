import InstanceRangeFields

/- Each column contributes two endpoint recordings. Reading the key
type of a map uses the alias cache populated by the earlier declaration. -/
namespace F0029.Instance.Ranges.Alias
open _root_.Surface _root_.Surface.Check Family.Decl
set_option maxHeartbeats 600000
set_option Elab.async false

variable (a : Alias)

def column : TypeExpr → Option (Ty × Literal)
  | .mk (.path ⟨[⟨"Map",_⟩],_⟩ [.mk (.path ⟨[x],_⟩ []) _,v]) _ => do
    guard (x.text == a.name.text)
    let r ← parse v
    return (.map a.target.type r.type,r)
  | e => do
    let r ← parse e
    return (r.type,r)

theorem write {s} (active : a.Active s) (r : Literal) : a.Active (r.apply s) := by
  obtain ⟨p,ns,m,_⟩ := frame r active.base
  exact ⟨p,r.ready active.write,by rw [ns,active.lookup],by rw [m,active.cached]⟩

theorem column_run {s} (h : a.Active s) (legal : a.legal) {e t r}
    (ok : a.column e = some (t,r)) :
    (Check.ty e).run s = .ok (t,r.apply s) := by
  unfold column at ok
  split at ok
  · rename_i x _ _ v _
    simp [guard,Option.bind_eq_some_iff] at ok
    obtain ⟨same,found,rfl⟩ := ok
    obtain ⟨rfl,valid⟩ := parsed found
    unfold Check.ty
    rw [show checkDepth = 99999 + 1 from rfl,tyAt]
    dsimp only
    have first := a.read h legal x same
    have last := r.checked h.write valid 99994
    simp [scopedPath,scopedPath.go,List.head!,bvType?,StateT.run_bind,h.base.cur,h.base.root,
      h.base.structs,h.base.types,first _ _ 99996]
    simp only [Bind.bind,Except.bind,last]
    rfl
  · simp [Option.bind_eq_some_iff] at ok
    obtain ⟨found,rfl⟩ := ok
    obtain ⟨rfl,valid⟩ := parsed found
    exact r.checked h.write valid 99995

def field (d : FieldDecl) : Option Check.Field :=
  (a.column d.ty).map fun v => ⟨d.name.text,v.1⟩

def note (s : St) (d : FieldDecl) :=
  match a.column d.ty with
  | some (_,r) => r.apply s
  | none => s

def layout := collect (fun d => d.name.text) a.field

theorem fields {s ds fs} (h : a.Active s) (legal : a.legal)
    (ok : a.layout ds = some fs) :
    (Check.fields ds).run s = .ok (fs,ds.foldl a.note s) := by
  unfold Check.fields
  rw [StateT.run_bind]
  generalize stepEq : (fun (d : FieldDecl) (out : List Check.Field) => _) = step
  have act : ∀ d f out st, a.Active st → d.name.text ∉ out.map Check.Field.name →
      a.field d = some f → f.name = d.name.text ∧ a.Active (a.note st d) ∧
      (step d out).run st = .ok (.yield (out ++ [f]),a.note st d) := by
    intro d f out st active fresh found
    obtain ⟨⟨ty,r⟩,parsed,rfl⟩ := Option.map_eq_some_iff.mp found
    have run := a.column_run active legal parsed
    rw [note,parsed]
    refine ⟨rfl,a.write active r,?_⟩
    have no : (out.any fun x => x.name == d.name.text) ≠ true := by
      simp [List.any_eq_true]
      exact fun x hx eq => fresh (List.mem_map.mpr ⟨_,hx,eq⟩)
    rw [← stepEq]
    dsimp only
    rw [ite_eq_right no,StateT.run_bind,run]
    rfl
  rw [collect_run (fun d : FieldDecl => d.name.text) Check.Field.name a.field
    a.note a.Active step act (xs := ds) (ys := fs) ok s h]
  rfl

#print axioms fields
run_cmd Induction.audit ``fields
end F0029.Instance.Ranges.Alias
