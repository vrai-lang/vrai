import InstanceColumns
import FamilyDefine

/- Adapt the FamilyDefine item walk to nested fields and positional
constructors. Reuse its table edits, ordering and scope invariant. -/
namespace F0029.Instance.Definitions
open _root_.Surface _root_.Surface.Check
open Family.Decl (Names Scope Tag register install Changes registered collect collect_run applyEdits)
open Pipeline.Surface.Tr.Fragment (run_root)
set_option maxHeartbeats 1800000
set_option Elab.async false

def positional (ns : Names) (p : TypeExpr × Nat) : Option Check.Field :=
  (Columns.read ns 8 p.1).map (⟨toString p.2,·⟩)

def payload (ns : Names) : Payload → Option (List Check.Field)
  | .none => some []
  | .named ds => Columns.layout ns ds
  | .positional ts => (ts.zip (List.range ts.length)).mapM (positional ns)

def tag (ns : Names) (d : Tag) : Option Check.Ctor :=
  (payload ns d.1.payload).map (⟨d.1.name.text,·⟩)

def tags (ns : Names) := collect (fun d : Tag => d.1.name.text) (tag ns)

private theorem positional_run {s ns fs} {ts : List (TypeExpr × Nat)} (a : Scope ns s)
    (ok : List.mapM (positional ns) ts = some fs) :
    (List.mapM (m := Check.M) (fun (te,i) => do
      return (⟨toString i, ← Check.ty te⟩ : Check.Field)) ts).run s = .ok (fs,s) := by
  refine Columns.traverse (positional ns) _ ?_ ok
  rintro ⟨e,i⟩ f h
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp h
  have tyOK : (Check.ty e).run s = .ok (t,s) := Columns.checked (Columns.visible a) 99989 ht
  dsimp only
  rw [StateT.run_bind,tyOK]
  rfl

-- An interface slot updates plainFields, beyond the two tables in Changes.
def plain : FieldDecl → Bool
  | ⟨_,.mk (.anyTrait ..) _,_⟩ => false
  | _ => true

private theorem plain_fields {ds : List FieldDecl} (ok : ds.all plain = true)
    (step : FieldDecl → PUnit → Check.M (ForInStep PUnit))
    (idle : ∀ d, plain d = true → step d .unit = pure (.yield .unit)) :
    forIn ds PUnit.unit step = pure PUnit.unit := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨hd,rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.forIn_cons,idle d hd,pure_bind]
    exact ih rest

def edit (ns : Names) : Item → Option (St → St)
  | .struct r => if !r.fields.all plain then none else do
    let id ← ns.lookup r.name.text
    return install id (.struct (← Columns.layout ns r.fields))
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

private theorem walk {ns : Names} (step : Item → PUnit → Check.M (ForInStep PUnit))
    (act : ∀ i e s, Scope ns s → edit ns i = some e →
      (step i .unit).run s = .ok (.yield .unit,e s) ∧ Changes s (e s))
    {xs : List Item} {es} (ok : xs.mapM (edit ns) = some es) {s} (a : Scope ns s) :
    (forIn xs PUnit.unit step).run s = .ok (.unit, applyEdits s es) ∧
      Changes s (applyEdits s es) := by
  induction xs generalizing es s with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    rw [List.mapM_cons] at ok
    cases first : edit ns i <;> simp [first] at ok
    cases more : xs.mapM (edit ns) <;> simp [more] at ok
    subst es
    obtain ⟨run,h⟩ := act _ _ _ a first
    obtain ⟨tail,done⟩ := ih more (h.scope a)
    rw [List.forIn_cons,StateT.run_bind,run]
    exact ⟨tail,h.trans done⟩

theorem define_types {ns s es} (scope : Scope ns s) (size : s.units.size = 1)
    (ok : s.units[0]!.file.items.mapM (edit ns) = some es) :
    Check.defineTypes.run s = .ok ((),applyEdits s es) ∧ Changes s (applyEdits s es) := by
  unfold Check.defineTypes
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [size, show List.range 1 = [0] by rfl, List.forIn_cons]
  generalize stepEq : (fun (item : Item) (_ : PUnit) => _) = step
  have act : ∀ i e st, Scope ns st → edit ns i = some e →
      (step i PUnit.unit).run st = .ok (.yield .unit,e st) ∧ Changes st (e st) := by
    intro i e st a valid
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
        obtain ⟨fs,hfs,rfl⟩ := Option.map_eq_some_iff.mp hb
        refine ⟨rfl,root,?_⟩
        have pass {α β} (x : α) (k : α → Except Diag β) : (Except.ok x >>= k) = k x := rfl
        change payload ns d.payload = some fs at hfs
        cases hd : d.payload <;> simp only [hd,payload] at hfs
        · cases hfs
          simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
            p.cur, p.root, String.empty_append]
          rfl
        · rw [StateT.run_bind,positional_run p hfs,pass]
          simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
            p.cur, p.root, String.empty_append]
          rfl
        · rw [StateT.run_bind,Columns.fields p hfs,pass]
          simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
            p.cur, p.root, String.empty_append]
          rfl
      have run := collect_run (fun d : Tag => d.1.name.text) Check.Ctor.name (tag ns)
        (register id) (Scope ns) add addOk parsed st a
      rw [run]
      rfl
    · rename_i r
      unfold edit at valid
      cases ordinary : r.fields.all plain <;> simp [ordinary] at valid
      cases hit : ns.lookup r.name.text <;> simp [hit] at valid
      cases parsed : Columns.layout ns r.fields <;> simp [parsed] at valid
      subst e
      refine ⟨?_,rfl⟩
      simp only [Check.q, Check.unit, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
        a.cur, a.root, String.empty_append, a.names, hit, Option.map_some, Columns.fields a parsed,
        beq_self_eq_true, ↓reduceIte]
      rw [plain_fields ordinary]
      · rfl
      · rintro ⟨x,⟨k,sp⟩,p⟩ h
        cases k <;> first | rfl | contradiction
  obtain ⟨loop,result⟩ := walk step act ok scope
  refine ⟨?_,result⟩
  rw [StateT.run_bind, StateT.run_bind, StateT.run_bind, run_root () _ s (applyEdits s es)
      scope.cur (result.scope scope).cur]
  · rfl
  · rw [StateT.run_bind, Check.unit, StateT.run_bind, StateT.run_get,
        pure_bind, StateT.run_pure, pure_bind, scope.cur, StateT.run_bind, loop]
    rfl

end F0029.Instance.Definitions
