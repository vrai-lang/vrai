import InstanceRangeLayout
import InstanceFields

/- A direct root layout with one range alias followed by a record.
Non-type items between the two still appear in the original unit. -/
namespace F0029.Instance.Ranges
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (PlainScope run_root)
set_option maxHeartbeats 700000
set_option Elab.async false

def declaration : Item → Bool
  | .type _ | .struct _ => true
  | _ => false

private theorem skip {α : Type} (xs : List α) (keep : α → Bool)
    (step : α → PUnit → Check.M (ForInStep PUnit))
    (idle : ∀ i, keep i = false → step i .unit = pure (.yield .unit)) :
    forIn xs PUnit.unit step = forIn (xs.filter keep) PUnit.unit step := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : keep i
    · simp only [List.filter_cons,h,Bool.false_eq_true,↓reduceIte,List.forIn_cons,
        idle i h,pure_bind]
      exact ih
    · simp only [List.filter_cons,h,↓reduceIte,List.forIn_cons]
      congr 1
      funext v
      cases v with
      | done => rfl
      | yield u => cases u; exact ih

theorem Alias.cur (a : Alias) (ds : List FieldDecl) (s : St) :
    (ds.foldl a.note s).cur = s.cur := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons,ih]
    unfold Alias.note
    split
    · unfold Literal.apply
      split <;> rfl
    · rfl

def complete (a : Alias) (r : StructItem) (i : Nat) (fs : List Check.Field) (s : St) :=
  install i (.struct fs) (r.fields.foldl a.note (a.target.install s a.name.text))

theorem define {s : St} {a : Alias} {r : StructItem} {i : Nat} {fs : List Check.Field}
    (base : PlainScope s) (size : s.units.size = 1) (b : BoundReady s)
    (valid : a.target.valid) (legal : a.legal) {sp}
    (items : s.units[0]!.file.items.filter declaration =
      [.type ⟨a.name,[],.alias a.target.expr,sp⟩,.struct r])
    (hit : s.names.get? a.name.text = some (.alias a.target.expr 0))
    (miss : s.aliasTys.get? a.name.text = none) (empty : s.aliasStack = [])
    (owner : s.names.get? r.name.text = some (.def_ i))
    (ordinary : r.fields.all Definitions.plain = true)
    (ok : a.layout r.fields = some fs) :
    defineTypes.run s = .ok ((),complete a r i fs s) := by
  obtain ⟨read,active⟩ := a.install base b valid hit miss empty
  let t := a.target.install s a.name.text
  have present : t.names.get? r.name.text = some (.def_ i) := by
    change (a.target.apply s).names.get? r.name.text = _
    rw [(Alias.frame a.target base).2.1,owner]
  unfold defineTypes
  rw [StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  rw [size,show List.range 1 = [0] by rfl,List.forIn_cons]
  generalize stepEq : (fun (item : Item) (_ : PUnit) => _) = step
  have idle : ∀ j, declaration j = false → step j .unit = pure (.yield .unit) := by
    rw [← stepEq]
    intro j h
    cases j <;> first | rfl | contradiction
  have first : (step (.type ⟨a.name,[],.alias a.target.expr,sp⟩) .unit).run s =
      .ok (.yield .unit,t) := by
    rw [← stepEq]
    dsimp only
    simp only [List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,StateT.run_bind,read]
    rfl
  have second : (step (.struct r) .unit).run t = .ok (.yield .unit,complete a r i fs s) := by
    rw [← stepEq]
    have cur : t.cur = 0 := active.base.cur
    have root : t.units[0]!.pre = "" := active.base.root
    have fieldsOK : (Check.fields r.fields).run t = .ok (fs,r.fields.foldl a.note t) :=
      a.fields active legal ok
    simp only [Check.q,Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,
      cur,root,String.empty_append,present,fieldsOK,beq_self_eq_true,↓reduceIte]
    generalize fieldEq : (fun (d : FieldDecl) (_ : PUnit) => _) = fieldStep
    have noOp := skip r.fields (fun d => !Definitions.plain d) fieldStep (by
      rw [← fieldEq]
      rintro ⟨x,⟨k,sp⟩,p⟩ h
      cases k <;> first | rfl | contradiction)
    have nil : r.fields.filter (fun d => !Definitions.plain d) = [] := by
      simp [List.filter_eq_nil_iff]
      exact List.all_eq_true.mp ordinary
    rw [noOp,nil]
    rfl
  have finalCur : (complete a r i fs s).cur = 0 :=
    (a.cur r.fields t).trans active.base.cur
  rw [StateT.run_bind,StateT.run_bind,StateT.run_bind,
    run_root () _ s (complete a r i fs s) base.cur finalCur]
  · rfl
  · rw [StateT.run_bind,Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,
      pure_bind,base.cur,skip _ declaration step idle,items,List.forIn_cons,StateT.run_bind,
      StateT.run_bind,first]
    have pass {α β : Type} (v : α) (k : α → Except Diag β) : (Except.ok v >>= k) = k v := rfl
    rw [pass]
    dsimp only
    rw [List.forIn_cons,StateT.run_bind,second]
    rfl

#print axioms define
run_cmd Induction.audit ``define
end F0029.Instance.Ranges
