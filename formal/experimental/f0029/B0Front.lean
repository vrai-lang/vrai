import B0Evidence
import B0Guarantee
import FamilyTables
import FamilyFrontRun

namespace F0029.B0
open Surface Rules

variable {g : Graph} {m : String} {s : Source} {rs : List Reference}

/-- Four settings in their original slots. Keep spans symbolic. -/
def SettingsOf (s : Source) (rs : List Reference) : Prop :=
  ∃ a b c d p q u v x y : Span, s.model.entries = [
    .set ⟨"init",a⟩ s.initial.ref.expr p,
    .set ⟨"next",b⟩ s.step.ref.expr q,
    .set ⟨"invariants",c⟩ (.mk (.seq (rs.map (·.ref.expr))) x) u,
    .set ⟨"deadlock",d⟩ (.mk (.bool false) y) v]

theorem Declared.settings (d : Declared g m s rs) : SettingsOf s rs := by
  have h := d.config
  unfold B0.settings at h
  split at h <;> try exact (stop_iff.mp h).elim
  rename_i i a si n b sn q xs sq z flag sz es
  simp only [ensure_bind,beq_iff_eq] at h
  obtain ⟨ki,kn,kq,kz,h⟩ := h
  obtain ⟨u,hu,h₁⟩ := bind_iff.mp h
  obtain ⟨v,hv,h₂⟩ := bind_iff.mp h₁
  obtain ⟨_,h₃⟩ := ensure_bind.mp h₂
  clear h h₁ h₂
  split at h₃ <;> try exact (stop_iff.mp h₃).elim
  rename_i args sa
  obtain ⟨_,h₁⟩ := ensure_bind.mp h₃
  obtain ⟨refs,href,h₂⟩ := bind_iff.mp h₁
  clear h₃ h₁
  split at h₂ <;> try exact (stop_iff.mp h₂).elim
  rename_i sf
  obtain ⟨rfl,rfl,rsEq⟩ := Settings.mk.inj (pure_iff.mp h₂)
  subst refs
  refine ⟨i.span,n.span,q.span,z.span,si,sn,sq,sz,sa,sf,?_⟩
  rw [es,(reference_ok hu).1,(reference_ok hv).1,(written (mapped href)).1,List.map_map]
  rw [← ki,← kn,← kq,← kz]
  rfl

theorem Declared.model (d : Declared g m s rs) : Effects.models s.file.ast = [s.model] := by
  have t := d.items
  unfold Effects.models
  generalize s.file.ast.items = xs at t ⊢
  cases t <;> rfl

theorem Declared.resolved (d : Declared g m s rs) :
    Check.resolveModel s.file.ast m = .ok ⟨s.model.name,s.model.span,s.model.entries⟩ := by
  apply Family.resolve
  · simp [d.model]
  · simp [d.model,d.selected]
  · simpa using d.unbased
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,entries⟩ := d.settings
    rw [entries]
    change ["set init","set next","set invariants","set deadlock"].Nodup
    decide

theorem Declared.entry (d : Declared g m s rs) :
    Pure.read s.file.ast = .ok s.file.ast ∧
    Effects.resolve s.file.ast (some m) = .ok s.file.ast ∧
    Effects.resolvePlain s.file.ast m [] = .ok (s.file.ast,[]) ∧
    Effects.lift s.file.ast = none ∧
    Check.mkUnits s.file.ast g = .ok (Family.start g s.file s.model).units := by
  have t := d.items
  have i := d.impl
  simp at i
  have empty := i.1.1.1.2
  change _ ∧ _ ∧ _ ∧ _ ∧ Check.mkUnits s.file.ast g = .ok #[⟨s.file.ast,g.entry,"",none,[]⟩]
  generalize s.file.ast = f at t ⊢
  cases f with
  | mk xs =>
    change Items _ _ _ xs at t
    cases t <;> refine ⟨?_,rfl,rfl,rfl,?_⟩
    all_goals first
      | (simp [Pure.read,Pure.desugar,List.forIn_cons,List.forIn_nil,empty]; rfl)
      | (simp only [Check.mkUnits]
         erw [Std.Legacy.Range.forIn_eq_forIn_range']
         rw [show ([:checkDepth] : Std.Legacy.Range).size = 99998 + 1 + 1 by decide,
           List.range'_succ,List.range'_succ,List.forIn_cons]
         rfl)

def start (g : Graph) (s : Source) (record : Bool) : Check.St :=
  {Family.start g s.file s.model with record}

def finish (record : Bool) (st : Check.St) : Except Check.Diag Check.St := do
  let (_,last) ← (Check.run false).run st
  return if record then {last with effects := []} else last

theorem Declared.checker (d : Declared g m s rs) (record : Bool) :
    Check.checkModel g m record = finish record (start g s record) := by
  obtain ⟨pureFile,bound,plain,lift,units⟩ := d.entry
  have selector : (Effects.models s.file.ast).any (·.name.text == m) = true := by
    simp [d.model,d.selected]
  have none : Effects.bindings s.file.ast (some m) = [] := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,entries⟩ := d.settings
    have base : s.model.base = none := by simpa using d.unbased
    simp [Effects.bindings,d.model,d.selected,Effects.bindings.go,entries,base]
    rfl
  have initial : ({
      units := (Family.start g s.file s.model).units,
      model := ⟨s.model.name,s.model.span,s.model.entries⟩,record := record } : Check.St) =
      start g s record := rfl
  unfold Check.checkModel Check.checkModelInfo
  simp only [d.files,List.head?_cons,pureFile,Except.mapError,Except.bind,bind]
  rcases m.splitOn "[" with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
    simp only [selector,↓reduceIte,bound,plain,d.resolved,units,lift,Option.getD_none,none,initial] <;>
    unfold finish <;> cases (Check.run false).run (start g s record) <;> cases record <;> rfl

end F0029.B0
