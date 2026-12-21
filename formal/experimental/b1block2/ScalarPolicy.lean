import ScalarAdmission
import B0Declarations
import B0V1Route

namespace B1.V1
open Surface F0029.B0.Rules

-- This is a source exclusion even for inputs outside B0. It fires
-- before any resource filter and has no profile switch.
theorem refuses_off {g : Graph} {file : SourceFile} {m : ModelItem} {k : Ident} {v e}
    (unit : file ∈ g.files) (model : Item.model m ∈ file.ast.items)
    (site : ModelEntry.set k (.mk (.bool false) v) e ∈ m.entries)
    (key : k.text = "deadlock") (c : Scope.Invocation) :
    policy g = false ∧ read g c = none ∧ classify g c = none := by
  have off : policy g = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have items := List.all_eq_true.mp ok file unit
    have entries := List.all_eq_true.mp items _ model
    have bad := List.all_eq_true.mp entries _ site
    simp [key] at bad
  have refused : read g c = none := by simp [read,off,guard]
  exact ⟨off,refused,by rw [classify,refused]; rfl⟩

-- Recover the disabled site from the actual B0 grammar, independently
-- of the invocation and of both profiles' resource checks.
theorem disabled {g m q} (old : F0029.B0.SpecB0 g m q) : policy g = false := by
  obtain ⟨rs,decl,_⟩ := old.1
  have d := F0029.B0.declared decl
  have h := d.config
  unfold F0029.B0.settings at h
  split at h <;> try exact (F0029.B0.stop_iff.mp h).elim
  rename_i i a si n b sn k xs sq z flag sz es
  simp only [F0029.B0.ensure_bind,beq_iff_eq] at h
  obtain ⟨_,_,_,kz,h⟩ := h
  obtain ⟨_,_,h⟩ := bind_iff.mp h
  obtain ⟨_,_,h⟩ := bind_iff.mp h
  obtain ⟨_,h⟩ := F0029.B0.ensure_bind.mp h
  split at h <;> try exact (F0029.B0.stop_iff.mp h).elim
  obtain ⟨_,h⟩ := F0029.B0.ensure_bind.mp h
  obtain ⟨_,_,h⟩ := bind_iff.mp h
  split at h <;> try exact (F0029.B0.stop_iff.mp h).elim
  unfold policy
  rw [d.files]
  simp only [List.all_cons,List.all_nil,Bool.and_true]
  have it := d.items
  generalize q.source.file.ast.items = items at it ⊢
  cases it <;> simp [es,kz]

theorem disjoint {l g m c} (old : F0029.B0.Eligible l g m) (new : Eligible g c) : False := by
  obtain ⟨_,spec,_⟩ := old
  obtain ⟨_,⟨_,form⟩,_⟩ := new
  exact Bool.noConfusion ((disabled spec).symm.trans form.enabled)

theorem route_disjoint {g m c} (old : F0029.B0.V1.route g m = .ok .source) :
    classify g c = none := by
  unfold F0029.B0.V1.route at old
  cases h : F0029.B0.classify F0029.B0.installed g m with
  | ok p =>
    cases eq : classify g c with
    | none => rfl
    | some q => exact (disjoint ⟨p,F0029.B0.classify_ok.mp h⟩ ⟨q,classify_iff.mp eq⟩).elim
  | excluded r =>
    rw [h] at old
    cases e : r.cause <;> simp [e] at old

theorem keeps_b0 {g m} (old : F0029.B0.Eligible F0029.B0.installed g m) (c : Scope.Invocation) :
    F0029.B0.V1.route g m = .ok .source ∧ classify g c = none :=
  ⟨F0029.B0.V1.selectsSource old,route_disjoint (F0029.B0.V1.selectsSource old)⟩

end B1.V1
