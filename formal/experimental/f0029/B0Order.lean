import B0Declarations
import ScopeClassify

/-! Compatibility of the finite scope's declaration tests with every
    admitted B0 item permutation. No classifier result occurs in SpecB0. -/
namespace F0029.B0
open Surface Rules

variable {g : Graph} {m : String} {s : Source} {rs : List Reference}

theorem Declared.stateName (d : Declared g m s rs) :
    Scope.stateName s.model = some s.record.name.text := by
  have h := d.config
  unfold settings at h
  split at h <;> try exact (stop_iff.mp h).elim
  rename_i i a si n b sn q xs sq z flag sz es
  simp only [ensure_bind,beq_iff_eq] at h
  obtain ⟨ki,_,_,_,h⟩ := h
  obtain ⟨u,hu,_⟩ := bind_iff.mp h
  unfold reference at hu
  split at hu <;> try exact (stop_iff.mp hu).elim
  obtain ⟨name,_⟩ := ensure_bind.mp hu
  simp [Scope.stateName,es,ki,eq_of_beq name]

theorem Declared.independent (d : Declared g m s rs) :
    Scope.independentRecord s.file.ast.items = true := by
  have types : s.record.fields.all (·.ty.isBool) = true := by
    apply List.all_eq_true.mpr
    intro f mem
    have t := d.types f mem
    unfold namedType at t
    split at t <;> try contradiction
    rename_i eq
    rw [eq]
    simpa [TypeExpr.isBool] using t
  have items := d.items
  have r := d.record
  have i := d.impl
  simp only [Bool.and_eq_true] at r i
  generalize s.file.ast.items = xs at items ⊢
  cases items <;> simp only [Scope.independentRecord,r.1.1,r.1.2,r.2,types,i.1.1.1.1.1,i.1.1.1.1.2,
    i.1.1.1.2,i.1.1.2,i.1.2,i.2,Bool.and_self]

theorem declaration_pass (spec : SpecB0 g m q) (depth : Nat) :
    ∀ site ∈ Scope.declarationSites (Scope.declsOf depth q.source.file.ast.items q.source.model)
      q.source.file.ast.items, Scope.siteTest site = none := by
  obtain ⟨rs,decls,_⟩ := spec.1
  have d := declared decls
  let env := Scope.declsOf depth q.source.file.ast.items q.source.model
  have st : env.state = q.source.record.name.text := by
    change (Scope.stateName q.source.model).getD "" = _
    rw [d.stateName]; rfl
  have r := d.record
  have i := d.impl
  simp at r i
  simp only [Scope.declarationSites,d.independent,ite_true]
  intro site mem
  obtain ⟨it,hit,rfl⟩ := List.mem_map.mp mem
  change Scope.itemTest it env 0 = none
  have items := d.items
  generalize q.source.file.ast.items = xs at items hit
  cases items <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hit <;>
    rcases hit with rfl | rfl | rfl <;>
    simp [Scope.itemTest,st,r.1.1,r.1.2,i.1.1.1.1.1,i.1.1.1.1.2,i.1.1.1.2,i.1.1.2,i.1.2]

end F0029.B0
