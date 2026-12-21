import PredicateInline
import B1LoadClosure

namespace B1.V1.Production
open Surface F0029 Receiver SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ : State (columns h.state)}
  {p : Machine.Program} {last : Machine.Layout} {ts : List Machine.Term}

theorem crossed (d : LoadProof.Loaded g c h q u fr σ) :
    Actions.Crossed g c h (PreLoad.ctx fr) u :=
  ⟨d.selection.selected,d.aligned,d.selection.state,d.selection.methods,
    d.lookups.1,d.lookups.2⟩

theorem unchanged (s : Formed g c h q) :
    (h.items.takeWhile fun | .type _ => true | _ => false) = [] ∧
    Machine.genericPrefix g 0 h.items = some (none,h.items) := by
  obtain ⟨i,o⟩ := originalOf s
  constructor
  · have ok := o.allowed
    cases e : h.items with
    | nil => rfl
    | cons a xs =>
      rw [e,List.all_cons,Bool.and_eq_true] at ok
      have := ok.1
      cases a <;> first | rfl | contradiction
  · unfold Machine.genericPrefix
    split
    · next eq =>
        have one := o.one
        rw [eq] at one
        have check := o.checked
        simp only [Bool.and_eq_true,and_assoc] at check
        have mono := check.1
        simp [records] at one
        rw [← one.1] at mono
        contradiction
    · rfl

theorem inputs (s : Formed g c h q) (d : LoadProof.Loaded g c h q u fr σ) :
    u.assumptions = .absent ∧ u.deadlock = true ∧
    Machine.resolveInput g c.model u = Machine.resolveInline h.items u := by
  obtain ⟨w,o⟩ := LoadProof.inOrder s
  obtain ⟨rs,eq⟩ := LoadProof.paths s o
  have sel := d.selection.selected
  rw [(LoadProof.raw s).input,o.original,LoadProof.parse eq] at sel
  cases sel
  refine ⟨rfl,?_,?_⟩
  · unfold LoadProof.Written.input LoadProof.Written.tail
    cases w.policy <;> rfl
  · obtain ⟨file,files,_,_,items⟩ := (LoadProof.raw s).file
    obtain ⟨noTypes,noFamily⟩ := unchanged s
    unfold Machine.resolveInput Machine.resolveSingle
    rw [files]
    simp only [items]
    erw [noTypes]
    simp only [List.length_nil,List.drop_zero,noFamily]
    rfl

end B1.V1.Production
