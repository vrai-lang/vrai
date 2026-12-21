import ScalarHelpers
import ModelResolve

namespace B1.V1
open Surface F0029

-- Local lookup by the production reader. In particular, an old machine
-- constant or tag of the same spelling cannot override a visible formal.
theorem Aligned.local_path {s ρ} {env : Lex.Env} {x : Ident} {p sp : Span} {value}
    (a : Aligned env.vars s ρ)
    (h : Lex.resolve (k+1) env false (Raw.path x p sp) = some value)
    (ctx : SourceSem.Ctx) (l : Machine.Layout) (receiver : Bool)
    {want : Option Machine.Shape} (scalar : want ≠ some .nat) (n δ) :
    ∃ b u v, Lex.lookup env.vars x.text = some b ∧
      value = ⟨b.kind,[⟨.lexical,x.span,b⟩]⟩ ∧ Same b.kind u v ∧
      SourceSem.eval (n+1) ctx s (Raw.path x p sp) = .ok u ∧
      Machine.visit (k+1) l receiver (env.vars.map Lex.Binder.name) want (Raw.path x p sp) =
        some (.piece (.inline (Raw.path x p sp))) ∧
      (Machine.Term.piece (.inline (Raw.path x p sp))).evalIn n δ ρ = .ok v := by
  simp only [Raw.path,Lex.resolve,Lex.read,bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨b,pick,rfl⟩ := h
  obtain ⟨legal,u,v,same,left,right⟩ := a pick
  have key : b.name = x.text := eq_of_beq (List.find?_some (p := fun a : Lex.Binder => a.name == x.text) pick)
  have present : (env.vars.map Lex.Binder.name).contains x.text = true :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨b,List.mem_of_find?_eq_some pick,key⟩)
  have notNone : x.text ≠ "None" := by
    intro eq
    simp [Lex.allowed,eq] at legal
  refine ⟨b,u,v,pick,rfl,same,?_,?_,?_⟩
  · rw [Raw.path,SourceSem.eval]
    simp only [SourceSem.support,SourceSem.resolveName,left]
  · rw [Raw.path,Machine.visit]
    simp only [beq_eq_false_iff_ne.mpr scalar,beq_eq_false_iff_ne.mpr notNone,
      present,Bool.not_true,Bool.false_eq_true,ite_false,Machine.literal,ite_true]
    <;> rfl
  · simp [Machine.Term.evalIn,Machine.Site.eval,Raw.path,Raw.observeRaw,right]

end B1.V1
