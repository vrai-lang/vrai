import FlatLeaf

namespace B1.V1.Flat
open Surface F0029

def wrap (e : Expr) (p sp : Span) := Expr.mk (.block (.mk [] e p)) sp

variable {bs : Lex.Names} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {l : Machine.Layout}
    {ctx : SourceSem.Ctx} {e : Expr} {k : Lex.Kind} {q : Size} {p sp : Span}

-- Each written block has its own expression step and evalBlock step.
private theorem room {n} (hn : 2 * (node [q]).expanded ≤ n) :
    ∃ m, n = m+2 ∧ 2 * q.expanded ≤ m := by
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hn
  exact ⟨n-2,by omega,by omega⟩

private theorem under {t} (r : Runs ctx s ρ e k q t) :
    Runs ctx s ρ (wrap e p sp) k (node [q]) t := by
  intro n hn depth δ
  obtain ⟨m,rfl,hm⟩ := room hn
  exact r m hm depth δ

theorem empty (child : Derived bs s ρ l ctx e k q) :
    Derived bs s ρ l ctx (wrap e p sp) k (node [q]) := by
  have embedded : Machine.shared l (names bs) (wrap e p sp) = true →
      Inline bs k (wrap e p sp) ∧ Runs ctx s ρ (wrap e p sp) k (node [q]) (raw (wrap e p sp)) := by
    intro h
    obtain ⟨check,ev⟩ := child.embed h
    refine ⟨check.block,?_⟩
    intro n hn depth δ
    exact under (p := p) (sp := sp) ev n hn depth δ
  refine ⟨?_,?_,(by intro _ _ h; cases h),.inl rfl,embedded,?_⟩
  · intro n hn
    obtain ⟨m,rfl,hm⟩ := room hn
    exact child.known (m+1) (by omega)
  · intro n
    cases n with
    | zero => rfl
    | succ n => exact child.closed n
  · intro d hd recv w nw
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
    obtain ⟨d,rfl⟩ : ∃ d', d = d'+1 := ⟨d-1,by omega⟩
    by_cases h : Machine.shared l (names bs) (wrap e p sp) = true
    · obtain ⟨proof,go⟩ := embedded h
      refine ⟨_,?_,proof.evidence,go⟩
      rw [wrap,Machine.visit]
      unfold wrap at h
      simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,h,ite_true] <;> rfl
    · obtain ⟨t,hit,proof,go⟩ := child.read d (by omega) recv w nw
      refine ⟨t,?_,proof,under go⟩
      rw [wrap,Machine.visit]
      unfold wrap at h
      simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,h]
      simp [Machine.localBindings,hit]

end B1.V1.Flat
