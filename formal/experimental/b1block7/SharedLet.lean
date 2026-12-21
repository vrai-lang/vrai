import LocalStep

namespace B1.V1.Flat
open Surface F0029 Strict

variable {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {l : Machine.Layout} {bs : Lex.Names}
  {ctx : SourceSem.Ctx} {a b : Expr} {x : Ident} {p q r u sp : Span}
  {i j : Size} {k z : Lex.Kind}

-- Shadow changes hints and scalar parameters. Only tags affect shared.
theorem shared_push (xs : List String) (e : Expr) (l : Machine.Layout) (x h) :
    Machine.shared (push l x h) xs e = Machine.shared l xs e := by
  induction xs,e using Machine.shared.induct <;>
    first | rfl | simp_all only [Machine.shared,Machine.variableName,push,Machine.Layout.shadow]

private theorem room {n} (h : 2 * (node [node [i],j]).expanded ≤ n) :
    ∃ m, n = m+2 ∧ 2*i.expanded ≤ m ∧ 2*j.expanded ≤ m := by
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at h
  exact ⟨n-2,by omega,by omega,by omega⟩

-- Shared single lets use the inline language all the way down, even
-- when a shadowed name has disappeared from scalarNames.
theorem single (typed : Typed bs s ρ l)
    (step : Lex.extend bs ⟨x.text,x.span,k⟩ = some (⟨x.text,x.span,k⟩ :: bs))
    (shared : Machine.shared l (names bs) (Raw.binding x p q r a b u sp) = true)
    (rhs : Derived bs s ρ l ctx a k i)
    (rest : ∀ {s' ρ'}, Typed (⟨x.text,x.span,k⟩ :: bs) s' ρ' (push l x.text (Machine.hint l a)) →
      Derived (⟨x.text,x.span,k⟩ :: bs) s' ρ' (push l x.text (Machine.hint l a)) ctx b z j) :
    Derived bs s ρ l ctx (Raw.binding x p q r a b u sp) z (node [node [i],j]) := by
  have test := shared
  simp only [Raw.binding,Machine.shared,Bool.and_eq_true] at test
  obtain ⟨check,run⟩ := rhs.embed test.1.2
  have inner : Machine.shared (push l x.text (Machine.hint l a))
      (names (⟨x.text,x.span,k⟩ :: bs)) b = true := by
    rw [shared_push]
    exact test.2
  have next {n} (hn : 2*i.expanded ≤ n) {v w} (same : Same k v w) :=
    rest (typed.extend step same (rhs.known n hn) rhs.hint)
  obtain ⟨_,_,_,seed,_⟩ := (rhs.known _ (Nat.le_refl _)).seed
  have tail := ((next (Nat.le_refl _) seed).embed inner).1
  have whole : Inline bs z (Raw.binding x p q r a b u sp) := check.letOne tail
  have go : Runs ctx s ρ (Raw.binding x p q r a b u sp) z (node [node [i],j])
      (raw (Raw.binding x p q r a b u sp)) := by
    intro n cost d δ
    obtain ⟨n,rfl,ha,hb⟩ := room cost
    have ev := run n ha d δ
    change Related k _ (Raw.observeRaw (fun _ => false) false ρ a) at ev
    change Related z (SourceSem.evalBlock (n+1) ctx s (body x p q r u a b))
      (Raw.observeRaw (fun _ => false) false ρ (Raw.binding x p q r a b u sp))
    rw [Raw.binding,Raw.observeRaw,body,localLet,SourceSem.evalBlock,SourceSem.blockWith]
    simp only [SourceSem.patternName,Option.any_none]
    generalize SourceSem.eval n ctx s a = lhs,
      Raw.observeRaw (fun _ => false) false ρ a = rhsVal at ev ⊢
    cases ev with
    | fault => exact .fault
    | ok same =>
      dsimp only
      rw [tail.unhinted]
      exact ((next ha same).embed inner).2 n hb d δ
  refine ⟨?_,fun n => by cases n <;> rfl,(by intro _ _ h; cases h),
    .inl rfl,fun _ => ⟨whole,go⟩,?_⟩
  · intro n hn
    obtain ⟨n,rfl,ha,hb⟩ := room hn
    exact (next (n := n+1) (by omega) seed).known (n+1) (by omega)
  · intro d hd recv w safe
    cases d with
    | zero => simp [node] at hd
    | succ d =>
      refine ⟨_,?_,whole.evidence,go⟩
      rw [Raw.binding,Machine.visit]
      unfold Raw.binding at shared
      simp only [beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,shared,ite_true] <;> rfl

end B1.V1.Flat
