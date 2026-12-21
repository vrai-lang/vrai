import ScalarBranch

namespace B1.V1.Receiver
open Surface F0029 Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {table : Table} {pre : List Pass.Entry} {e : Expr} {n m : Nat} {flat : Bool}

-- Only the written syntax descends in this induction. In particular
-- f(f(x)) does not require the inner f to precede itself.
theorem recursive (lib : Prefix ctx l env table pre) (cover : supported n e = true) :
    ReadAt cs ctx l env table n m flat e := by
  induction n using Nat.strongRecOn generalizing e m flat with
  | ind n ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases m with
      | zero =>
        intro _ _ _ _ _ _ _ cost
        contradiction
      | succ m =>
        have child {e flat} (h : supported n e = true) :
            ReadAt cs ctx l env table n m flat e := ih n (by omega) h
        have full := cover
        unfold supported at cover
        split at cover
        · exact @Derives.flat _ (.int _ _) cs ctx l env table _ _ flat
        · exact @Derives.flat _ (.bool _ _) cs ctx l env table _ _ flat
        · exact @Derives.flat _ (.path _ _ _) cs ctx l env table _ _ flat
        · exact @Derives.project _ _ _ cs ctx l env table _ _ flat
        · exact @ReadAt.negate cs ctx l env table n m flat _ _ (child cover)
        · next op a b sp =>
          simp only [Bool.and_eq_true] at cover
          obtain ⟨⟨choice,left⟩,right⟩ := cover
          have casesOp : (op = .add ∨ op = .sub) ∨ op = .lt ∨ (op = .eq ∨ op = .ne) := by
            cases op <;> first | contradiction | simp
          intro s ρ σ v q fields lex fee h
          rcases casesOp with arith | rfl | test
          · exact ReadAt.arithmetic arith (child left) (child right) fields lex fee h
          · exact ReadAt.less (child left) (child right) fields lex fee h
          · exact ReadAt.compare test (child left) (child right) fields lex fee h
        · next id path head args span =>
          apply ReadAt.call (u := ⟨id,path,head,span,args⟩) lib
          exact fun a mem => child (List.all_eq_true.mp cover a mem)
        · intro s ρ σ v q fields lex fee h
          exact ReadAt.block full (child cover) fields lex fee h
        · next g a p b q r sp =>
          simp only [Bool.and_eq_true] at cover
          have no : supported (n-1) b = true := by
            cases n with
            | zero => exact False.elim (Bool.noConfusion cover.2)
            | succ => exact cover.2
          intro s ρ σ v size fields lex fee h
          exact ReadAt.conditional full (child cover.1.1) (child cover.1.2)
            (ih (n-1) (by omega) no) fields lex fee h
        · contradiction

structure Emitted (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout) (bs : Lex.Names)
    (e : Expr) (k : Lex.Kind) (q : Size) (d : Nat) (w : Option Machine.Shape)
    (t : Machine.Term) : Prop where
  read : Machine.visit d l true (Flat.names bs) w e = some t
  infer : ∀ {Γ}, Scope cs bs Γ → ∀ Φ, ∃ u, shapeOf k = some u ∧
    ∃ ev : Machine.ValueIn Φ Γ t u, Machine.inferIn Φ Γ t = some ⟨u,ev⟩
  uniform : ∀ {s ρ} {σ : State cs}, Rel cs bs ctx l s ρ σ →
    Result cs bs ctx l s ρ e k q t

theorem compile {s ρ} {σ : State cs} {v q d w}
    (lib : Prefix ctx l env table pre) (cover : supported n e = true)
    (fields : env.fields = cs.map Column.binder)
    (lex : Lex.resolve n env false e = some v)
    (cost : measure table m false flat e = some q)
    (seed : Rel cs env.vars ctx l s ρ σ) (room : q.height ≤ d) (safe : w ≠ some .nat) :
    ∃ t, Emitted cs ctx l env.vars e v.kind q d w t := by
  have rule : ReadAt cs ctx l env table n m flat e := recursive lib cover
  obtain ⟨t,hit,one⟩ := (rule fields lex cost seed).2 d room w safe
  refine ⟨t,hit,fun a Φ => one.infer a Φ,?_⟩
  intro s' ρ' σ' rel
  obtain ⟨_,hit',ev⟩ := (rule fields lex cost rel).2 d room w safe
  cases Option.some.inj (hit.symm.trans hit')
  exact ev

end B1.V1.Receiver
