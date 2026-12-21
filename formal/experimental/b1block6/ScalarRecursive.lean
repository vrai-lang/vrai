import ScalarBranch

namespace B1.V1.Receiver
open Surface F0029 Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {table : Table} {pre : List Pass.Entry} {e : Expr} {n m : Nat} {flat : Bool}

-- Induct on measurement depth, keeping both the lexical depth and
-- the local context general. Calls descend through the caller's actuals,
-- while an ordered block instantiates the same IH at each extended scope.
theorem recursive (lib : Prefix ctx l env table pre) :
    ReadAt cs ctx l env table n m flat e := by
  induction m generalizing n e flat l env with
  | zero =>
    intro _ _ _ _ _ _ _ cost
    contradiction
  | succ m ih =>
    intro s ρ σ v q fields lex fee h
    cases n with
    | zero => contradiction
    | succ n =>
      have paid := fee
      unfold measure at fee
      dsimp only at fee
      split at fee <;> first | contradiction | skip
      · next body sp =>
        cases body with
        | mk ss b p =>
          exact Locals.blockStep lib (fun _ _ _ _ extended => ih extended) fields lex paid h
      · exact Derives.flat (.int _ _) fields lex paid h
      · exact Derives.flat (.bool _ _) fields lex paid h
      · exact Derives.flat (.path _ _ _) fields lex paid h
      · exact Derives.project _ _ _ fields lex paid h
      · exact ReadAt.negate (ih lib) fields lex paid h
      · next o a b sp _ =>
        obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp fee
        have casesOp : (o = .add ∨ o = .sub) ∨ o = .lt ∨ (o = .eq ∨ o = .ne) := by
          cases o <;> first | contradiction | simp
        rcases casesOp with arith | rfl | test
        · exact ReadAt.arithmetic arith (ih lib) (ih lib) fields lex paid h
        · exact ReadAt.less (ih lib) (ih lib) fields lex paid h
        · exact ReadAt.compare test (ih lib) (ih lib) fields lex paid h
      · exact ReadAt.conditional (ih lib) (ih lib) (ih lib) fields lex paid h
      · next id path head args span _ =>
        exact ReadAt.call (u := ⟨id,path,head,span,args⟩) lib
          (fun _ _ => ih lib) fields lex paid h

theorem compile {s ρ} {σ : State cs} {v q d w}
    (lib : Prefix ctx l env table pre)
    (fields : env.fields = cs.map Column.binder)
    (lex : Lex.resolve n env false e = some v)
    (cost : measure table m false flat e = some q)
    (seed : Rel cs env.vars ctx l s ρ σ) (room : q.height ≤ d) (safe : w ≠ some .nat) :
    ∃ t, Emitted cs ctx l env.vars e v.kind q d w t := by
  exact ReadAt.emit (recursive lib) fields lex cost seed room safe

end B1.V1.Receiver
