import LocalList

namespace B1.V1.Receiver
open Surface F0029 Strict

variable {mode : Mode} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {table : Table} {n m : Nat} {flat : Bool} {g a b : Expr} {p q r sp : Span}

-- The then arm has consumed flat permission. Any block in it must
-- have an empty statement list, and no contextual literal can be charged.
private theorem closedArm {t m e q} (fee : measure t m false false e = some q) (i) :
    SourceSem.needsContext i e = false := by
  induction m generalizing e q i with
  | zero => contradiction
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ i =>
      unfold measure at fee
      dsimp only at fee
      split at fee <;> first | rfl | contradiction | skip
      · next b sp =>
        cases b with
        | mk ss a p =>
          cases ss with
          | cons => rfl
          | nil =>
            simp [block,guard] at fee
            simp only [Option.bind_eq_some_iff,Option.some.injEq] at fee
            obtain ⟨_,paid,_⟩ := fee
            exact ih paid i

private theorem joined {k x y} (left : HasType k x) (right : HasType k y) :
    HasType k (match (generalizing := false) x with
      | some t => if !t.intLike then x else if y == x then x
        else if (y.map SourceSem.VTy.intLike).getD false then some .int else none
      | none => none) := by
  cases left <;> cases right <;> simp only [SourceSem.VTy.intLike,Option.map_some,
    Option.getD_some,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
  all_goals first | constructor | split <;> constructor

-- The cost pass measures the bare arms with flat permission consumed.
-- The lexical pass enters a second node only on the else side.
theorem ReadAt.conditional
    (ihG : ReadAt mode ctx l env table n m false g)
    (ihA : ReadAt mode ctx l env table n m false a)
    (ihB : ReadAt mode ctx l env table (n-1) m false b) :
    ReadAt mode ctx l env table (n+1) (m+1) flat (Flat.branch g a b p q r sp) := by
  intro s ρ v size fields lex cost h
  by_cases shared : Machine.shared l (Flat.names env.vars) (Flat.branch g a b p q r sp) = true
  · exact ReadAt.shared shared fields lex cost h
  simp only [Flat.branch,Lex.resolve,bind,Option.bind_eq_some_iff,guard_ok,
    Option.pure_def,Option.some.injEq] at lex
  obtain ⟨gv,hg,_,kg,x,hx,y,hy,_,eq,rfl⟩ := lex
  obtain ⟨u,hu,ku⟩ := tailRead hx
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Lex.resolve] at hy
    obtain ⟨z,hz,kz⟩ := tailRead hy
    simp only [Flat.branch,measure,guard_ok,bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at cost
    obtain ⟨_,_,c,hc,i,hi,j,hj,rfl⟩ := cost
    have guardRead := ihG fields hg hc h
    have left := ihA fields hu hi h
    have right := ihB fields hz hj h
    rw [eq_of_beq kg] at guardRead
    rw [ku] at left
    rw [kz,← eq_of_beq eq] at right
    refine ⟨.inl rfl,?_⟩
    intro d hd w nw
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
    obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
    obtain ⟨tg,rg,guarded⟩ := guardRead.2 d (by omega) none (by decide)
    obtain ⟨ta,ra,yes⟩ := left.2 d (by omega) w nw
    obtain ⟨tb,rb,no⟩ := right.2 d (by omega) w nw
    refine ⟨.select tg ta tb,?_,?_,fun _ _ => rfl,.inl rfl,?_,
      fun xs => Flat.select_runs (guarded.run xs) (yes.run xs) (no.run xs)⟩
    · rw [Flat.branch_read nw rg ra rb]
      simp [Flat.useInline,shared]
    · intro fuel room
      simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at room
      obtain ⟨fuel,rfl⟩ : ∃ i, fuel = i+2 := ⟨fuel-2,by omega⟩
      have closed := closedArm hi (fuel+1)
      rw [Flat.branch,SourceSem.tyOf]
      simp only [closed,Bool.false_eq_true,ite_false,List.foldl_nil]
      exact joined (yes.known (fuel+1) (by omega)) (no.known fuel (by omega))
    · intro Γ scope Φ
      obtain ⟨_,eg,⟨pg⟩⟩ := guarded.proof scope Φ
      obtain ⟨t,ea,⟨pa⟩⟩ := yes.proof scope Φ
      obtain ⟨_,eb,⟨pb⟩⟩ := no.proof scope Φ
      cases Option.some.inj eg
      cases Option.some.inj (ea.symm.trans eb)
      exact ⟨t,ea,⟨.select pg pa pb⟩⟩

end B1.V1.Receiver
