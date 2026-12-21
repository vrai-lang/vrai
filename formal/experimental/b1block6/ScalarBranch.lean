import ScalarCoverage

namespace B1.V1.Receiver
open Surface F0029 Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {table : Table} {n m : Nat} {flat : Bool} {g a b : Expr} {p q r sp : Span}

theorem ReadAt.block (cover : supported (n+1) (Flat.wrap a p sp) = true)
    (ih : ReadAt cs ctx l env table n m flat a) :
    ReadAt cs ctx l env table (n+1) (m+1) flat (Flat.wrap a p sp) := by
  intro s ρ σ v size fields lex cost h
  by_cases shared : Machine.shared l (Flat.names env.vars) (Flat.wrap a p sp) = true
  · exact Derives.flat (sharedSlice cover shared) fields lex cost h
  rw [Flat.wrap,Lex.resolve] at lex
  obtain ⟨u,hu,ku⟩ := tailRead lex
  simp [Flat.wrap,measure,B1.V1.block,guard] at cost
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at cost
  obtain ⟨fee,paid,rfl⟩ := cost
  rw [← ku]
  refine ⟨.inl rfl,?_⟩
  intro d hd w nw
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
  obtain ⟨j,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
  obtain ⟨t,hit,res⟩ := (ih fields hu paid h).2 j (by omega) w nw
  refine ⟨t,?_,?_,fun _ _ => rfl,.inl rfl,res.proof,?_⟩
  · rw [Flat.wrap,Machine.visit]
    unfold Flat.wrap at shared
    simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,shared]
    simp [Machine.localBindings,hit]
  · intro i room
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at room
    obtain ⟨i,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
    exact res.known i (by omega)
  · intro xs i room depth δ
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at room
    obtain ⟨i,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
    exact res.run xs i (by omega) depth δ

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
    (cover : supported (n+1) (Flat.branch g a b p q r sp) = true)
    (ihG : ReadAt cs ctx l env table n m false g)
    (ihA : ReadAt cs ctx l env table n m false a)
    (ihB : ReadAt cs ctx l env table (n-1) m false b) :
    ReadAt cs ctx l env table (n+1) (m+1) flat (Flat.branch g a b p q r sp) := by
  intro s ρ σ v size fields lex cost h
  by_cases shared : Machine.shared l (Flat.names env.vars) (Flat.branch g a b p q r sp) = true
  · exact Derives.flat (sharedSlice cover shared) fields lex cost h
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
      rw [Flat.branch,supported] at cover
      have closed := contextFree (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp cover).1).2 (fuel+1)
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
