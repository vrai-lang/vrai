import FlatLeaf

namespace B1.V1.Flat
open Surface F0029 Strict
open Machine (visit Shape operandHint)

variable {bs : Lex.Names} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {l : Machine.Layout}
    {ctx : SourceSem.Ctx} {a b : Expr} {u v : Size} {sp : Span}

private theorem room {n} (hn : 2 * (node [u,v]).expanded ≤ n) :
    ∃ m, n = m+1 ∧ 2 * u.expanded ≤ m ∧ 2 * v.expanded ≤ m := by
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hn
  exact ⟨n-1,by omega,by omega,by omega⟩

private theorem visits {d} (hd : (node [u,v]).height ≤ d) :
    ∃ m, d = m+1 ∧ u.height ≤ m ∧ v.height ≤ m := by
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
  exact ⟨d-1,by omega,by omega,by omega⟩

theorem checked (z : Int) : Related .int (SourceSem.checked z) (Raw.literal z) := by
  by_cases fit : -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807
  · simp [SourceSem.checked,SourceSem.inRange,SourceSem.minI64,SourceSem.maxI64,Raw.literal,fit]
    exact .ok (.int z)
  · have bad : SourceSem.inRange z ≠ true :=
      fun h => fit (And.imp of_decide_eq_true of_decide_eq_true (Bool.and_eq_true_iff.mp h))
    simp only [SourceSem.checked,Raw.literal,bad,fit,ite_false]
    exact .fault

private theorem operand (h : Hint .int (Machine.hint l a)) :
    operandHint l a ≠ some Shape.nat := by
  rw [operandHint]
  split
  · decide
  · exact h.safe.1

private theorem sub_read {d recv xs w ta tb} (nw : w ≠ some Shape.nat)
    (left : visit d l recv xs (operandHint l b) a = some ta)
    (right : visit d l recv xs (operandHint l a) b = some tb)
    (hint : Hint .int (Machine.hint l a)) (scalar : ∀ ys p, b ≠ .mk (.set ys) p) :
    visit (d+1) l recv xs w (.mk (.binary .sub a b) sp) = some (.sub ta tb) := by
  rw [visit]
  simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,left,right,
    bind,Option.bind_some,Option.pure_def]
  rcases hint with eq | eq <;> rw [eq] <;> simp only [shapeOf] <;>
    split <;> first | rfl | exact False.elim (scalar _ _ rfl)

theorem subtraction (x : Derived bs s ρ l ctx a .int u) (y : Derived bs s ρ l ctx b .int v) :
    Derived bs s ρ l ctx (.mk (.binary .sub a b) sp) .int (node [u,v]) := by
  refine ⟨?_,fun n => by cases n <;> rfl,(by intro _ _ h; cases h),?_,?_,?_⟩
  · intro n hn
    obtain ⟨m,rfl,ha,_⟩ := room hn
    rw [SourceSem.tyOf]
    simp only [(x.known m ha).integer.1,Bool.true_or,ite_true]
    exact .int
  · rw [Machine.hint]
    exact x.hint
  · intro h; contradiction
  · intro d hd recv w nw
    obtain ⟨d,rfl,da,db⟩ := visits hd
    obtain ⟨ta,ra,pa,ea⟩ := x.read d da recv _ (operand y.hint)
    obtain ⟨tb,rb,pb,eb⟩ := y.read d db recv _ (operand x.hint)
    refine ⟨_,sub_read nw ra rb x.hint y.scalar,?_,?_⟩
    · intro Γ align Φ
      obtain ⟨l⟩ := pa.get (Φ := Φ) (t := .int) align rfl
      obtain ⟨r⟩ := pb.get (Φ := Φ) (t := .int) align rfl
      exact ⟨.int,rfl,⟨.sub l r⟩⟩
    intro n hn depth δ
    obtain ⟨m,rfl,ha,hb⟩ := room hn
    have ca := ea m ha depth δ
    have cb := eb m hb depth δ
    rw [SourceSem.eval,Machine.Term.evalIn]
    simp only [SourceSem.support,(x.known m ha).integer.1,Bool.true_or,ite_true]
    generalize SourceSem.eval m ctx s a = sa, ta.evalIn depth δ ρ = va at ca ⊢
    generalize SourceSem.eval m ctx s b = sb, tb.evalIn depth δ ρ = vb at cb ⊢
    cases ca with
    | fault => exact .fault
    | ok sa =>
      cases sa with
      | int i =>
        cases cb with
        | fault => exact .fault
        | ok sb => cases sb with | int j => exact checked (i-j)

theorem less (x : Derived bs s ρ l ctx a .int u) (y : Derived bs s ρ l ctx b .int v) :
    Derived bs s ρ l ctx (.mk (.binary .lt a b) sp) .flag (node [u,v]) := by
  refine ⟨?_,fun n => by cases n <;> rfl,(by intro _ _ h; cases h),.inl rfl,?_,?_⟩
  · intro n hn
    obtain ⟨_,rfl,_⟩ := room hn
    exact .flag
  · intro h; contradiction
  · intro d hd recv w nw
    obtain ⟨d,rfl,da,db⟩ := visits hd
    obtain ⟨ta,ra,pa,ea⟩ := x.read d da recv (some .int) (by decide)
    obtain ⟨tb,rb,pb,eb⟩ := y.read d db recv (some .int) (by decide)
    refine ⟨.lt ta tb,?_,?_,?_⟩
    · rw [visit]
      simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,ra,rb] <;> rfl
    · intro Γ align Φ
      obtain ⟨l⟩ := pa.get (Φ := Φ) (t := .int) align rfl
      obtain ⟨r⟩ := pb.get (Φ := Φ) (t := .int) align rfl
      exact ⟨.bool,rfl,⟨.lt l r⟩⟩
    intro n hn depth δ
    obtain ⟨m,rfl,ha,hb⟩ := room hn
    have ca := ea m ha depth δ
    have cb := eb m hb depth δ
    rw [SourceSem.eval,Machine.Term.evalIn]
    simp only [SourceSem.support]
    generalize SourceSem.eval m ctx s a = sa, ta.evalIn depth δ ρ = va at ca ⊢
    generalize SourceSem.eval m ctx s b = sb, tb.evalIn depth δ ρ = vb at cb ⊢
    cases ca with
    | fault => exact .fault
    | ok sa =>
      cases sa with
      | int i =>
        cases cb with
        | fault => exact .fault
        | ok sb => cases sb with | int j => exact .ok (.flag (decide (i < j)))

end B1.V1.Flat
