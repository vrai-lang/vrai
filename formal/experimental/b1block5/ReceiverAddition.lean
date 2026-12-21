import ReceiverField
import FlatArithmetic

namespace B1.V1.Receiver
open Surface Strict
open F0029 hiding Term
open Machine (Term)

variable {mode : Mode} {bs : Lex.Names} {ctx : SourceSem.Ctx} {l : Machine.Layout}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {a b : Expr} {u v : Size}
  {left right : Term}

private theorem room {n} (hn : 2 * (node [u,v]).expanded ≤ n) :
    ∃ m, n = m+1 ∧ 2 * u.expanded ≤ m ∧ 2 * v.expanded ≤ m := by
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hn
  exact ⟨n-1,by omega,by omega,by omega⟩

-- Each child may itself fault. A first fault consumes no right-hand
-- success hypothesis. An exhausted evaluation has no Related constructor.
theorem Result.add (x : Result mode bs ctx l s ρ a .int u left)
    (y : Result mode bs ctx l s ρ b .int v right) (sp : Span) :
    Result mode bs ctx l s ρ (.mk (.binary .add a b) sp) .int (node [u,v])
      (.add left right) := by
  constructor
  · intro n hn
    obtain ⟨m,rfl,ha,hb⟩ := room hn
    rw [SourceSem.tyOf]
    simp only [beq_eq_false_iff_ne.mpr (x.known m ha).integer.2,
      beq_eq_false_iff_ne.mpr (y.known m hb).integer.2,Bool.or_self,Bool.false_and,
      Bool.false_eq_true,ite_false]
    exact .int
  · intros; rfl
  · exact .inl rfl
  · intro Γ scope Φ
    obtain ⟨t,ht,⟨p⟩⟩ := x.proof scope Φ
    obtain ⟨w,hw,⟨q⟩⟩ := y.proof scope Φ
    cases Option.some.inj ht
    cases Option.some.inj hw
    exact ⟨.int,rfl,⟨.add p q⟩⟩
  · intro xs n hn depth δ
    obtain ⟨m,rfl,ha,hb⟩ := room hn
    have ca := x.run xs m ha depth δ
    have cb := y.run xs m hb depth δ
    rw [SourceSem.eval,Term.evalIn]
    simp only [SourceSem.support]
    generalize SourceSem.eval m ctx s a = sa, left.evalIn depth δ (stage ρ xs) = va at ca ⊢
    generalize SourceSem.eval m ctx s b = sb, right.evalIn depth δ (stage ρ xs) = vb at cb ⊢
    cases ca with
    | fault => exact .fault
    | ok sa =>
      cases sa with
      | int i =>
        cases cb with
        | fault => exact .fault
        | ok sb => cases sb with | int j => exact Flat.checked (i+j)

-- The source rejects set difference here only after identifying an
-- integer operand. Recover this information from the left child.
theorem Result.sub (x : Result mode bs ctx l s ρ a .int u left)
    (y : Result mode bs ctx l s ρ b .int v right) (sp : Span) :
    Result mode bs ctx l s ρ (.mk (.binary .sub a b) sp) .int (node [u,v])
      (.sub left right) := by
  constructor
  · intro n hn
    obtain ⟨m,rfl,ha,hb⟩ := room hn
    rw [SourceSem.tyOf]
    simp only [(x.known m ha).integer.1,Bool.true_or,ite_true]
    exact .int
  · intro n hn
    have ha : 2 * u.expanded ≤ n := by
      obtain ⟨m,eq,ok,_⟩ := room hn
      omega
    simp only [SourceSem.support,(x.known n ha).integer.1,Bool.true_or,ite_true]
  · rw [Machine.hint]
    exact x.hint
  · intro Γ scope Φ
    obtain ⟨t,ht,⟨p⟩⟩ := x.proof scope Φ
    obtain ⟨w,hw,⟨q⟩⟩ := y.proof scope Φ
    cases Option.some.inj ht
    cases Option.some.inj hw
    exact ⟨.int,rfl,⟨.sub p q⟩⟩
  · intro xs n hn depth δ
    obtain ⟨m,rfl,ha,hb⟩ := room hn
    have ca := x.run xs m ha depth δ
    have cb := y.run xs m hb depth δ
    rw [SourceSem.eval,Term.evalIn]
    simp only [SourceSem.support,(x.known m ha).integer.1,Bool.true_or,ite_true]
    generalize SourceSem.eval m ctx s a = sa, left.evalIn depth δ (stage ρ xs) = va at ca ⊢
    generalize SourceSem.eval m ctx s b = sb, right.evalIn depth δ (stage ρ xs) = vb at cb ⊢
    cases ca with
    | fault => exact .fault
    | ok sa =>
      cases sa with
      | int i =>
        cases cb with
        | fault => exact .fault
        | ok sb => cases sb with | int j => exact Flat.checked (i-j)

end B1.V1.Receiver
