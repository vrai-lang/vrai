import ScalarPrefix

namespace B1.V1.Receiver
open Surface F0029 Strict

variable {mode : Mode} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {table : Table} {pre : List Pass.Entry} {u : Leaf.Site} {n m : Nat} {flat : Bool}
    {a b : Expr} {sp : Span}

-- Calls are ordinary children. The smaller traversals of the actuals
-- see the caller's tables, including helpers declared after the callee.
theorem ReadAt.call (lib : Prefix ctx l env table pre)
    (parts : ∀ arg ∈ u.args, ReadAt mode ctx l env table n m flat (SourceSem.argValue arg)) :
    ReadAt mode ctx l env table (n+1) (m+1) flat u.expr := by
  intro s ρ v q fields lex cost rel
  obtain ⟨_,_,_,_,_,_,_,_,link⟩ := lib.select (u := u) lex
  have one {d w} := invokeAt (d := d) (w := w) link fields lex cost parts rel
  constructor
  · obtain ⟨_,seen⟩ := one (d := q.height) (Nat.le_succ _) (w := none) (by decide)
    exact (seen.uniform rel).hint
  · intro d room w safe
    cases d with
    | zero =>
      rw [Leaf.Site.expr,measure] at cost
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cost
      obtain ⟨_,_,_,_,rfl⟩ := cost
      change 1 + _ ≤ 0 at room
      omega
    | succ d =>
      obtain ⟨t,seen⟩ := one room safe
      exact ⟨t,seen.visit,seen.uniform rel⟩

-- Comparisons share the same two-child rule as arithmetic, but have
-- fixed integer operand requests and a Boolean result.
theorem ReadAt.less
    (ihA : ReadAt mode ctx l env table n m flat a)
    (ihB : ReadAt mode ctx l env table n m flat b) :
    ReadAt mode ctx l env table (n+1) (m+1) flat (.mk (.binary .lt a b) sp) := by
  intro s ρ v q fields lex cost rel
  simp only [Lex.resolve,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at lex
  obtain ⟨x,hx,y,hy,k,op,rfl⟩ := lex
  have kinds : x.kind = .int ∧ y.kind = .int ∧ k = .flag := by
    generalize x.kind = i, y.kind = j at op ⊢
    cases i <;> cases j <;> first | contradiction | cases op; exact ⟨rfl,rfl,rfl⟩
  obtain ⟨ka,kb,rfl⟩ := kinds
  simp only [measure,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cost
  obtain ⟨_,_,u,ca,v,cb,rfl⟩ := cost
  have left := ihA fields hx ca rel
  have right := ihB fields hy cb rel
  rw [ka] at left
  rw [kb] at right
  refine ⟨.inl rfl,?_⟩
  intro d hd w nw
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
  obtain ⟨j,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
  obtain ⟨ta,ra,r⟩ := left.2 j (by omega) (some .int) (by decide)
  obtain ⟨tb,rb,t⟩ := right.2 j (by omega) (some .int) (by decide)
  refine ⟨.lt ta tb,?_,?_,fun _ _ => rfl,.inl rfl,?_,?_⟩
  · rw [Machine.visit]
    simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,ra,rb] <;> rfl
  · intro fuel room
    cases fuel with
    | zero => change 2 * (1 + _) ≤ 0 at room; omega
    | succ => exact .flag
  · intro Γ scope Φ
    obtain ⟨_,ht,⟨p⟩⟩ := r.proof scope Φ
    obtain ⟨_,hw,⟨q⟩⟩ := t.proof scope Φ
    cases Option.some.inj ht
    cases Option.some.inj hw
    exact ⟨.bool,rfl,⟨.lt p q⟩⟩
  · intro xs fuel room depth δ
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at room
    obtain ⟨j,rfl⟩ : ∃ j, fuel = j+1 := ⟨fuel-1,by omega⟩
    have ha := r.run xs j (by omega) depth δ
    have hb := t.run xs j (by omega) depth δ
    rw [SourceSem.eval,Machine.Term.evalIn]
    simp only [SourceSem.support]
    generalize SourceSem.eval j ctx s a = sa, ta.evalIn depth δ (stage ρ xs) = va at ha ⊢
    generalize SourceSem.eval j ctx s b = sb, tb.evalIn depth δ (stage ρ xs) = vb at hb ⊢
    cases ha with
    | fault => exact .fault
    | ok sa =>
      cases sa with
      | int i =>
        cases hb with
        | fault => exact .fault
        | ok sb => cases sb with | int j => exact .ok (.flag (decide (i < j)))

end B1.V1.Receiver
