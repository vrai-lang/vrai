import ScalarComposition

namespace B1.V1.Receiver
open Surface F0029 Strict
open Machine (operandHint)

variable {mode : Mode} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {table : Table} {n m : Nat} {flat : Bool} {a b : Expr} {sp : Span}

theorem ReadAt.negate (child : ReadAt mode ctx l env table n m flat a) :
    ReadAt mode ctx l env table (n+1) (m+1) flat (.mk (.unary .not a) sp) := by
  intro s ρ v q fields lex cost rel
  simp only [Lex.resolve,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at lex
  obtain ⟨x,hx,_,kind,rfl⟩ := lex
  simp only [measure,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cost
  obtain ⟨u,fee,rfl⟩ := cost
  have next := child fields hx fee rel
  rw [eq_of_beq kind] at next ⊢
  refine ⟨.inl rfl,?_⟩
  intro d hd w nw
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
  obtain ⟨j,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
  obtain ⟨t,read,r⟩ := next.2 j (by omega) none (by decide)
  refine ⟨.negate t,?_,?_,fun _ _ => rfl,.inl rfl,?_,?_⟩
  · rw [Machine.visit]
    simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,read] <;> rfl
  · intro fuel room
    cases fuel with
    | zero => change 2 * (1 + _) ≤ 0 at room; omega
    | succ => exact .flag
  · intro Γ scope Φ
    obtain ⟨_,eq,⟨ev⟩⟩ := r.proof scope Φ
    cases Option.some.inj eq
    exact ⟨.bool,rfl,⟨.negate ev⟩⟩
  · intro xs fuel room depth δ
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at room
    obtain ⟨i,rfl⟩ : ∃ i, fuel = i+1 := ⟨fuel-1,by omega⟩
    have run := r.run xs i (by omega) depth δ
    rw [SourceSem.eval,Machine.Term.evalIn]
    simp only [SourceSem.support]
    generalize SourceSem.eval i ctx s a = sa, t.evalIn depth δ (stage ρ xs) = va at run ⊢
    cases run with
    | fault => exact .fault
    | ok same => cases same with | flag x => exact .ok (.flag (!x))

private theorem scalarEq {k x y u v} (left : Same k x u) (right : Same k y v) :
    decide (x = y) = decide (u = v) := by
  cases left <;> cases right <;> simp

private def test (op : BinaryOp) (x y : Machine.Term) :=
  if op == .ne then Machine.Term.negate (.eq x y) else Machine.Term.eq x y

private theorem compareRuns {op s ρ k u v ta tb}
    (which : op = BinaryOp.eq ∨ op = .ne)
    (left : Flat.Runs ctx s ρ a k u ta) (right : Flat.Runs ctx s ρ b k v tb) :
    Flat.Runs ctx s ρ (.mk (.binary op a b) sp) .flag (node [u,v]) (test op ta tb) := by
  intro fuel room depth δ
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at room
  obtain ⟨i,rfl⟩ : ∃ i, fuel = i+1 := ⟨fuel-1,by omega⟩
  have ha := left i (by omega) depth δ
  have hb := right i (by omega) depth δ
  rcases which with rfl | rfl <;> rw [SourceSem.eval] <;>
    simp only [SourceSem.support,test,show (BinaryOp.eq == BinaryOp.ne) = false by rfl,
      show (BinaryOp.ne == BinaryOp.ne) = true by rfl,Bool.false_eq_true,ite_false,ite_true,Machine.Term.evalIn] <;>
    generalize SourceSem.eval i ctx s a = sa, ta.evalIn depth δ ρ = va at ha ⊢ <;>
    generalize SourceSem.eval i ctx s b = sb, tb.evalIn depth δ ρ = vb at hb ⊢
  all_goals
    cases ha with
    | fault => exact .fault
    | ok x =>
      cases hb with
      | fault => exact .fault
      | ok y =>
        have eq := scalarEq x y
        first
        | rw [← eq]; exact .ok (.flag _)
        | simp only [ne_eq,decide_not,← eq]; exact .ok (.flag _)

theorem ReadAt.compare {op} (which : op = BinaryOp.eq ∨ op = .ne)
    (ihA : ReadAt mode ctx l env table n m flat a)
    (ihB : ReadAt mode ctx l env table n m flat b) :
    ReadAt mode ctx l env table (n+1) (m+1) flat (.mk (.binary op a b) sp) := by
  intro s ρ v q fields lex cost rel
  simp only [Lex.resolve,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at lex
  obtain ⟨x,hx,y,hy,k,hit,rfl⟩ := lex
  have kinds : x.kind = y.kind ∧ k = .flag := by
    generalize x.kind = i, y.kind = j at hit ⊢
    rcases which with rfl | rfl <;> cases i <;> cases j <;>
      first | contradiction | cases hit; exact ⟨rfl,rfl⟩
  obtain ⟨eq,rfl⟩ := kinds
  simp only [measure,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cost
  obtain ⟨_,_,u,ca,v,cb,rfl⟩ := cost
  have left := ihA fields hx ca rel
  have right := ihB fields hy cb rel
  rw [eq] at left
  have hint : Hint .flag (Machine.hint l (.mk (.binary op a b) sp)) := by
    rcases which with rfl | rfl <;> exact .inl rfl
  refine ⟨hint,?_⟩
  intro d hd w nw
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
  obtain ⟨j,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
  have safe (e) : operandHint l e ≠ some .nat := by
    unfold operandHint
    split <;> first | decide | assumption
  obtain ⟨ta,ra,r⟩ := left.2 j (by omega) _ (safe b)
  obtain ⟨tb,rb,t⟩ := right.2 j (by omega) _ (safe a)
  refine ⟨test op ta tb,?_,?_,?_,hint,?_,fun xs => compareRuns which (r.run xs) (t.run xs)⟩
  · rcases which with rfl | rfl <;> rw [Machine.visit] <;>
      simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,ra,rb] <;> rfl
  · intro fuel room
    cases fuel with
    | zero => change 2 * (1 + _) ≤ 0 at room; omega
    | succ => rcases which with rfl | rfl <;> exact .flag
  · rcases which with rfl | rfl <;> exact fun _ _ => rfl
  · intro Γ scope Φ
    obtain ⟨_,e1,⟨p⟩⟩ := r.proof scope Φ
    obtain ⟨_,e2,⟨q⟩⟩ := t.proof scope Φ
    cases Option.some.inj (e1.symm.trans e2)
    refine ⟨.bool,rfl,?_⟩
    rcases which with rfl | rfl
    · exact ⟨.eq p q⟩
    · exact ⟨.negate (.eq p q)⟩

end B1.V1.Receiver
