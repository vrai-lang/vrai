import ScalarPair

namespace B1.V1.Receiver.Extension
open Surface F0029 Strict
open Machine (visit operandHint Shape)

variable {mode : Mode} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {table : Table} {flat : Bool} {e a b : Expr}
    {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {bs : Lex.Names}
    {n : Nat} {v : Lex.Value} {q : Size}

def Good (mode : Mode) (bs : Lex.Names) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (s : SourceSem.Env) (ρ : TypedTLA.ValEnv) (e : Expr) (k : Lex.Kind) (q : Size) :=
  ∀ d, q.height ≤ d → ∀ w, w ≠ some Shape.nat →
    ∃ t, visit d l mode.recv (Flat.names bs) w e = some t ∧ Result mode bs ctx l s ρ e k q t

private theorem safeHint (l e) : operandHint l e ≠ some Shape.nat := by
  unfold operandHint
  split <;> first | decide | assumption

private theorem children {k u v}
    (x : Good mode bs ctx l s ρ a k u) (y : Good mode bs ctx l s ρ b k v)
    {d} (hd : (node [u,v]).height ≤ d) :
    ∃ j ta tb, d = j+1 ∧
      visit j l mode.recv (Flat.names bs) (operandHint l b) a = some ta ∧
      visit j l mode.recv (Flat.names bs) (operandHint l a) b = some tb ∧
      Result mode bs ctx l s ρ a k u ta ∧ Result mode bs ctx l s ρ b k v tb := by
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
  obtain ⟨j,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
  obtain ⟨ta,ra,pa⟩ := x j (by omega) _ (safeHint l b)
  obtain ⟨tb,rb,pb⟩ := y j (by omega) _ (safeHint l a)
  exact ⟨j,ta,tb,rfl,ra,rb,pa,pb⟩

private theorem visitMember {d : Nat} {l recv names w a ta i j p q r sp}
    (safe : w ≠ some Shape.nat) (hint : Hint .int (Machine.hint l a))
    (lhs : visit (d+2) l recv names none a = some ta) :
    visit (d+3) l recv names w (.mk (.binary .in_ a (pair i j p q r)) sp) =
      some (.member ta (pairTerm i j p q)) := by
  have rhs : visit (d+2) l recv names (operandHint l a) (pair i j p q r) =
      some (pairTerm i j p q) := by
    unfold operandHint
    rcases hint with h | h <;> rw [h] <;> rfl
  rw [visit]
  simp only [beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,
    show operandHint l (pair i j p q r) = none from rfl,lhs,rhs] <;> rfl

private theorem derive
    (fields : mode.accepts env.fields env.receiver) (seed : Runtime mode env.vars ctx l s ρ)
    (ok : read env table flat n e = some (v,q)) :
    Good mode env.vars ctx l s ρ e v.kind q := by
  induction n generalizing e v q with
  | zero => contradiction
  | succ n ih =>
    rw [read] at ok
    try dsimp only at ok
    split at ok
    · simp only [binary,bind,Option.bind_eq_some_iff,guard_ok,decide_eq_true_eq,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨⟨x,u⟩,hx,⟨y,z⟩,hy,_,⟨kx,ky⟩,eq⟩ := ok
      cases eq
      have ax := ih hx
      have right := ih hy
      change x.kind = .int at kx
      change y.kind = .int at ky
      rw [kx] at ax
      rw [ky] at right
      intro d hd w nw
      obtain ⟨j,ta,tb,rfl,ra,rb,pa,pb⟩ := children ax right hd
      refine ⟨.rem ta tb,?_,remResult pa pb⟩
      rw [visit]
      simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,ra,rb] <;> rfl
    · simp only [binary,bind,Option.bind_eq_some_iff,guard_ok,decide_eq_true_eq,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨⟨x,u⟩,hx,⟨y,z⟩,hy,_,⟨kx,ky⟩,eq⟩ := ok
      cases eq
      have ax := ih hx
      have right := ih hy
      change x.kind = .flag at kx
      change y.kind = .flag at ky
      rw [kx] at ax
      rw [ky] at right
      intro d hd w nw
      obtain ⟨j,ta,tb,rfl,ra,rb,pa,pb⟩ := children ax right hd
      refine ⟨.conj ta tb,?_,andResult pa pb⟩
      rw [visit]
      simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,ra,rb] <;> rfl
    · split at ok <;> try contradiction
      simp only [membership,bind,Option.bind_eq_some_iff,guard_ok,decide_eq_true_eq,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨⟨x,u⟩,hx,_,⟨kx,hi,hj⟩,eq⟩ := ok
      cases eq
      have ax := ih hx
      change x.kind = .int at kx
      rw [kx] at ax
      intro d hd w nw
      simp only [pairSize,leaf,node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,
        List.foldr_nil] at hd
      obtain ⟨j,rfl⟩ : ∃ j, d = j+3 := ⟨d-3,by omega⟩
      obtain ⟨ta,ra,pa⟩ := ax (j+2) (by omega) none (by decide)
      exact ⟨_,visitMember nw pa.hint ra,memberResult pa hi hj⟩
    · simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,hc,x,lex,z,cost,eq⟩ := ok
      cases eq
      exact (coreDerives hc fields lex cost seed).2

theorem compile
    (fields : mode.accepts env.fields env.receiver) (seed : Runtime mode env.vars ctx l s ρ)
    (ok : read env table flat n e = some (v,q)) {d w}
    (room : q.height ≤ d) (safe : w ≠ some Shape.nat) :
    ∃ t, Emitted mode ctx l env.vars e v.kind q d w t := by
  obtain ⟨t,hit,r⟩ := derive fields seed ok d room w safe
  refine ⟨t,hit,fun scope Φ => r.infer scope Φ,?_⟩
  intro s' ρ' h
  obtain ⟨_,hit',res⟩ := derive fields h ok d room w safe
  cases Option.some.inj (hit.symm.trans hit')
  exact res

end B1.V1.Receiver.Extension
