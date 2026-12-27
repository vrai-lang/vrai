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
    {d} (hd : (node [u,v]).height ≤ d)
    {hint : Expr → Option Shape} (safe : ∀ e, hint e ≠ some Shape.nat) :
    ∃ j ta tb, d = j+1 ∧
      visit j l mode.recv (Flat.names bs) (hint b) a = some ta ∧
      visit j l mode.recv (Flat.names bs) (hint a) b = some tb ∧
      Result mode bs ctx l s ρ a k u ta ∧ Result mode bs ctx l s ρ b k v tb := by
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
  obtain ⟨j,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
  obtain ⟨ta,ra,pa⟩ := x j (by omega) _ (safe b)
  obtain ⟨tb,rb,pb⟩ := y j (by omega) _ (safe a)
  exact ⟨j,ta,tb,rfl,ra,rb,pa,pb⟩

private theorem visitSingle {d : Nat} {k l recv names w a ta b tb r sp}
    (safe : w ≠ some Shape.nat) (hint : Hint k (Machine.hint l a))
    (lhs : visit (d+1) l recv names none a = some ta)
    (item : visit d l recv names none b = some tb) :
    visit (d+2) l recv names w (.mk (.binary .in_ a (.mk (.set [b]) r)) sp) =
      some (.member ta (.singleton tb)) := by
  have rhs : visit (d+1) l recv names (operandHint l a) (.mk (.set [b]) r) =
      some (.singleton tb) := by
    unfold operandHint
    rcases hint with h | h
    · rw [h,visit]; simp [Machine.element,item,Machine.nonemptySet]
    · cases k <;> rw [h,visit] <;> simp [shapeOf,Machine.element,item,Machine.nonemptySet]
  rw [visit]
  simp only [beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,
    show operandHint l (.mk (.set [b]) r) = none from rfl,lhs,rhs] <;> rfl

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

private theorem visitFlagMember {d : Nat} {l recv names w a ta b tb c tc r sp}
    (safe : w ≠ some Shape.nat) (hint : Hint .flag (Machine.hint l a))
    (lhs : visit (d+1) l recv names none a = some ta)
    (first : visit d l recv names none b = some tb)
    (second : visit d l recv names none c = some tc) :
    visit (d+2) l recv names w (.mk (.binary .in_ a (.mk (.set [b,c]) r)) sp) =
      some (.member ta (.insert tb (.singleton tc))) := by
  have rhs : visit (d+1) l recv names (operandHint l a) (.mk (.set [b,c]) r) =
      some (.insert tb (.singleton tc)) := by
    unfold operandHint
    rcases hint with h | h <;> rw [h,visit] <;>
      simp [shapeOf,Machine.element,first,second,Machine.nonemptySet]
  rw [visit]
  simp only [beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,
    show operandHint l (.mk (.set [b,c]) r) = none from rfl,lhs,rhs] <;> rfl

-- Subtraction is overloaded. The left operand has an integer hint or
-- none, and a bare set literal cannot pass the scalar reader on the right.
private theorem visitSub {d recv names w ta tb sp z}
    (safe : w ≠ some Shape.nat)
    (left : visit d l recv names (operandHint l b) a = some ta)
    (right : visit d l recv names (operandHint l a) b = some tb)
    (hint : Hint .int (Machine.hint l a)) (scalar : read env table flat n b = some z) :
    visit (d+1) l recv names w (.mk (.binary .sub a b) sp) = some (.sub ta tb) := by
  have notSet : ∀ ys p, b ≠ .mk (.set ys) p := by
    intro ys p eq
    subst b
    cases n <;> contradiction
  rw [visit]
  simp only [beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,left,right,
    bind,Option.bind_some,Option.pure_def]
  rcases hint with eq | eq <;> rw [eq] <;> simp only [shapeOf] <;>
    split <;> first | rfl | exact False.elim (notSet _ _ rfl)

private theorem separate {g a b p q r sp} (l : Machine.Layout) (xs : List String)
    (h : (computed g || computed a || computed b) = true) :
    Machine.shared l xs (Flat.branch g a b p q r sp) = false := by
  have no {e} (hit : computed e = true) : Machine.shared l xs e = false := by
    unfold computed at hit
    split at hit <;> first | rfl | contradiction
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h <;> simp [Flat.branch,Machine.shared,no h]

private theorem derive
    (fields : mode.accepts env.fields env.receiver) (seed : Runtime mode env.vars ctx l s ρ)
    (ok : read env table flat n e = some (v,q)) :
    Good mode env.vars ctx l s ρ e v.kind q := by
  induction n using Nat.strongRecOn generalizing flat e v q with
  | ind n ih =>
    obtain _ | n := n
    · contradiction
    unfold read at ok
    try dsimp only at ok
    split at ok
    -- Handle special forms first, then the binary operators together.
    rotate_right 7
    · split at ok <;> try contradiction
      next bounds =>
        cases ok
        intro d hd w nw
        cases d with
        | zero => contradiction
        | succ =>
          refine ⟨_,?_,negativeResult bounds.2.1 bounds.2.2⟩
          rw [visit]
          simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false] <;> rfl
    · split at ok <;> try contradiction
      next cond =>
        have sep := (Bool.and_eq_true_iff.mp cond).2
        cases n with
        | zero => contradiction
        | succ i =>
          simp only [conditional,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
            Option.some.injEq] at ok
          obtain ⟨⟨g,c⟩,hg,_,kg,⟨x,u⟩,hx,⟨y,z⟩,hy,_,kind,eq⟩ := ok
          cases eq
          have guardRead := ih (i+1) (by omega) hg
          have yes := ih (i+1) (by omega) hx
          have no := ih i (by omega) hy
          rw [eq_of_beq kg] at guardRead
          rw [← eq_of_beq kind] at no
          intro d hd w nw
          simp only [Flat.price,node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,
            List.foldr_nil] at hd
          obtain ⟨j,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
          obtain ⟨tg,rg,pg⟩ := guardRead j (by omega) none (by decide)
          obtain ⟨ta,ra,pa⟩ := yes j (by omega) w nw
          obtain ⟨tb,rb,pb⟩ := no j (by omega) w nw
          refine ⟨.select tg ta tb,?_,conditionalResult pg pa pb hx⟩
          erw [Flat.branch_read nw rg ra rb]
          simp [Flat.useInline,separate l _ sep]
    · simp only [negate,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨⟨x,u⟩,hx,_,kind,eq⟩ := ok
      cases eq
      have ax := ih n (by omega) hx
      rw [eq_of_beq kind] at ax ⊢
      intro d hd w nw
      simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
      obtain ⟨j,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
      obtain ⟨ta,ra,pa⟩ := ax j (by omega) none (by decide)
      refine ⟨.negate ta,?_,negateResult pa⟩
      rw [visit]
      simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,ra] <;> rfl
    · cases n with
      | zero => contradiction
      | succ i =>
        simp only [singleMembership,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
          Option.some.injEq] at ok
        obtain ⟨⟨x,u⟩,hx,⟨y,z⟩,hy,_,kind,eq⟩ := ok
        cases eq
        have ax := ih (i+1) (by omega) hx
        have right := ih i (by omega) hy
        rw [← eq_of_beq kind] at right
        intro d hd w nw
        simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
        obtain ⟨j,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
        obtain ⟨ta,ra,pa⟩ := ax (j+1) (by omega) none (by decide)
        obtain ⟨tb,rb,pb⟩ := right j (by omega) none (by decide)
        exact ⟨_,visitSingle nw pa.hint ra rb,singleResult pa pb⟩
    · split at ok <;> try contradiction
      simp only [membership,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨⟨x,u⟩,hx,_,kx,_,hi,_,hj,eq⟩ := ok
      cases eq
      have ax := ih n (by omega) hx
      have kx := eq_of_beq kx
      rw [kx] at ax
      intro d hd w nw
      simp only [pairSize,leaf,node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,
        List.foldr_nil] at hd
      obtain ⟨j,rfl⟩ : ∃ j, d = j+3 := ⟨d-3,by omega⟩
      obtain ⟨ta,ra,pa⟩ := ax (j+2) (by omega) none (by decide)
      exact ⟨_,visitMember nw pa.hint ra,memberResult pa hi hj⟩
    · cases n with
      | zero => contradiction
      | succ i =>
        simp only [flagMembership,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
          Option.some.injEq] at ok
        obtain ⟨⟨x,u⟩,hx,⟨y,v⟩,hy,⟨z,o⟩,hz,_,kx,_,ky,_,kz,eq⟩ := ok
        cases eq
        have ax := ih (i+1) (by omega) hx
        have by' := ih i (by omega) hy
        have cz := ih i (by omega) hz
        rw [eq_of_beq kx] at ax
        rw [eq_of_beq ky] at by'
        rw [eq_of_beq kz] at cz
        intro d hd w nw
        simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd
        obtain ⟨j,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
        obtain ⟨ta,ra,pa⟩ := ax (j+1) (by omega) none (by decide)
        obtain ⟨tb,rb,pb⟩ := by' j (by omega) none (by decide)
        obtain ⟨tc,rc,pc⟩ := cz j (by omega) none (by decide)
        exact ⟨_,visitFlagMember nw pa.hint ra rb rc,flagMemberResult pa pb pc⟩
    · simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,hc,x,lex,z,cost,eq⟩ := ok
      cases eq
      exact (coreDerives hc fields lex cost seed).2
    all_goals
      try
        simp only [equality,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
          Option.some.injEq] at ok
        obtain ⟨⟨x,u⟩,hx,⟨y,z⟩,hy,_,kind,eq⟩ := ok
        cases eq
        have ax := ih n (by omega) hx
        have right := ih n (by omega) hy
        rw [← eq_of_beq kind] at right
        intro d hd w nw
        obtain ⟨j,ta,tb,rfl,ra,rb,pa,pb⟩ :=
          children ax right hd (hint := operandHint l) (safeHint l)
        first
        | refine ⟨.eq ta tb,?_,(equalityResult pa pb).1⟩
        | refine ⟨.negate (.eq ta tb),?_,(equalityResult pa pb).2⟩
        rw [visit]
        simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,ra,rb] <;> rfl
    all_goals
      simp only [binary,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨⟨x,u⟩,hx,⟨y,z⟩,hy,_,kx,_,ky,eq⟩ := ok
      cases eq
      have ax := ih n (by omega) hx
      have right := ih n (by omega) hy
      have kx := eq_of_beq kx
      have ky := eq_of_beq ky
      rw [kx] at ax
      rw [ky] at right
      intro d hd w nw
      -- The producer requests integers on both sides of <. Other
      -- operators infer each operand's hint from its sibling.
      first
      | obtain ⟨j,ta,tb,rfl,ra,rb,pa,pb⟩ :=
          children ax right hd (hint := fun _ => some .int) (by intro; decide)
        refine ⟨.lt ta tb,?_,comparisonResult .lt pa pb⟩
      | obtain ⟨j,ta,tb,rfl,ra,rb,pa,pb⟩ :=
          children ax right hd (hint := operandHint l) (safeHint l)
        first
        | refine ⟨.lt tb ta,?_,comparisonResult .gt pa pb⟩
        | refine ⟨.negate (.lt ta tb),?_,comparisonResult .ge pa pb⟩
        | refine ⟨.negate (.lt tb ta),?_,comparisonResult .le pa pb⟩
        | refine ⟨.add ta tb,?_,pa.add pb _⟩
        | exact ⟨.sub ta tb,visitSub nw ra rb pa.hint hy,pa.sub pb _⟩
        | refine ⟨.times ta tb,?_,arithmeticResult .mul pa pb⟩
        | refine ⟨.quot ta tb,?_,arithmeticResult .div pa pb⟩
        | refine ⟨.rem ta tb,?_,arithmeticResult .rem pa pb⟩
        | refine ⟨.conj ta tb,?_,shortCircuitResult .and pa pb⟩
        | refine ⟨.disj ta tb,?_,shortCircuitResult .or pa pb⟩
        | refine ⟨.implies ta tb,?_,shortCircuitResult .implies pa pb⟩
    all_goals
      rw [visit]
      simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,ra,rb]
      -- Only <= also inspects the left operand for set inclusion.
      first | rfl | rcases pa.hint with h | h <;> rw [h] <;> rfl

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
