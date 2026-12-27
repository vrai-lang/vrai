import SharedRead

/- F0029 CP1. Consumers can use this expression reader without replacing
   the pinned B1 classifier. No machine output enters admission. -/
namespace B1.V1.Receiver.Extension
open Surface F0029 Strict

abbrev Reading := Lex.Value × Size

def binary (k out : Lex.Kind) (x y : Option Reading) : Option Reading := do
  let a ← x
  let b ← y
  guard (a.1.kind == k)
  guard (b.1.kind == k)
  return (⟨out,a.1.uses ++ b.1.uses⟩,node [a.2,b.2])

def equality (x y : Option Reading) : Option Reading := do
  let a ← x
  let b ← y
  guard (a.1.kind == b.1.kind)
  return (⟨.flag,a.1.uses ++ b.1.uses⟩,node [a.2,b.2])

def negate (x : Option Reading) : Option Reading := do
  let a ← x
  guard (a.1.kind == .flag)
  return (a.1,node [a.2])

def singleMembership (x y : Option Reading) : Option Reading := do
  let a ← x
  let b ← y
  guard (a.1.kind == b.1.kind)
  return (⟨.flag,a.1.uses ++ b.1.uses⟩,node [a.2,node [b.2]])

def pairSize := node [leaf,leaf]

-- A local can carry a range type. The source needs identical element
-- types to infer the set type, so only use forms that cannot return a range.
def plainInt : Expr → Bool
  | .mk (.if_ _ (.mk [] a _) (some b)) _ => plainInt a || plainInt b
  | .mk (.block (.mk [] a _)) _ => plainInt a
  | .mk (.int _) _ | .mk (.unary .neg _) _ => true
  | .mk (.binary .add ..) _ | .mk (.binary .sub ..) _ | .mk (.binary .mul ..) _
  | .mk (.binary .div ..) _ | .mk (.binary .rem ..) _ => true
  | _ => false

-- A conditional retains a range only when both arms have that same range.
-- A statement-free block leaves the type environment unchanged.
private theorem notRange {ctx : SourceSem.Ctx} {s : SourceSem.Env} {e : Expr} {n : Nat} {lo hi}
    (ok : plainInt e = true) : SourceSem.tyOf ctx n s.tys e ≠ some (.range lo hi) := by
  induction n generalizing e with
  | zero => intro eq; cases eq
  | succ n ih =>
    intro eq
    unfold plainInt at ok
    split at ok <;> try contradiction
    next g a p b sp =>
      simp only [SourceSem.tyOf,List.foldl_nil] at eq
      by_cases first : SourceSem.tyOf ctx n s.tys a = some (.range lo hi)
      · simp only [Bool.or_eq_true] at ok
        have other := ih (ok.resolve_left (fun ha => ih ha first))
        simp only [first,SourceSem.VTy.intLike,Bool.not_true,Bool.false_eq_true,ite_false,
          beq_iff_eq,other] at eq
        repeat' first | contradiction | split at eq | cases eq
      · by_cases same : (SourceSem.tyOf ctx n s.tys b == SourceSem.tyOf ctx n s.tys a) = true
        · simp only [same,ite_true] at eq
          repeat' first | contradiction | split at eq | cases eq
        · simp only [same] at eq
          repeat' first | contradiction | split at eq | cases eq
    · simp only [SourceSem.tyOf,List.foldl_nil] at eq
      exact ih ok eq
    all_goals
      simp only [SourceSem.tyOf] at eq
      repeat' first | cases eq | split at eq

theorem intType {ctx : SourceSem.Ctx} {s : SourceSem.Env} {e : Expr} {n : Nat} (ok : plainInt e = true)
    (ty : HasType .int (SourceSem.tyOf ctx (n+1) s.tys e)) :
    SourceSem.tyOf ctx (n+1) s.tys e = some .int := by
  generalize eq : SourceSem.tyOf ctx (n+1) s.tys e = t at ty ⊢
  cases ty with
  | int => rfl
  | range lo hi => exact False.elim (notRange (s := s) ok eq)

def membership (left right : Expr) (x y z : Option Reading) : Option Reading := do
  let a ← x
  let b ← y
  let c ← z
  guard (a.1.kind == b.1.kind)
  guard (a.1.kind == c.1.kind)
  guard (decide (a.1.kind = .int → plainInt left = true ∧ plainInt right = true))
  return (⟨.flag,a.1.uses ++ b.1.uses ++ c.1.uses⟩,node [a.2,node [b.2,c.2]])

-- Reuse only prefix-independent B1 rules. Requiring a completed B1
-- helper pass here would presuppose admission of the entire program.
def core : Expr → Bool
  | .mk (.int _) _ => true
  | .mk (.bool _) _ => true
  | .mk (.path ⟨[_],_⟩) _ => true
  | .mk (.field (.mk .selfValue _) _) _ => true
  | _ => false

theorem coreDerives {e} (ok : core e = true) : Derives e := by
  unfold core at ok
  split at ok
  · exact Derives.flat (.int _ _)
  · exact Derives.flat (.bool _ _)
  · exact Derives.flat (.path _ _ _)
  · exact Derives.project _ _ _
  · contradiction

-- At least one computed child keeps the producer on its select route.
-- All-shared branches remain with the existing B1 reader.
def computed : Expr → Bool
  | .mk (.if_ g (.mk [] a _) (some (.mk (.block (.mk [] b _)) _))) _ =>
    computed g || computed a || computed b
  | .mk (.binary ..) _ | .mk (.unary .not _) _ | .mk (.field ..) _
  | .mk (.quant ..) _ => true
  | _ => false

theorem computedShared (l : Machine.Layout) (xs : List String) {e : Expr}
    (hit : computed e = true) : Machine.shared l xs e = false := by
  induction e using computed.induct
  · rename_i ig ia ib
    rw [computed] at hit
    simp only [Bool.or_eq_true] at hit
    rcases hit with (h | h) | h
    · simp [Machine.shared,ig h]
    · simp [Machine.shared,ia h]
    · simp [Machine.shared,ib h]
  all_goals first
    | rfl
    | exfalso
      unfold computed at hit
      split at hit <;> first | contradiction | solve_by_elim

def conditional (g a b : Option Reading) : Option Reading := do
  let c ← g
  guard (c.1.kind == .flag)
  let x ← a
  let y ← b
  guard (x.1.kind == y.1.kind)
  return (⟨x.1.kind,c.1.uses ++ x.1.uses ++ y.1.uses⟩,Flat.price c.2 x.2 y.2)

def negative (i : Int) (p sp : Span) : Expr := .mk (.unary .neg (.mk (.int i) p)) sp

-- Spend the same depth on the two B1 passes. The finite set is consumed
-- only here. It cannot escape into state, helpers or another scalar term.
def read (env : Lex.Env) (table : Table) (flat : Bool) : Nat → Expr → Option Reading
  | 0, _ => none
  | n+1, e =>
    let child := read env table flat n
    match e with
    | .mk (.binary .sub a b) _ => binary .int .int (child a) (child b)
    | .mk (.binary .add a b) _ => binary .int .int (child a) (child b)
    | .mk (.binary .mul a b) _ => binary .int .int (child a) (child b)
    | .mk (.binary .div a b) _ => binary .int .int (child a) (child b)
    | .mk (.binary .rem a b) _ => binary .int .int (child a) (child b)
    | .mk (.binary .lt a b) _ | .mk (.binary .gt a b) _ => binary .int .flag (child a) (child b)
    | .mk (.binary .ge a b) _ | .mk (.binary .le a b) _ => binary .int .flag (child a) (child b)
    | .mk (.binary .and a b) _ => binary .flag .flag (child a) (child b)
    | .mk (.binary .or a b) _ => binary .flag .flag (child a) (child b)
    | .mk (.binary .implies a b) _ => binary .flag .flag (child a) (child b)
    | .mk (.binary .eq a b) _ | .mk (.binary .ne a b) _ => equality (child a) (child b)
    | .mk (.unary .neg (.mk (.int i) _)) _ =>
      if n ≥ 1 ∧ 0 ≤ i ∧ i < 2^63 then some (⟨.int,[]⟩,node [leaf]) else none
    | .mk (.if_ g (.mk [] a _) (some (.mk (.block (.mk [] b _)) _))) _ =>
      if flat && (computed g || computed a || computed b) then
        match n with
        | 0 => none
        | j+1 => conditional (read env table false (j+1) g)
            (read env table false (j+1) a) (read env table false j b)
      else none
    | .mk (.unary .not a) _ => negate (child a)
    | .mk (.binary .in_ a (.mk (.set [b]) _)) _ =>
      match n with
      | 0 => none
      | j+1 => singleMembership (child a) (read env table flat j b)
    | .mk (.binary .in_ a (.mk (.set [b,c]) _)) _ =>
      match n with
      | 0 => none
      | j+1 => membership b c (child a) (read env table flat j b) (read env table flat j c)
    | _ => do
      guard (core e)
      return (← Lex.resolve (n+1) env false e, ← measure table (n+1) false flat e)

variable {mode : Mode} {bs : Lex.Names} {ctx : SourceSem.Ctx} {l : Machine.Layout}
    {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {a b : Expr} {u v : Size}
    {ta tb : Machine.Term} {sp : Span}

theorem negativeResult {i : Int} {p} (lo : 0 ≤ i) (hi : i < 2^63) :
    Result mode bs ctx l s ρ (negative i p sp) .int (node [leaf]) (Flat.raw (negative i p sp)) := by
  have inlineOK : Flat.Inline bs .int (negative i p sp) :=
    ⟨.int,rfl,rfl,fun _ => ⟨rfl,fun _ fit => ⟨.neg i fit lo hi⟩⟩⟩
  constructor
  · intro n hn
    cases n with
    | zero => change 2 * (1 + _) ≤ 0 at hn; omega
    | succ => exact .int
  · intros; rfl
  · exact .inl rfl
  · intro Γ scope Φ
    exact inlineOK.evidence scope.locals Φ
  · intro xs n hn depth δ
    simp only [node,leaf,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hn
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    have ok : SourceSem.inRange i = true := by
      apply Bool.and_eq_true_iff.mpr
      constructor <;> apply decide_eq_true <;> simp only [SourceSem.minI64,SourceSem.maxI64] <;> omega
    rw [negative,SourceSem.eval]
    simp only [SourceSem.support,SourceSem.eval,ok,ite_true,Flat.raw,Machine.Term.evalIn,
      Machine.Site.eval,Raw.observeRaw]
    exact Flat.checked (-i)

private theorem room {n} (hn : 2 * (node [u,v]).expanded ≤ n) :
    ∃ m, n = m+1 ∧ 2 * u.expanded ≤ m ∧ 2 * v.expanded ≤ m := by
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hn
  exact ⟨n-1,by omega,by omega,by omega⟩

private theorem joined {k x y} (left : HasType k x) (right : HasType k y) :
    HasType k (match (generalizing := false) x with
      | some t => if !t.intLike then x else if y == x then x
        else if (y.map SourceSem.VTy.intLike).getD false then some .int else none
      | none => none) := by
  cases left <;> cases right <;> simp only [SourceSem.VTy.intLike,Option.map_some,
    Option.getD_some,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
  all_goals first | constructor | split <;> constructor

-- With flat permission consumed, an arm cannot be a block, an if, or
-- a collection literal needing contextual typing.
theorem closedArm {env table n v} (hit : read env table false n a = some v) (i) :
    SourceSem.needsContext i a = false := by
  cases i with
  | zero => rfl
  | succ =>
    cases n with
    | zero => contradiction
    | succ =>
      unfold read at hit
      dsimp only at hit
      split at hit <;> first | rfl | contradiction | skip
      simp only [bind,Option.bind_eq_some_iff,guard_ok] at hit
      obtain ⟨_,ok,_⟩ := hit
      unfold core at ok
      split at ok <;> first | rfl | contradiction

theorem conditionalResult {g c tg k p q r}
    (guarded : Result mode bs ctx l s ρ g .flag c tg)
    (yes : Result mode bs ctx l s ρ a k u ta)
    (no : Result mode bs ctx l s ρ b k v tb)
    (closed : ∀ i, SourceSem.needsContext i a = false) :
    Result mode bs ctx l s ρ (Flat.branch g a b p q r sp) k (Flat.price c u v)
      (.select tg ta tb) := by
  refine ⟨?_,fun _ _ => rfl,.inl rfl,?_,
    fun xs => Flat.select_runs (guarded.run xs) (yes.run xs) (no.run xs)⟩
  · intro fuel room
    simp only [Flat.price,node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at room
    obtain ⟨fuel,rfl⟩ : ∃ i, fuel = i+2 := ⟨fuel-2,by omega⟩
    rw [Flat.branch,SourceSem.tyOf]
    simp only [closed (fuel+1),Bool.false_eq_true,ite_false,List.foldl_nil]
    exact joined (yes.known (fuel+1) (by omega)) (no.known fuel (by omega))
  · intro Γ scope Φ
    obtain ⟨_,eg,⟨pg⟩⟩ := guarded.proof scope Φ
    obtain ⟨t,ea,⟨pa⟩⟩ := yes.proof scope Φ
    obtain ⟨_,eb,⟨pb⟩⟩ := no.proof scope Φ
    cases Option.some.inj eg
    cases Option.some.inj (ea.symm.trans eb)
    exact ⟨t,ea,⟨.select pg pa pb⟩⟩

private theorem quotient (i j : Int) :
    Related .int (SourceSem.div i j)
      (if j = 0 then .err else Raw.literal (i.tdiv j)) := by
  unfold SourceSem.div
  split
  · exact .fault
  · exact Flat.checked _

private theorem remainder (i j : Int) :
    Related .int (SourceSem.rem i j)
      (if j = 0 then .err else Raw.literal (i.tmod j)) := by
  unfold SourceSem.rem
  by_cases zero : j = 0
  · rw [ite_eq_left zero,ite_eq_left zero]
    exact .fault
  rw [ite_eq_right zero,ite_eq_right zero]
  by_cases minus : j = -1
  · rw [ite_eq_left minus,minus,Int.tmod_neg,Int.tmod_one]
    exact .ok (.int 0)
  rw [ite_eq_right minus]
  exact Flat.checked _

-- Arithmetic operators share the typing, fuel and strict evaluation rules.
inductive Arithmetic (a b : Machine.Term) : BinaryOp → Machine.Term → Prop where
  | mul : Arithmetic a b .mul (.times a b)
  | div : Arithmetic a b .div (.quot a b)
  | rem : Arithmetic a b .rem (.rem a b)

theorem arithmeticResult {op t} (rule : Arithmetic ta tb op t)
    (x : Result mode bs ctx l s ρ a .int u ta)
    (y : Result mode bs ctx l s ρ b .int v tb) :
    Result mode bs ctx l s ρ (.mk (.binary op a b) sp) .int (node [u,v]) t := by
  cases rule
  all_goals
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
      obtain ⟨_,ht,⟨p⟩⟩ := x.proof scope Φ
      obtain ⟨_,hw,⟨q⟩⟩ := y.proof scope Φ
      cases Option.some.inj ht
      cases Option.some.inj hw
      first
      | exact ⟨.int,rfl,⟨.times p q⟩⟩
      | exact ⟨.int,rfl,⟨.quot p q⟩⟩
      | exact ⟨.int,rfl,⟨.rem p q⟩⟩
    · intro xs n hn depth δ
      obtain ⟨m,rfl,ha,hb⟩ := room hn
      have ca := x.run xs m ha depth δ
      have cb := y.run xs m hb depth δ
      rw [SourceSem.eval,Machine.Term.evalIn]
      simp only [SourceSem.support]
      generalize SourceSem.eval m ctx s a = sa, ta.evalIn depth δ (stage ρ xs) = va at ca ⊢
      generalize SourceSem.eval m ctx s b = sb, tb.evalIn depth δ (stage ρ xs) = vb at cb ⊢
      cases ca with
      | fault => exact .fault
      | ok sa =>
        cases sa with
        | int i =>
          cases cb with
          | fault => exact .fault
          | ok sb =>
            cases sb with
            | int j =>
              first
              | exact Flat.checked (i * j)
              | exact quotient i j
              | exact remainder i j

-- The producer has a single strict comparison. A reversed comparison
-- must preserve a fault even when it moves to the second operand.
inductive Comparison (a b : Machine.Term) : BinaryOp → Machine.Term → Prop where
  | lt : Comparison a b .lt (.lt a b)
  | gt : Comparison a b .gt (.lt b a)
  | ge : Comparison a b .ge (.negate (.lt a b))
  | le : Comparison a b .le (.negate (.lt b a))

private theorem notLess (i j : Int) :
    Related .flag (.ok (.bool (decide (j ≤ i)))) (.ok (.bool (!decide (i < j)))) := by
  rw [show (!decide (i < j)) = decide (j ≤ i) by
    by_cases h : i < j
    · simp [h,show ¬ j ≤ i by omega]
    · simp [h,show j ≤ i by omega]]
  exact .ok (.flag _)

private theorem sameEq {k x y u v} (left : Same k x u) (right : Same k y v) :
    Related .flag (.ok (.bool (decide (x = y)))) (.ok (.bool (decide (u = v)))) := by
  cases left <;> cases right <;> simp <;> exact .ok (.flag _)

private theorem sameNe {k x y u v} (left : Same k x u) (right : Same k y v) :
    Related .flag (.ok (.bool (decide (x ≠ y)))) (.ok (.bool (!decide (u = v)))) := by
  cases left <;> cases right <;> simp [ne_eq,decide_not] <;> exact .ok (.flag _)

theorem equalityResult {k}
    (x : Result mode bs ctx l s ρ a k u ta)
    (y : Result mode bs ctx l s ρ b k v tb) :
    Result mode bs ctx l s ρ (.mk (.binary .eq a b) sp) .flag (node [u,v]) (.eq ta tb) ∧
    Result mode bs ctx l s ρ (.mk (.binary .ne a b) sp) .flag (node [u,v]) (.negate (.eq ta tb)) := by
  constructor
  all_goals
    constructor
    · intro n hn
      obtain ⟨_,rfl,_,_⟩ := room hn
      exact .flag
    · intros; rfl
    · exact .inl rfl
    · intro Γ scope Φ
      obtain ⟨_,ht,⟨p⟩⟩ := x.proof scope Φ
      obtain ⟨_,hw,⟨q⟩⟩ := y.proof scope Φ
      cases Option.some.inj (ht.symm.trans hw)
      first | exact ⟨.bool,rfl,⟨.eq p q⟩⟩ | exact ⟨.bool,rfl,⟨.negate (.eq p q)⟩⟩
    · intro xs n hn depth δ
      obtain ⟨m,rfl,ha,hb⟩ := room hn
      have ca := x.run xs m ha depth δ
      have cb := y.run xs m hb depth δ
      rw [SourceSem.eval]
      simp only [SourceSem.support,Machine.Term.evalIn]
      generalize SourceSem.eval m ctx s a = sa, ta.evalIn depth δ (stage ρ xs) = va at ca ⊢
      generalize SourceSem.eval m ctx s b = sb, tb.evalIn depth δ (stage ρ xs) = vb at cb ⊢
      cases ca with
      | fault => exact .fault
      | ok left =>
        cases cb with
        | fault => exact .fault
        | ok right => first | exact sameEq left right | exact sameNe left right

theorem comparisonResult {op t} (rule : Comparison ta tb op t)
    (x : Result mode bs ctx l s ρ a .int u ta)
    (y : Result mode bs ctx l s ρ b .int v tb) :
    Result mode bs ctx l s ρ (.mk (.binary op a b) sp) .flag (node [u,v]) t := by
  cases rule
  all_goals
    constructor
    · intro n hn
      obtain ⟨_,rfl,_,_⟩ := room hn
      exact .flag
    · intros; rfl
    · exact .inl rfl
    · intro Γ scope Φ
      obtain ⟨_,ht,⟨p⟩⟩ := x.proof scope Φ
      obtain ⟨_,hw,⟨q⟩⟩ := y.proof scope Φ
      cases Option.some.inj ht
      cases Option.some.inj hw
      first
      | exact ⟨.bool,rfl,⟨.lt p q⟩⟩
      | exact ⟨.bool,rfl,⟨.lt q p⟩⟩
      | exact ⟨.bool,rfl,⟨.negate (.lt p q)⟩⟩
      | exact ⟨.bool,rfl,⟨.negate (.lt q p)⟩⟩
    · intro xs n hn depth δ
      obtain ⟨m,rfl,ha,hb⟩ := room hn
      have ca := x.run xs m ha depth δ
      have cb := y.run xs m hb depth δ
      rw [SourceSem.eval,Machine.Term.evalIn]
      try rw [Machine.Term.evalIn]
      simp only [SourceSem.support]
      generalize SourceSem.eval m ctx s a = sa, ta.evalIn depth δ (stage ρ xs) = va at ca ⊢
      generalize SourceSem.eval m ctx s b = sb, tb.evalIn depth δ (stage ρ xs) = vb at cb ⊢
      cases ca with
      | fault =>
        cases cb with
        | fault => exact .fault
        | ok sb => cases sb with | int => exact .fault
      | ok sa =>
        cases sa with
        | int i =>
          cases cb with
          | fault => exact .fault
          | ok sb =>
            cases sb with
            | int j =>
              first
              | exact .ok (.flag (decide (i < j)))
              | exact .ok (.flag (decide (j < i)))
              | exact notLess i j
              | exact notLess j i

theorem negateResult (x : Result mode bs ctx l s ρ a .flag u ta) :
    Result mode bs ctx l s ρ (.mk (.unary .not a) sp) .flag (node [u]) (.negate ta) := by
  constructor
  · intro n hn
    cases n with
    | zero => change 2 * (1 + _) ≤ 0 at hn; omega
    | succ => exact .flag
  · intros; rfl
  · exact .inl rfl
  · intro Γ scope Φ
    obtain ⟨_,eq,⟨ev⟩⟩ := x.proof scope Φ
    cases Option.some.inj eq
    exact ⟨.bool,rfl,⟨.negate ev⟩⟩
  · intro xs n hn depth δ
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hn
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have run := x.run xs m (by omega) depth δ
    rw [SourceSem.eval,Machine.Term.evalIn]
    simp only [SourceSem.support]
    generalize SourceSem.eval m ctx s a = sa, ta.evalIn depth δ (stage ρ xs) = va at run ⊢
    cases run with
    | fault => exact .fault
    | ok same => cases same with | flag b => exact .ok (.flag (!b))

inductive Connective (a b : Machine.Term) : BinaryOp → Machine.Term → Prop where
  | and : Connective a b .and (.conj a b)
  | or : Connective a b .or (.disj a b)
  | implies : Connective a b .implies (.implies a b)

theorem shortCircuitResult {op t} (rule : Connective ta tb op t)
    (x : Result mode bs ctx l s ρ a .flag u ta)
    (y : Result mode bs ctx l s ρ b .flag v tb) :
    Result mode bs ctx l s ρ (.mk (.binary op a b) sp) .flag (node [u,v]) t := by
  cases rule
  all_goals
    constructor
    · intro n hn
      obtain ⟨_,rfl,_,_⟩ := room hn
      exact .flag
    · intros; rfl
    · exact .inl rfl
    · intro Γ scope Φ
      obtain ⟨_,ht,⟨p⟩⟩ := x.proof scope Φ
      obtain ⟨_,hw,⟨q⟩⟩ := y.proof scope Φ
      cases Option.some.inj ht
      cases Option.some.inj hw
      first
      | exact ⟨.bool,rfl,⟨.conj p q⟩⟩
      | exact ⟨.bool,rfl,⟨.disj p q⟩⟩
      | exact ⟨.bool,rfl,⟨.implies p q⟩⟩
    · intro xs n hn depth δ
      obtain ⟨m,rfl,ha,hb⟩ := room hn
      have ca := x.run xs m ha depth δ
      rw [SourceSem.eval,Machine.Term.evalIn]
      simp only [SourceSem.support]
      generalize SourceSem.eval m ctx s a = sa, ta.evalIn depth δ (stage ρ xs) = va at ca ⊢
      cases ca with
      | fault => exact .fault
      | ok sa =>
        cases sa with
        | flag i =>
          -- Only the non-short-circuit case needs the right operand.
          cases i <;> first | exact .ok (.flag false) | exact .ok (.flag true) | skip
          all_goals
            have cb := y.run xs m hb depth δ
            generalize SourceSem.eval m ctx s b = sb, tb.evalIn depth δ (stage ρ xs) = vb at cb ⊢
            cases cb with
            | fault => exact .fault
            | ok sb => cases sb with | flag j => exact .ok (.flag j)

end B1.V1.Receiver.Extension
