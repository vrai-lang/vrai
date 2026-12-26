import FamilyEval
import CountReader
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.FalseOrByContra

/-!
# Evaluating the reader with a number as a variable

`FamilyEval` looks for facts by the form of a term. Here the number is compared with others in many places, so the kernel gets a
copy of the reader in which comparisons, domains and runs are variables. It then stops at each use of one, and `answer` gives its value with a proof:

- a comparison is settled by `omega` from `lo <= n` and `n <= hi`, or by evaluation if both sides are known;
- the domain of a range is `numbers a k`, if there are at most `mostValues` of them;
- a run of `init` has the result that a hypothesis gives it.

Every value comes with a proof that the kernel checks. If a comparison has different results for two numbers, or a type of another form
depends on the number, there is no value and the error says where it stopped.
-/

namespace F0.V11.Count
open Surface Lean Meta F0.V11.Family

theorem either {α} {o a b : Ordering} (f : Ordering → α) {v : α} (h : o = a ∨ o = b) (l : f a = v) (r : f b = v) : f o = v := by
  rcases h with rfl | rfl <;> assumption

theorem icmp_le {a b : Int} (h : a ≤ b) : icmp a b = .lt ∨ icmp a b = .eq := by
  rcases Int.lt_or_eq_of_le h with h | h
  · exact .inl (icmp_lt h)
  · exact .inr (icmp_eq h)

theorem icmp_ge {a b : Int} (h : b ≤ a) : icmp a b = .gt ∨ icmp a b = .eq := by
  rcases Int.lt_or_eq_of_le h with h | h
  · exact .inl (icmp_gt h)
  · exact .inr (icmp_eq h.symm)

/-- A range between literals is folded into a list if it is short, so its form depends on the ends. -/
theorem range_fold (cmp : Int → Int → Ordering) (inc : Bool) (a b : Int) :
    (∃ vs, Cmp.mkOp cmp (.range inc) [.lit (.int a), .lit (.int b)] = .lit (.list vs)) ∨
      Cmp.mkOp cmp (.range inc) [.lit (.int a), .lit (.int b)] = .op (.range inc) [.lit (.int a), .lit (.int b)] := by
  have ran : Cmp.apply cmp (.range inc) [.int a, .int b] = rangeSet a b inc := rfl
  have read : literals [.lit (.int a), .lit (.int b)] = some [.int a, .int b] := rfl
  unfold Cmp.mkOp
  rw [read]
  dsimp only
  split
  · exact .inr rfl
  · rw [ran]; exact .inl ⟨_, rfl⟩

/-- What reads such a range has one value if both forms give that. -/
theorem range_read {α} {cmp : Int → Int → Ordering} {inc : Bool} {a b : Int} (f : Core → α) {v : α}
    (l : ∀ vs, f (.lit (.list vs)) = v) (r : f (.op (.range inc) [.lit (.int a), .lit (.int b)]) = v) :
    f (Cmp.mkOp cmp (.range inc) [.lit (.int a), .lit (.int b)]) = v := by
  rcases range_fold cmp inc a b with ⟨vs, e⟩ | e <;> rw [e]
  · exact l vs
  · exact r

/-- The three functions as variables, with what they stand for. The hypotheses about the number are in the local context. -/
structure Hooks where
  number : Lean.Expr
  cmp : Lean.Expr
  cmpIs : Lean.Expr
  dom : Lean.Expr
  domIs : Lean.Expr
  run : Lean.Expr
  runIs : Lean.Expr
  /-- What folds an operator, where that is a variable too, and that it is `mkOp`. -/
  fold : Option (Lean.Expr × Lean.Expr) := none

/-- That `init` runs in one program: the program and the action, their run and the proof of the hypothesis. -/
structure Start where
  prog : Lean.Expr
  act : Lean.Expr
  result : Lean.Expr
  proof : Lean.Expr

abbrev Step := Option Lean.Expr

structure State where
  memo : Std.HashMap Lean.Expr (Lean.Expr × Step) := {}
  /-- A program whose run of `init` has no hypothesis yet. -/
  asked : Option (Lean.Expr × Lean.Expr) := none

abbrev Eval := ReaderT (Hooks × List Start) (StateRefT State MetaM)

def asking : Eval (Hooks × List Start) := MonadReader.read

universe u v

def inside (put : Lean.Expr → Lean.Expr) (x y : Lean.Expr) (p : Step) : MetaM Step := p.mapM fun p => do
  let (α, β) := (← inferType x, ← inferType (put x))
  let hole := Lean.Expr.lam `x α (put (.bvar 0)) .default
  pure (mkAppN (mkConst ``congrArg [← getLevel α, ← getLevel β]) #[α, β, x, y, hole, p])

/-- `a = c` from `a = b` and `b = c`, where a missing proof is one by evaluation. -/
def join (a b c : Lean.Expr) (p q : Step) : MetaM Step := do
  let eq (x y : Lean.Expr) (p : Lean.Expr) : MetaM Lean.Expr := do mkExpectedTypeHint p (← mkEq x y)
  match p, q with
  | none, none => return none
  | some p, none | none, some p => return some (← eq a c p)
  | some p, some q => return some (← mkEqTrans (← eq a b p) (← eq b c q))

/-- The term that the evaluation of `e` waits for, and `e` as a function of it. What a match gets after that term can name it in the type
of a hypothesis, and then the hypothesis is about the new term. -/
def waits (e : Lean.Expr) : MetaM (Option (Lean.Expr × (Lean.Expr → Lean.Expr))) := do
  let (f, args) := (e.getAppFn, e.getAppArgs)
  match f with
  | .proj s i x =>
    let whole := fun y => mkAppN (.proj s i y) args
    -- A structural recursion makes a pair whose type names the list, so only the part that is used has an equation.
    let x' ← head x
    if let some (z, put) ← recursor x' then
      if ((← inferType x').headBeta.find? (· == z)).isSome then return some (z, fun y => whole (put y))
    return some (x, whole)
  | _ => recursor e
where
  recursor (e : Lean.Expr) : MetaM (Option (Lean.Expr × (Lean.Expr → Lean.Expr))) := do
    let (f, args) := (e.getAppFn, e.getAppArgs)
    let .const n _ := f | return none
    let some (.recInfo r) := (← getEnv).find? n | return none
    let at_ := r.getMajorIdx
    let some x := args[at_]? | return none
    let rec moved (y e : Lean.Expr) : Lean.Expr := match e with
      | .lam n t b i => .lam n (t.replace fun u => if u == x then some y else none) (moved y b) i
      | e => e
    return some (x, fun y => mkAppN f (args.mapIdx fun i a => if i == at_ then y else if i > at_ then moved y a else a))

theorem carried {α : Sort u} {P : α → Prop} {β : Sort v} (f : ∀ a, P a → β) {x y : α} (h : x = y) (p : P x) :
    f x p = f y (h ▸ p) := by subst h; rfl

/-- From `x = y`, the term with `y` for the term `x` that it waits for. A match may get a proof about `x` after it, as `if` does, and
that proof is carried over to `y`. -/
def advance (e : Lean.Expr) (put : Lean.Expr → Lean.Expr) (x y : Lean.Expr) (p : Step) : MetaM (Lean.Expr × Step) := do
  let some p := p | return (put y, none)
  let (f, args) := (e.getAppFn, e.getAppArgs)
  if let .const n _ := f then
    if let some (.recInfo r) := (← getEnv).find? n then
      let at_ := r.getMajorIdx
      if let some a := args[at_ + 1]? then
        if ← isProof a then
          let F := mkAppN f (args.extract 0 at_)
          let α ← inferType x
          let (P, β) ← withLocalDeclD `t α fun t => do
            let .forallE _ d b _ ← whnf (← inferType (mkApp F t)) | throwError "the type of a match"
            if b.hasLooseBVars || b.containsFVar t.fvarId! then throwError "a match with a type that depends on a proof"
            pure (← mkLambdaFVars #[t] d, b)
          let u ← getLevel α
          let v ← getLevel β
          let rest := args.extract (at_ + 2) args.size
          let moved := mkAppN (mkConst ``Eq.ndrec [.zero, u]) #[α, x, P, a, y, p]
          let mut next := mkApp2 F y moved
          let mut proof := mkAppN (mkConst ``carried [u, v]) #[α, P, β, F, x, y, p, a]
          for b in rest do
            next := mkApp next b
            proof ← mkCongrFun proof b
          return (next, some proof)
  return (put y, ← inside put x y (some p))

/-- The integer that `e` is, if it is one and mentions no variable. -/
def integer? (e : Lean.Expr) : MetaM (Option Int) := do
  if e.hasFVar then return none
  let nat (x : Lean.Expr) : MetaM (Option Nat) := do match ← head x with
    | .lit (.natVal k) => pure (some k)
    | .const ``Nat.zero _ => pure (some 0)
    | _ => pure none
  let t ← head e
  match t.getAppFnArgs with
  | (``Int.ofNat, #[k]) => return (← nat k).map Int.ofNat
  | (``Int.negSucc, #[k]) => return (← nat k).map Int.negSucc
  | _ => return none

/-- `p`, from the hypotheses. -/
def omega? (p : Lean.Expr) : Eval (Option Lean.Expr) := do
  let goal ← mkFreshExprMVar p
  try
    if let some g ← goal.mvarId!.falseOrByContra then g.withContext do
      Lean.Elab.Tactic.Omega.omega (← getLocalHyps).toList g {}
    return some (← instantiateMVars goal)
  catch _ => return none

mutual

/-- An integer or a natural number that depends on the variable, with only arithmetic left. -/
partial def linear (e : Lean.Expr) : Eval (Lean.Expr × Step) := do
  let e ← Family.plain e
  if e.isFVar then return (e, none)
  if let some z ← (do if (← inferType e).isConstOf ``Int then integer? e else pure none) then return (toExpr z, none)
  if !e.hasFVar then if let .lit k ← head e then return (.lit k, none)
  let arithmetic := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``Neg.neg, ``Int.toNat, ``Int.ofNat]
  if let .const f _ := e.getAppFn then
    if arithmetic.contains f then
      let mut (now, proof) := (e, (none : Step))
      for i in [0:e.getAppNumArgs] do
        let x := e.getAppArgs[i]!
        let t ← whnfR (← inferType x)
        unless t.isConstOf ``Int || t.isConstOf ``Nat do continue
        let (y, q) ← linear x
        let before := now
        let put := fun y => mkAppN before.getAppFn (before.getAppArgs.set! i y)
        now := put y
        proof ← join e before now proof (← inside put x y q)
      return (now, proof)
  let from_ (next : Lean.Expr) (p : Step) : Eval (Lean.Expr × Step) := do
    let (v, q) ← linear next
    return (v, ← join e next v p q)
  if let some (x, put) ← waits e then
    let (y, p) ← go x
    let (next, p) ← advance e put x y p
    return ← from_ next p
  let some next ← delta? e | throwError "no number: {e.getAppFn}"
  from_ next none

/-- `cmp a b`, where the hypotheses settle it, or nothing if two results are left. -/
partial def compared (a b : Lean.Expr) : Eval (Option (Lean.Expr × Step)) := do
  let hooks := (← asking).1
  let ((x, p), (y, q)) := (← linear a, ← linear b)
  let is (o : Name) (proof : Lean.Expr) : Eval (Lean.Expr × Step) := do
    let v := mkConst o
    -- `cmp a b = cmp x y`, which is `icmp x y`.
    let here := mkApp2 hooks.cmp
    let one ← inside (here · b) a x p
    let two ← inside (here x ·) b y q
    let same ← mkCongrFun (← mkCongrFun hooks.cmpIs x) y
    let last ← mkEqTrans same (← mkExpectedTypeHint proof (← mkEq (mkApp2 (mkConst ``icmp) x y) v))
    let r ← join (here a b) (here x b) (here x y) one two
    return (v, ← join (here a b) (here x y) v r (some last))
  if !x.hasFVar && !y.hasFVar then
    let t ← head (mkApp2 (mkConst ``icmp) x y)
    let some o := t.constName? | throwError "a comparison without a value"
    return some (← is o (← mkEqRefl t))
  let options := [(``Ordering.eq, ``icmp_eq, ← mkEq x y), (``Ordering.lt, ``icmp_lt, ← mkAppM ``LT.lt #[x, y]),
    (``Ordering.gt, ``icmp_gt, ← mkAppM ``LT.lt #[y, x])]
  for (o, rule, p) in options do
    if let some h ← omega? p then return some (← is o (← mkAppM rule #[h]))
  return none

/-- A term `f (cmp a b)` that has one value for the two results that the hypotheses leave. So `1 <= n` is true, whether `n` is 1 or not. -/
partial def settled (e a b : Lean.Expr) (put : Lean.Expr → Lean.Expr) : Eval (Lean.Expr × Step) := do
  let hooks := (← asking).1
  let ((x, p), (y, q)) := (← linear a, ← linear b)
  let here := mkApp2 hooks.cmp
  let same ← mkCongrFun (← mkCongrFun hooks.cmpIs x) y
  let one ← inside (put <| here · b) a x p
  let two ← inside (put <| here x ·) b y q
  let moved ← join e (put (here x b)) (put (here x y)) one two
  for (o, rule, p) in [(``Ordering.lt, ``icmp_le, ← mkAppM ``LE.le #[x, y]), (``Ordering.gt, ``icmp_ge, ← mkAppM ``LE.le #[y, x])] do
    let some h ← omega? p | continue
    let ((v, l), (w, r)) := (← go (put (mkConst o)), ← go (put (mkConst ``Ordering.eq)))
    unless v == w do throwError "{x} and {y}: another result where they are equal"
    let whole ← inside put (here x y) (mkApp2 (mkConst ``icmp) x y) (some same)
    let cases := fun (o : Lean.Expr) (s : Step) => do mkExpectedTypeHint (← s.getDM (mkEqRefl v)) (← mkEq (put o) v)
    let proof ← mkAppOptM ``either #[none, none, none, none, Lean.Expr.lam `o (mkConst ``Ordering) (put (.bvar 0)) .default, v,
      ← mkAppM rule #[h], ← cases (mkConst o) l, ← cases (mkConst ``Ordering.eq) r]
    let moved ← join e (put (here x y)) (put (mkApp2 (mkConst ``icmp) x y)) moved whole
    return (v, ← join e (put (mkApp2 (mkConst ``icmp) x y)) v moved (some proof))
  throwError "the reader compares {x} with {y}, which has no one answer for every number of the domain"

/-- The value of an application of one of the three variables. -/
partial def answer (e : Lean.Expr) : Eval (Option (Lean.Expr × Step)) := do
  let (hooks, starts) ← asking
  let (f, args) := (e.getAppFn, e.getAppArgs)
  if f == hooks.cmp && args.size == 2 then return ← compared args[0]! args[1]!
  if let some (fold, is) := hooks.fold then if f == fold && args.size == 3 then
    let real := mkAppN (mkConst ``Cmp.mkOp) args
    let same ← mkExpectedTypeHint (← args.foldlM (fun p x => mkCongrFun p x) is) (← mkEq e real)
    let (v, p) ← go real
    return some (v, ← join e real v (some same) p)
  if f == hooks.dom && args.size == 3 then
    let (t, p) ← go args[2]!
    let put := fun t => mkAppN f (args.set! 2 t)
    let first ← inside put args[2]! t p
    let same ← mkCongrFun (← mkCongrFun (← mkCongrFun hooks.domIs args[0]!) args[1]!) t
    let real := mkApp3 (mkConst ``Cmp.domainOf) args[0]! args[1]! t
    let opened ← join e (put t) real first (some same)
    let (``Ty.range, #[a, b]) := t.getAppFnArgs | do
      let (v, q) ← go real
      return some (v, ← join e real v opened q)
    let ((x, p), (y, q)) := (← linear a, ← linear b)
    let real' := fun a b => mkApp3 (mkConst ``Cmp.domainOf) args[0]! args[1]! (mkApp2 (mkConst ``Ty.range) a b)
    let one ← inside (real' · b) a x p
    let two ← inside (real' x ·) b y q
    let opened ← join e real (real' x b) opened one
    let opened ← join e (real' x b) (real' x y) opened two
    let width ← mkAppM ``Int.toNat #[← mkAppM ``HSub.hSub #[← mkAppM ``HAdd.hAdd #[y, toExpr (1 : Int)], x]]
    let mut count := width
    if (← hooks.number.fvarId!.getDecl).type.isConstOf ``Int then
      let n ← mkAppM ``Int.toNat #[hooks.number]
      if (← omega? (← mkEq width n)).isSome then count := n
    let mut known := none
    if !width.hasFVar then
      let .lit (.natVal k) ← head width | throwError "the size of a range"
      count := mkNatLit k
      known := some (← mkExpectedTypeHint (← mkEqRefl count) (← mkEq width count))
    let some counted ← if known.isSome then pure known else omega? (← mkEq width count) | throwError "the size of a range"
    let some few ← omega? (← mkAppM ``LE.le #[count, mkNatLit mostValues]) | throwError "a range may have over {mostValues} values"
    let few ← mkExpectedTypeHint few (← mkAppM ``LE.le #[count, mkConst ``mostValues])
    let rule := mkAppN (mkConst ``domain_range) #[args[0]!, args[1]!, x, y, count, counted, few]
    let some (_, _, v) := (← inferType rule).eq? | throwError "domain"
    return some (v, ← join e (real' x y) v opened (some rule))
  if f == hooks.run && args.size == 5 then
    let (prog, p) ← whole args[1]!
    let (act, q) ← whole args[4]!
    for s in starts do
      if s.prog == prog && s.act == act then
        let at_ := fun p a => mkAppN f #[args[0]!, p, args[2]!, args[3]!, a]
        let one ← inside (at_ · args[4]!) args[1]! prog p
        let two ← inside (at_ prog ·) args[4]! act q
        let all ← join e (at_ prog args[4]!) (at_ prog act) one two
        return some (s.result, ← join e (at_ prog act) s.result all (some s.proof))
    modify fun s => { s with asked := some (prog, act) }
    throwError "a run without a hypothesis"
  return none

/-- The value of `e` as far as its head goes, with a proof of `e = value` if evaluation alone does not show it. -/
partial def go (e : Lean.Expr) : Eval (Lean.Expr × Step) := withIncRecDepth do
  let e ← Family.plain e
  if let some r := (← get).memo[e]? then return r
  let r ← work e
  modify fun s => { s with memo := s.memo.insert e r }
  return r

/-- A range with an end that depends on the number, as the reader folds it. It stays as it is, since its form depends on the number. -/
partial def folded (e : Lean.Expr) : Eval (Option (Lean.Expr × Step)) := do
  let (``Cmp.mkOp, #[cmp, o, args]) := e.getAppFnArgs | return none
  let (o', p) ← go o
  unless o'.isAppOf ``Op.range do return none
  let (o', p') ← whole o'
  let (args', q) ← whole args
  unless args'.hasFVar do return none
  let some (_, [a, b]) := args'.listLit? | return none
  let int := fun (x : Lean.Expr) => x.isAppOfArity ``Core.lit 1 && x.appArg!.isAppOfArity ``V.int 1
  unless int a && int b do return none
  let put := fun o args => mkApp3 (mkConst ``Cmp.mkOp) cmp o args
  let one ← inside (put · args) o o' (← join o o' o' p p')
  let two ← inside (put o' ·) args args' q
  return some (put o' args', ← join e (put o' args) (put o' args') one two)

partial def work (e : Lean.Expr) : Eval (Lean.Expr × Step) := do
  if let some r ← answer e then return r
  if let some r ← folded e then return r
  let t ← head e
  if ← isValue t then return (t, none)
  let hooks := (← asking).1
  let from_ (next : Lean.Expr) (p : Step) : Eval (Lean.Expr × Step) := do
    let (v, q) ← go next
    return (v, ← join e next v p q)
  if let some r ← answer t then
    let (v, q) := r
    return ← (do let (w, r) ← go v; return (w, ← join e v w (← join e t v none q) r))
  if let some (x, put) ← waits t then
    let x' ← Family.plain x
    if x'.isApp && x'.getAppFn == hooks.cmp && (← answer x').isNone then
      let (v, p) ← settled t x'.appFn!.appArg! x'.appArg! put
      return ← from_ v p
    let (y, p) ← go x
    if y.isAppOf ``Cmp.mkOp then
      let (v, q) ← ranged y put
      return (v, ← join t (put y) v (← inside put x y p) (some q))
    if p.isNone && y.eqv x then throwError "a match on a number that varies: {y}"
    let (next, p) ← advance t put x y p
    return ← from_ next p
  if t == hooks.number then return (t, none)
  throwError "no value for every number: {t.getAppFn}"

/-- What reads a range that `folded` left as it is, if both forms give one value. -/
partial def ranged (e : Lean.Expr) (put : Lean.Expr → Lean.Expr) : Eval (Lean.Expr × Lean.Expr) := do
  let #[cmp, o, args] := e.getAppArgs | throwError "a range"
  let some (_, [a, b]) := args.listLit? | throwError "a range"
  let core := mkConst ``Core
  let list ← mkAppM ``List #[mkConst ``V]
  let show_ := fun (x v : Lean.Expr) (s : Step) => do mkExpectedTypeHint (← s.getDM (mkEqRefl v)) (← mkEq (put x) v)
  let read := fun (deep : Bool) (x : Lean.Expr) => if deep then whole (put x) else go (put x)
  let two := fun (deep : Bool) => withLocalDeclD `vs list fun vs => do
    let short := mkApp (mkConst ``Core.lit) (mkApp (mkConst ``V.list) vs)
    let long := mkApp2 (mkConst ``Core.op) o args
    let ((v, l), (w, r)) := (← read deep short, ← read deep long)
    unless v == w do return none
    return some (v, ← mkLambdaFVars #[vs] (← show_ short v l), ← show_ long v r)
  let some (v, l, r) ← (do if let some r ← two false then pure (some r) else two true)
    | throwError "a range up to a number that varies is read where its form matters"
  let f ← withLocalDeclD `x core fun x => mkLambdaFVars #[x] (put x)
  let rule ← mkAppOptM ``range_read #[none, some cmp, some o.appArg!, some a.appArg!.appArg!, some b.appArg!.appArg!, some f, some v, some l, some r]
  return (v, ← mkExpectedTypeHint rule (← mkEq (put e) v))

/-- As `go`, and the same for all that the value holds. Lists of numbers and what depends on the starts stay as they are. -/
partial def whole (e : Lean.Expr) : Eval (Lean.Expr × Step) := do
  let e ← instantiateMVars e
  let t ← whnfR (← inferType e)
  if t.isConstOf ``Int || t.isConstOf ``Nat then return ← linear e
  if t.isConstOf ``String then return (toExpr (← text e), none)
  if e.isAppOf ``numbers then return (e, none)
  if e.isAppOf ``Cmp.compact then return (e, none)
  let (v, p) ← go e
  let some (.ctorInfo c) := v.getAppFn.constName?.bind (← getEnv).find? | return (v, p)
  let mut (now, proof) := (v, p)
  for i in [c.numParams:v.getAppNumArgs] do
    let x := v.getAppArgs[i]!
    if ← isProp (← inferType x) then continue
    let (y, q) ← whole x
    let before := now
    let put := fun y => mkAppN before.getAppFn (before.getAppArgs.set! i y)
    now := put y
    proof ← join e before now proof (← inside put x y q)
  return (now, proof)
where
  text (e : Lean.Expr) : MetaM String := do
    if e.hasFVar then throwError "a name that depends on the number"
    match ← head e with
    | .lit (.strVal s) => pure s
    | _ => unsafe evalExpr String (mkConst ``String) e

end

end F0.V11.Count
