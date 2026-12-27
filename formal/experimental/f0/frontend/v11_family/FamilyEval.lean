import FamilyLoad
import Lean.Meta.Tactic.Delta

/-!
# Evaluation with facts about the names

The kernel evaluates the reader with the names of the atoms as a variable. Admission is one place where that is not enough. If a source
quantifies over `T` in `fairness`, or lists `T` in `symmetry`, admission checks that `T` has atoms and that their names differ, and for a
variable list of names both are facts and no computation.

`reduce` goes on from there. Where the kernel stops, it looks at the term that the evaluation waits for. If that is one of the given facts, it puts
the value in, and otherwise it goes on inside. It returns the value with a proof, which the kernel checks as any other.
Unfolding shortcuts for the module walker change the cost, not the equation to be proved.
-/

namespace F0.V11.Family
open Surface

theorem eraseDups_distinct : ∀ {xs : List String}, distinct xs = true → xs.eraseDups = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    have rest : (xs.filter fun b => !b == x) = xs := List.filter_eq_self.mpr fun b hb => by
      by_cases e : b = x
      · subst e
        have := List.contains_iff_mem.mpr hb
        rw [h.1] at this
        cases this
      · simp [e]
    rw [List.eraseDups_cons, rest, eraseDups_distinct h.2]

/-- The test of admission that the names of the atoms differ. -/
theorem names_apart {ls : List Ident} (h : distinct (ls.map (·.text)) = true) :
    ((ls.map (·.text)).eraseDups.length == ls.length) = true := by
  rw [eraseDups_distinct h, List.length_map]
  exact beq_self_eq_true _

theorem ite_yes {α} {c : Prop} [d : Decidable c] {a b : α} (h : decide c = true) : ite c a b = a := ite_eq_left (of_decide_eq_true h)

theorem ite_no {α} {c : Prop} [d : Decidable c] {a b : α} (h : decide c = false) : ite c a b = b := ite_eq_right (of_decide_eq_false h)

open Lean Meta

/-- The weak head normal form that the kernel finds. -/
def head (e : Lean.Expr) : MetaM Lean.Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e) with
  | .ok r => pure r
  | .error x => throwError "the kernel cannot evaluate {e.getAppFn}: {x.toMessageData (← getOptions)}"

/-- What evaluation may use: a proof of an equation. -/
structure Fact where
  left : Lean.Expr
  right : Lean.Expr
  proof : Lean.Expr
  key : Option String

def Fact.of (proof : Lean.Expr) (key : Option String := none) : MetaM Fact := do
  let some (_, l, r) := (← inferType proof).eq? | throwError "a fact that is no equation"
  pure ⟨l, r, proof, key⟩

private def same (a b : Lean.Expr) : MetaM Bool := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
  | .ok r => pure r
  | .error _ => pure false

/-- Recognize the string in a search predicate such as `fun a => a.key == name && ...`.
This only filters candidates. The full equation still has to match. -/
private def searchKey (e : Lean.Expr) : MetaM (Option String) := do
  unless e.isAppOfArity ``List.any 3 do return none
  let p := e.appArg!.headBeta
  unless p.isLambda do return none
  let b := p.bindingBody!
  let eq := if b.isAppOfArity ``Bool.and 2 then b.appFn!.appArg! else b
  unless eq.isAppOfArity ``BEq.beq 4 && !eq.appArg!.hasLooseBVars do return none
  let .lit (.strVal k) ← head eq.appArg! | return none
  return some k

/-- The value of `e` that a fact gives, with the proof of `e = value`. -/
private def known (facts : List Fact) (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let key ← searchKey e
  for f in facts do
    if key.isSome && f.key.isSome && key != f.key then continue
    if e.getAppFn.isConst && e.getAppFn == f.left.getAppFn && e.getAppNumArgs == f.left.getAppNumArgs then
      -- Many lookups scan the same computed list. Compare predicates before
      -- asking the kernel to reconstruct the list for each candidate.
      if e.isAppOfArity ``List.find? 3 && !(← same e.appFn!.appArg! f.left.appFn!.appArg!) then continue
      if (e.isAppOfArity ``List.any 3 || e.isAppOfArity ``F0.V11.Link.find 2) && !(← same e.appArg! f.left.appArg!) then continue
      -- Comparing domains with different environments can unfold the entire
      -- enumeration of a symbolic type. Match the loader environment first.
      if e.isAppOfArity ``domainOf 2 && !(← same e.appFn!.appArg! f.left.appFn!.appArg!) then continue
      if ← same e f.left then return some (f.right, f.proof)
  return none

/-- Is this a value, as far as its head goes? -/
def isValue (e : Lean.Expr) : MetaM Bool := do
  if e.isLambda || e.isForall || e.isSort || e.isLit then return true
  let .const n _ := e.getAppFn | return false
  return (← getEnv).find? n matches some (.ctorInfo _)

/-- The term that the evaluation of `e` waits for, and `e` as a function of it. -/
def stuckOn (e : Lean.Expr) : MetaM (Option (Lean.Expr × (Lean.Expr → Lean.Expr))) := do
  let (f, args) := (e.getAppFn, e.getAppArgs)
  match f with
  | .proj s i x => return some (x, fun y => mkAppN (.proj s i y) args)
  | .const n _ =>
    let some (.recInfo r) := (← getEnv).find? n | return none
    let i := r.getMajorIdx
    let some x := args[i]? | return none
    if i + 1 == args.size then return some (x, fun y => mkAppN f (args.set! i y))
    -- A trailing branch can take a proof about the scrutinee (e.g. the
    -- failure branch of `let .ok r := ... | ...`). Move those occurrences
    -- too, using a fresh variable so substitution under binders avoids capture.
    let hole := mkFVar (← mkFreshFVarId)
    let rest := (args.extract (i + 1) args.size).map fun a =>
      (a.replace fun u => if u == x then some hole else none).abstract #[hole]
    let start := mkAppN f (args.extract 0 i)
    return some (x, fun y => mkAppN (mkApp start y) (rest.map (·.instantiate1 y)))
  | _ => return none

/-- Reduce the head of `e` as long as that takes no definition and no evaluation of another term. -/
partial def plain (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.headBeta
  let args := e.getAppArgs
  match e.getAppFn with
  | .mdata _ f => plain (mkAppN f args)
  | .lam .. => if args.isEmpty then return e else plain e
  | .letE _ _ v b _ => plain (mkAppN (b.instantiate1 v) args)
  | .proj _ i x =>
    let some (.ctorInfo c) := x.getAppFn.constName?.bind (← getEnv).find? | return e
    let some y := x.getAppArgs[c.numParams + i]? | return e
    plain (mkAppN y args)
  | .const n us =>
    let some (.recInfo r) := (← getEnv).find? n | return e
    let some x := args[r.getMajorIdx]? | return e
    let some name := x.getAppFn.constName? | return e
    let some rule := r.rules.find? (·.ctor == name) | return e
    let given := args.extract 0 r.getFirstIndexIdx ++ x.getAppArgs.extract (x.getAppNumArgs - rule.nfields) x.getAppNumArgs
    plain (mkAppN (mkAppN (rule.rhs.instantiateLevelParams r.levelParams us) given) (args.extract (r.getMajorIdx + 1) args.size))
  | _ => return e

/-- An equation, or nothing if both sides are the same by evaluation. -/
private abbrev Step := Option Lean.Expr

/-- From `x = y` to `put x = put y`. If the type of the term depends on `x`, the kernel refuses this step. -/
private def inside (put : Lean.Expr → Lean.Expr) (x y : Lean.Expr) (p : Step) : MetaM Step := p.mapM fun p => do
  let (α, β) := (← inferType x, ← inferType (put x))
  let hole := Lean.Expr.lam `x α (put (.bvar 0)) .default
  -- Keep the inferred endpoints until the outer equation in `reduce`. A type
  -- hint at each step makes the kernel compare the same large terms repeatedly.
  return mkAppN (mkConst ``congrArg [← getLevel α, ← getLevel β]) #[α, β, x, y, hole, p]

/-- Is this a list or a number? A function by recursion on one of these needs all of it. -/
private def recursive (x : Lean.Expr) : MetaM Bool := do
  let t ← whnfR (← inferType x)
  return t.isAppOf ``List || t.isConstOf ``Nat

-- Admission can ask for the same module resolution several times. Share its
-- value and equality proof only within a single reduction, where the local
-- names and facts are fixed. `stuck` only guides unfolding.
private abbrev EvalM := MonadCacheT Lean.Expr (Lean.Expr × Step) MetaM

/-- Expose the fixed prefix of a symbol list once. Stop at a symbolic tail.
Only definitional reduction is used here, including for the lookup keys. -/
private partial def scopeHead (e : Lean.Expr) : MetaM Lean.Expr := do
  let v ← head e
  if v.isAppOf ``F0.Modules.Scope.mk || v.isAppOf ``F0.Modules.Types.mk then
    return mkAppN v.getAppFn (← v.getAppArgs.mapM scopeHead)
  if v.isAppOfArity ``List.cons 3 && v.getAppArgs[0]!.isConstOf ``F0.Modules.Symbol then
    return mkApp2 v.appFn!.appFn! (← scopeHead v.appFn!.appArg!) (← scopeHead v.appArg!)
  if v.isAppOfArity ``F0.Modules.Symbol.mk 4 then
    return mkAppN v.getAppFn (v.getAppArgs.set! 0 (← head v.getAppArgs[0]!))
  return v

/-- Function bodies and model settings repeatedly project the same scope. -/
private def shareScope (e : Lean.Expr) : EvalM Lean.Expr := do
  unless e.isAppOfArity ``F0.Modules.Scope.function 2 || e.isAppOfArity ``F0.Modules.Scope.setting 2 do return e
  let arg := e.appFn!.appArg!
  let (scope, proof) ← checkCache arg fun _ => do
    return (← scopeHead arg, (none : Step))
  if proof.isSome then return e
  return mkApp2 e.getAppFn scope (← head e.appArg!)

mutual

/-- The value of `e`, with a proof of `e = value` if evaluation alone does not show it. If there is no value, the error says why. -/
private partial def go (facts : List Fact) (e : Lean.Expr) (stuck := false) :
    EvalM (Lean.Expr × Step) := checkCache e fun _ => do
  -- A fact is looked for before the term that the fact is about is opened.
  let e ← shareScope (← plain e)
  if let some (v, p) ← known facts e then return (v, some p)
  -- Unfolding a definition does not remove a blockage. Only ask the kernel
  -- to run again after substituting a proved value or entering a new term.
  let t ← if stuck then pure e else head e
  if ← isValue t then return (t, none)
  let from_ (next : Lean.Expr) (p : Step) : EvalM (Lean.Expr × Step) := do
    -- After replacing a bind's scrutinee, open the continuation directly.
    let (v, q) ← go facts next (p.isNone || t.isAppOf ``Except.rec)
    return (v, ← mkEqTrans? p q)
  if e.isAppOfArity ``ite 5 then
    let #[α, c, d, a, b] := e.getAppArgs | unreachable!
    let test := mkApp2 (mkConst ``Decidable.decide) c d
    let (v, p) ← go facts test
    let (next, lemma_) ← match v with
      | .const ``Bool.true _ => pure (a, ``ite_yes)
      | .const ``Bool.false _ => pure (b, ``ite_no)
      | _ => throwError "a condition with the value {v}"
    let some p := p | return ← from_ next none
    let p ← mkExpectedTypeHint p (← mkEq test v)
    return ← from_ next (some (mkAppN (mkConst lemma_ e.getAppFn.constLevels!) #[α, c, d, a, b, p]))
  -- For a chain of binds the kernel has already reached the blocked match.
  -- Resume there instead of replaying the whole computation at each wrapper.
  -- Elsewhere keep opening one step at a time so we see tests before they
  -- unfold past a fact, and can use the lemmas for dependent conditions above.
  let blocked := if t.isAppOf ``Except.rec then t else e
  if let some (x, put) ← stuckOn blocked then
    -- Follow a blocked bind directly. Reducing its scrutinee from scratch
    -- walks the rest of the same expression at every level. Building scopes
    -- and collecting types precede the symbolic atom lookup and compute directly.
    let skip := blocked.isAppOf ``Except.rec && !x.isAppOf ``F0.Modules.scopes && !x.isAppOf ``F0.Modules.collectTypes
    let (y, p) ← go facts x skip
    return ← from_ (put y) (← inside put x y p)
  -- Open a blocked action before trying to normalize every list it takes.
  if stuck && (← inferType e).isAppOf ``Except then
    if let some next ← delta? e then return ← go facts next true
  -- The arguments of a recursive function come first.
  for (x, i) in e.getAppArgs.zipIdx do
    if ← recursive x then
      unless ← isValue (← head x) do
        let put := fun y => mkAppN e.getAppFn (e.getAppArgs.set! i y)
        let (y, p) ← whole facts x
        if p.isSome then return ← from_ (put y) (← inside put x y p)
  let some next ← delta? e | throwError "no value under all names: {e}"
  go facts next true

/-- As `go`, and the same for what the value holds, as far as that has values. -/
private partial def whole (facts : List Fact) (e : Lean.Expr) : EvalM (Lean.Expr × Step) := do
  let (v, p) ← go facts e
  let some (.ctorInfo c) := v.getAppFn.constName?.bind (← getEnv).find? | return (v, p)
  let mut (now, proof) := (v, p)
  for i in [c.numParams:v.getAppNumArgs] do
    let x := v.getAppArgs[i]!
    let (y, q) ← try whole facts x catch _ => pure (x, none)
    let before := now
    let put := fun y => mkAppN before.getAppFn (before.getAppArgs.set! i y)
    now := put y
    proof ← mkEqTrans? proof (← inside put x y q)
  return (now, proof)

end

/-- The value of `e` and a proof of `e = value`. Use `stuck` to start by
unfolding when a known equation is needed at the first match. -/
def reduce (facts : List Fact) (e : Lean.Expr) (stuck := false) : MetaM (Lean.Expr × Lean.Expr) := do
  let (v, p) ← (go facts e stuck).run
  return (v, ← mkExpectedTypeHint (← p.getDM (mkEqRefl v)) (← mkEq e v))

end F0.V11.Family
