import V11AssumeFast
import V11Search

/-!
# Untrusted plans for assumptions

Evaluates the assumptions of a model without states and writes a `Plan` for each up to the first that is not true. The
plan only says where to cut. If the engine found them all true, then the values of a quantifier are not evaluated here,
only some of them, for the time that they take. The kernel evaluates all of them anyway.

No proof imports this module, and `Release` rejects one that does.
-/

namespace F0.V11.Search.Pieces
open SourceSem (Res)
open Piece (Plan)

/-- Microseconds that a leaf should take in the interpreter. -/
def grain : Nat := 40000

/-- What takes longer than this is taken apart, if it can be. -/
def heavy : Nat := 100000

/-- The same for the values of a quantifier that the engine found true. The kernel shares work within one of them. -/
def whole : Nat := 1500000

/-- The microseconds of each leaf so far, by its number. -/
abbrev Planner := StateT (Array Nat) IO

def fail {α} (why : String) : Planner α := throw (IO.userError why)

private def elapsed (start : Nat) : Planner Nat := do
  return ((← IO.monoNanosNow) - start) / 1000 + 1

def timed {α} (f : Unit → α) : Planner (α × Nat) := do
  let start ← IO.monoNanosNow
  let r ← IO.lazyPure f
  return (r, ← elapsed start)

def leaf (us : Nat) (r : Option V) : Planner Plan := do
  let id := (← get).size
  modify (·.push us)
  return .leaf id r

/-- Can `Around.prove` take it apart? -/
def splits : Core → Bool
  | .op .. | .con .. | .list .. | .ite .. | .let_ .. | .call .. | .all .. | .exists_ .. | .collect .. => true
  | _ => false

/-- The place where a budget ends, which may only mean that the set has to be left unlisted. -/
def tooMany : SourceSem.Gap → Bool
  | .frame w => w == "set budget"
  | _ => false

def value (r : Res V) : Planner (Option V) := match r with
  | .ok v => return some v
  | .fault => return none
  | .gap g => fail (gapText g)

def listed (r : Option V) : Planner (Option (List V)) := match r with
  | some (.list vs) => return some vs
  | none => return none
  | _ => fail "elements"

structure Setting where
  prog : Prog

/-- The first number from `a` on at which one evaluation no longer shows that `b` is true. It shows it before `good`
and not up to `bad`. -/
partial def Setting.edge (s : Setting) (a : Int) (n : Nat) (env : List V) (b : Core) (good bad : Int) : Int :=
  if bad - good ≤ 1 then bad else
  let mid := (good + bad) / 2
  if affineTrue s.prog a mid n env b then s.edge a n env b mid bad else s.edge a n env b good mid

/-- A call with no operands measures exactly the expression we would
time again on entering its body, even for a fault or a gap. -/
theorem eval_nullary {p : Prog} {f : Nat} {b : Core} (h : nth p.funcs f = some b)
    (k : Nat) (env : List V) : eval p (k + 1) env (.call f []) = eval p k [] b := by
  simp only [eval, interp, evalStep, evCall, evals, Res.bind, h, frame]

private def finishOp (ev : Core → Res V) (o : Op) (rest : List Core) (first : Res V) : Res V :=
  first.bind fun v => (evals ev rest).bind fun vs => apply o (v :: vs)

theorem eval_first (p : Prog) (k : Nat) (env : List V) (o : Op) (x : Core) (xs : List Core) :
    eval p (k + 1) env (.op o (x :: xs)) =
      finishOp (eval p k env) o xs (eval p k env x) := by
  simp only [eval, interp, evalStep, evals, finishOp]
  cases (interp p k).ev env x <;> cases evals ((interp p k).ev env) xs <;> rfl

private def finishCollect (ev : Eval) (env : List V) (b : Core) (domain : Res V) : Res V :=
  (elements domain).bind fun vs =>
    (gather (fun v => ev (v :: env) b) vs).bind fun xs => .ok (.list xs)

theorem eval_domain (p : Prog) (k : Nat) (env : List V) (d b : Core) :
    eval p (k + 1) env (.collect d b) =
      finishCollect (eval p k) env b (eval p k env d) := by
  rfl

/-- Time the same evaluation as eval_first or eval_domain. The last
component counts consecutive first operands or domains that took more
than heavy on their own. Other operands still get fresh measurements. -/
private def Setting.trial (s : Setting) (n : Nat) (env : List V) (e : Core) :
    Planner (Res V × Nat × Nat) := do
  match n, e with
  | k + 1, .op o (x :: xs) =>
    let start ← IO.monoNanosNow
    let (first, us, depth) ← s.trial k env x
    let r ← IO.lazyPure fun _ => finishOp (eval s.prog k env) o xs first
    return (r, ← elapsed start, if us > heavy then depth + 1 else 0)
  | k + 1, .collect d b =>
    let start ← IO.monoNanosNow
    let (domain, us, depth) ← s.trial k env d
    let r ← IO.lazyPure fun _ => finishCollect (eval s.prog k) env b domain
    return (r, ← elapsed start, if us > heavy then depth + 1 else 0)
  | _, _ =>
    let (r, us) ← timed fun _ => eval s.prog n env e
    return (r, us, 0)

mutual
/-- `known` is the engine result. A positive `measured` includes this
expression in a chain already timed above the split threshold. An
indivisible expression still needs its value and time for the leaf. -/
partial def Setting.go (s : Setting) (n : Nat) (env : List V) (e : Core) (known : Option V)
    (measured := 0) : Planner Plan := do
  let k + 1 := n | fail "fuel"
  if let some plan ← s.past k env e then return plan
  let mut measuredFirst := measured - 1
  if (known.isNone && measured == 0) || !splits e then
    let (r, us, first) ← s.trial n env e
    measuredFirst := first
    match r with
    | .gap g => unless splits e && tooMany g do fail (gapText g)
    | r => if us ≤ heavy || !splits e then return ← leaf us (← value r)
  match e with
  | .op o es =>
    let (plans, vs) ← s.operands k env es measuredFirst
    let some vs := vs | return .operands none plans
    match o, vs with
    | .maps, _ => match apply o vs with
      | .gap g => fail (gapText g)
      | r => return .operands (← value r) plans
    | _, _ => return .operands (← value (applyU o vs)) plans
  | .con i es =>
    let (plans, vs) ← s.operands k env es
    return .operands (vs.map (.con i ·)) plans
  | .list es =>
    let (plans, vs) ← s.operands k env es
    return .operands (vs.map .list) plans
  | .ite c t e =>
    let first ← s.go k env c none
    match first.result with
    | some (.bool b) => return .onward [first] (some (← s.go k env (if b then t else e) known))
    | none => return .onward [first] none
    | _ => fail "condition"
  | .let_ x b =>
    let first ← s.go k env x none
    match first.result with
    | some v => return .onward [first] (some (← s.go k (v :: env) b known))
    | none => return .onward [first] none
  | .call f es =>
    let (plans, vs) ← s.operands k env es
    let some vs := vs | return .onward plans none
    let some b := nth s.prog.funcs f | fail "function"
    -- By eval_nullary the caller has already timed this body. With
    -- operands the time includes their evaluation, so measure afresh.
    let measuredBody := if es.isEmpty && known.isNone then 1 else 0
    return .onward plans (some (← s.go k (frame vs []) b known measuredBody))
  | .all d b => s.quantifier true k env d b (known matches some (.bool true))
  | .exists_ d b => s.quantifier false k env d b false
  | .collect d b =>
    let dom ← s.go k env d none measuredFirst
    let some vs ← listed dom.result | return .values none dom []
    let mut steps := #[]
    let mut out : Array V := #[]
    let mut chunk : Array V := #[]
    let mut (count, time) := (0, 0)
    for v in vs do
      let (r, us) ← timed fun _ => eval s.prog k (v :: env) b
      let gap ← match r with
        | .gap g => if tooMany g then pure true else fail (gapText g)
        | _ => pure false
      if gap || us > heavy || r matches .fault || time > grain then
        if count > 0 then steps := steps.push (count, ← leaf time (some (.list chunk.toList)))
        (chunk, count, time) := (#[], 0, 0)
      if gap || us > heavy || r matches .fault then
        let plan ← if r matches .fault then leaf us none else s.go k (v :: env) b none
        steps := steps.push (1, plan)
        let some ys ← listed plan.result | return .values none dom steps.toList
        out := out ++ ys
      else
        let some ys ← listed (← value r) | fail "collected value"
        (chunk, count, time) := (chunk ++ ys, count + 1, time + us)
        out := out ++ ys
    if count > 0 then steps := steps.push (count, ← leaf time (some (.list chunk.toList)))
    return .values (some (.list out.toList)) dom steps.toList
  | _ => fail "no rule"

partial def Setting.operands (s : Setting) (n : Nat) (env : List V) (args : List Core)
    (measuredFirst := 0) : Planner (List Plan × Option (List V)) :=
  match args with
  | [] => return ([], some [])
  | e :: es => do
    let plan ← s.go n env e none measuredFirst
    let some v := plan.result | return ([plan], none)
    let (plans, vs) ← s.operands n env es
    return (plan :: plans, vs.map (v :: ·))

/-- A range or the tables of a comprehension, if there are so many that a rule is likely to be cheaper than a list. -/
partial def Setting.past (s : Setting) (k : Nat) (env : List V) (e : Core) : Planner (Option Plan) := do
  let j + 1 := k | return none
  match e with
  | .all (.op (.range inc) [lo, hi]) b =>
    let (.ok (.int a), .ok (.int z)) := (eval s.prog j env lo, eval s.prog j env hi) | return none
    let last := lastOf z inc
    if last - a < 4096 then return none
    let ends := Plan.range (← leaf 1 (some (.int a))) (← leaf 1 (some (.int z)))
    if affineTrue s.prog a last k env b then return some (ends none)
    let x := s.edge a k env b (a - 1) last
    let here ← s.go k (.int x :: env) b none
    -- No rule shows it, so all of the range is listed.
    if here.result matches some (.bool true) then return none
    return some (ends (some (x, here)))
  | .collect (.op .maps [ks, vs]) b =>
    let (.ok (.list keys), .ok (.list vals)) := (eval s.prog j env ks, eval s.prog j env vs) | return none
    if vals.length ^ keys.length ≤ 4096 then return none
    let columns := columnsOf keys vals
    -- Some tables show how long one takes.
    let most := columns.foldl (fun n c => max n c.length) 0
    let some_ := (List.range (min most 16)).filterMap fun i => columns.mapM fun c => c[i * c.length / min most 16]?
    let (_, us) ← timed fun _ => some_.map fun t => (evalU s.prog k (.list t :: env) b) matches .fault
    let filled ← s.fill (fun t => evalU s.prog k (t :: env) b) (us / max 1 some_.length + 1) columns []
    return some (.tables filled.result (← leaf 1 (some (.list keys))) (← leaf 1 (some (.list vals))) filled)
  | _ => return none

/-- What the tables that start with `done` give. `each` is the time of one. -/
partial def Setting.fill (s : Setting) (f : V → Res V) (each : Nat) (columns : List (List V)) (done : List V) : Planner Plan := do
  let size := columns.foldl (· * ·.length) 1
  match columns with
  | column :: rest =>
    if size * each > grain then
      let mut plans := #[]
      let mut out : Array V := #[]
      for entry in column do
        let plan ← s.fill f each rest (done ++ [entry])
        plans := plans.push plan
        let some xs ← listed plan.result | return .entries none plans.toList
        out := out ++ xs
      return .entries (some (.list out.toList)) plans.toList
  | [] => pure ()
  let (r, us) ← timed fun _ => F0.V11.sift f columns done
  match r with
  | .ok xs => leaf us (some (.list xs))
  | .fault => leaf us none
  | .gap g => fail (gapText g)

/-- The values up to the first that decides. If the engine has found the body true at each, only some are evaluated. -/
partial def Setting.quantifier (s : Setting) (all : Bool) (k : Nat) (env : List V) (d b : Core) (known : Bool) : Planner Plan := do
  let dom ← s.go k env d none
  let some vs ← listed dom.result | return .values none dom []
  let mut steps := #[]
  let same_ := some (V.bool all)
  if known && vs.length > 6 then
    let few := (List.range 5).filterMap fun i => vs[i * vs.length / 5]?
    let (rs, us) ← timed fun _ => few.map fun v => (eval s.prog k (v :: env) b) matches .ok (.bool true)
    unless rs.all (·) do fail "the engine found another result"
    let each := us / few.length + 1
    if each ≤ whole then
      let count := max 1 (grain / each)
      let mut left := vs.length
      while left > 0 do
        let now := min count left
        steps := steps.push (now, ← leaf (now * each) same_)
        left := left - now
    else for v in vs do steps := steps.push (1, ← s.go k (v :: env) b same_)
    return .values same_ dom steps.toList
  let mut (count, time) := (0, 0)
  for v in vs do
    let (r, us) ← timed fun _ => eval s.prog k (v :: env) b
    let gap ← match r with
      | .gap g => if tooMany g then pure true else fail (gapText g)
      | _ => pure false
    let same := r matches .ok (.bool _) && (r matches .ok (.bool true)) == all
    if gap || us > heavy || !same || time > grain then
      if count > 0 then steps := steps.push (count, ← leaf time same_)
      (count, time) := (0, 0)
    if gap || us > heavy || !same then
      let plan ← if gap || us > heavy then s.go k (v :: env) b (if known then same_ else none) else leaf us (← value r)
      steps := steps.push (1, plan)
      match plan.result with
      | some (.bool found) => if found != all then return .values plan.result dom steps.toList
      | none => return .values none dom steps.toList
      | _ => fail "quantifier"
    else (count, time) := (count + 1, time + us)
  if count > 0 then steps := steps.push (count, ← leaf time same_)
  return .values same_ dom steps.toList
end

/-- The outcome with its plans, and the microseconds of each leaf. The engine found the first `agreed` assumptions
true. -/
def plan (c : AssumeContext) (agreed : Nat) : IO (Piece.Found × Array Nat) := do
  let run : Planner Piece.Found := do
    let mut plans := #[]
    for (a, i) in c.assumptions.zipIdx do
      let p ← Setting.go ⟨c.prog⟩ budget [] (.call a.pred []) (if i < agreed then some (.bool true) else none)
      plans := plans.push p
      match p.result with
      | some (.bool true) => pure ()
      | some (.bool false) => return ⟨"false", a.at_.index, plans.toList⟩
      | none => return ⟨"undefined", a.at_.index, plans.toList⟩
      | _ => fail "assumption"
    return ⟨"checked", 0, plans.toList⟩
  run.run #[]

end F0.V11.Search.Pieces
