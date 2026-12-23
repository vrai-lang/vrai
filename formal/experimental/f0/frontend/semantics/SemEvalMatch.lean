import SemSystem

/- Scalar match as an ordered source decision. No changes to the frozen evaluator. -/
namespace SemEvalMatch
open Surface SourceSem

inductive Plan where
  | yieldArm (body : Expr)
  | test (literal body : Expr) (site : Span) (rest : Plan)

/-- Surface form consumed by the existing equality-dispatch induction reader. -/
def render (x : Expr) : Plan → Expr
  | .yieldArm b => b
  | .test k b s rest =>
    .mk (.if_ (.mk (.binary .eq x k) s) (.mk [] b s) (some (render x rest))) s

-- Fuel is charged exactly as in the corresponding conditional. The scrutinees
-- admitted below are pure reads. No unselected arm contributes a fault.
def compareAt (ctx : Ctx) (env : Env) (x k : Expr) : Nat → Res Bool
  | 0 => .gap .fuel
  | n+1 => do
    let v ← eval n ctx env x
    let key ← eval n ctx env k
    pure (decide (v = key))

theorem compare_eq (ctx env x k s n) :
    boolOf (eval n ctx env (.mk (.binary .eq x k) s)) = compareAt ctx env x k n := by
  cases n with
  | zero => rfl
  | succ n =>
    change boolOf (Res.bind (eval n ctx env x) fun v =>
        Res.bind (eval n ctx env k) fun key => .ok (.bool (decide (v = key)))) =
      Res.bind (eval n ctx env x) fun v =>
        Res.bind (eval n ctx env k) fun key => .ok (decide (v = key))
    cases eval n ctx env x <;> cases eval n ctx env k <;> rfl

def runPlan (ctx : Ctx) (env : Env) (x : Expr) : Plan → Nat → Run
  | .yieldArm b, n => run n ctx env b
  | .test .., 0 => .gap .fuel
  | .test k b _ rest, n+1 =>
    match compareAt ctx env x k n with
    | .ok true => run n ctx env b
    | .ok false => runPlan ctx env x rest n
    | .gap g => .gap g
    | .fault => .done [] true

def evalPlan (ctx : Ctx) (env : Env) (x : Expr) : Plan → Nat → Res Val
  | .yieldArm b, n => eval n ctx env b
  | .test .., 0 => .gap .fuel
  | .test k b s rest, n+1 => do
    if ← compareAt ctx env x k n then evalBlock n ctx env (.mk [] b s)
    else evalPlan ctx env x rest n

/-- Raw action equality includes duplicates, order, disabling and fault flags. -/
theorem run_render (ctx env x plan n) :
    runPlan ctx env x plan n = run n ctx env (render x plan) := by
  induction plan generalizing n with
  | yieldArm b => rfl
  | test k b s rest ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [runPlan, render, run]
      simp only [compare_eq, ih]
      cases compareAt ctx env x k n with
      | ok v => cases v <;> rfl
      | _ => rfl

theorem eval_render (ctx env x plan n) :
    evalPlan ctx env x plan n = eval n ctx env (render x plan) := by
  induction plan generalizing n with
  | yieldArm b => rfl
  | test k b s rest ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [evalPlan, render, eval]
      simp only [support, compare_eq, ih]

inductive Scalar where
  | integer
  | boolean
  | enumeration (owner : String) (labels : List String)

def scalar (ctx : Ctx) (bound : List String) (x : Expr) : Option Scalar := do
  let some t := tyOf ctx budget (bound.map (·, none)) x | none
  match t with
  | .int | .range .. => return .integer
  | .bool => return .boolean
  | .variant owner =>
    let [(_,cs)] := ctx.frame.ctors.filter (·.1 == owner) | none
    let names := cs.map (·.name.text)
    guard (!names.isEmpty && names.eraseDups == names)
    for c in cs do
      let .none := c.payload | none
    return .enumeration owner names
  | _ => none

-- A literal key is resolved in its declared domain, never by ordinal alone.
private def literal (ctx : Ctx) (bound : List String) (t : Scalar) (p : Pattern) :
    Option (Val × Expr) := do
  match t,p with
  | .integer, .mk (.int z) s =>
    guard (inRange z)
    return (.int z, .mk (.int z) s)
  | .boolean, .mk (.bool b) s => return (.bool b, .mk (.bool b) s)
  | .enumeration owner names, .mk (.path path) s =>
    let name ← match path.segments with
      | [k] => do
        guard (!bound.contains k.text && !ctx.frame.constTys.any (·.1 == k.text))
        guard ((ctx.frame.ctors.flatMap (·.2)).countP (·.name.text == k.text) == 1)
        pure k.text
      | [o,k] => do guard (o.text == owner); pure k.text
      | _ => none
    let i ← indexOf name names
    return (.ctor owner i .nil, .mk (.path path) s)
  | _,_ => none

def complete (t : Scalar) (seen : List Val) : Bool :=
  match t with
  | .integer => false
  | .boolean => seen.contains (.bool false) && seen.contains (.bool true)
  | .enumeration owner names =>
    (List.range names.length).all fun i => seen.contains (.ctor owner i .nil)

-- Validate even shadowed keys. The first wildcard consumes the suffix.
private def build (ctx : Ctx) (bound : List String) (t : Scalar) (seen : List Val) :
    List Arm → Option Plan
  | [] => none
  | .mk p b s :: rest => do
    if let .mk .wild _ := p then
      for .mk later _ _ in rest do
        if let .mk .wild _ := later then continue
        let _ ← literal ctx bound t later
      return .yieldArm b
    let (v,k) ← literal ctx bound t p
    if rest.isEmpty then
      guard (complete t (v :: seen))
      return .yieldArm b
    return .test k b s (← build ctx bound t (v :: seen) rest)

def plan (ctx : Ctx) (bound : List String) (x : Expr) (arms : List Arm) : Option Plan := do
  let t ← scalar ctx bound x
  let tree ← build ctx bound t [] arms
  -- Even a wildcard-only match must force a faulting scrutinee.
  match tree with
  | .yieldArm b => return .test x b (exprSpan x) tree
  | _ => return tree

-- A final constructor can serve as the default only on the checked domain.
def member : Scalar → Val → Prop
  | .boolean, .bool _ => True
  | .enumeration owner labels, .ctor name i .nil => owner = name ∧ i < labels.length
  | .integer, .int z => inRange z
  | _, _ => False

theorem last_key {t seen k v} (full : complete t (k :: seen))
    (typed : member t v) (miss : v ∉ seen) : v = k := by
  suffices v ∈ k :: seen from (List.mem_cons.mp this).resolve_right miss
  cases t with
  | integer => contradiction
  | boolean =>
    cases v <;> simp [member] at typed
    simp only [complete, Bool.and_eq_true, List.contains_iff_mem] at full
    rename_i b
    cases b
    · exact full.1
    · exact full.2
  | enumeration owner names =>
    cases v <;> try contradiction
    rename_i name i args
    cases args <;> try contradiction
    obtain ⟨rfl, hi⟩ := typed
    exact List.contains_iff_mem.mp (List.all_eq_true.mp full i (List.mem_range.mpr hi))

/-- Local evaluation also works without installing a new global evaluator. -/
def evalExpr (ctx : Ctx) (env : Env) (bound : List String) (n : Nat) (e : Expr) : Res Val :=
  match e with
  | .mk (.match_ x arms) s =>
    match plan ctx bound x arms with
    | none => .gap (.construct "match" s)
    | some tree => evalPlan ctx env x tree n
  | _ => eval n ctx env e

theorem eval_compatible {ctx env bound n e} (old : handled e) :
    evalExpr ctx env bound n e = eval n ctx env e := by
  obtain ⟨k, s⟩ := e
  cases k <;> first | rfl | contradiction

def runExpr (ctx : Ctx) (env : Env) (bound : List String) (n : Nat) (e : Expr) : Run :=
  match e with
  | .mk (.match_ x arms) s =>
    match plan ctx bound x arms with
    | none => .gap (.construct "match" s)
    | some tree => runPlan ctx env x tree n
  | _ => run n ctx env e

theorem run_compatible {ctx env bound n e}
    (old : ∀ x arms s, e ≠ Expr.mk (.match_ x arms) s) :
    runExpr ctx env bound n e = run n ctx env e := by
  obtain ⟨k, s⟩ := e
  cases k <;> first | rfl | exact False.elim (old _ _ _ rfl)

end SemEvalMatch
