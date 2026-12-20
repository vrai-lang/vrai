import SemEval

/-!
# Load, initialization, steps and predicates (#531)

The observable behavior of a selected model, read from the source alone.

* Load evaluates every constant once, in dependency order, including unused ones, and stops
  at the first fault. Only then are the assumptions evaluated, in list order, to the first
  result that is not `true`. Only then is init run.
* Init faults outrank every start. An empty start set is reported separately.
* A step observes the candidates of `next` in order, with duplicates, and a fault flag.
* Predicates are the generated range check (slot 0, when the state type declares a bound)
  and then every requested invariant in list order, duplicates included.
-/

namespace SourceSem
open Surface

/-- Evaluation fuel. Exhausting it is a gap, never a fault. -/
def budget : Nat := 512

/-- Single-segment names an expression mentions. It visits every form `eval` and `run`
evaluate, so a constant's dependencies are complete for the forms this slice reads. -/
def names : Nat → Expr → List String
  | 0, _ => []
  | n + 1, .mk k _ =>
    let go := names n
    let blk : Block → List String := fun
      | .mk ss t _ => (ss.flatMap fun
          | .let_ _ _ e _ => go e
          | .require e _ => go e
          | .requireLet _ e _ => go e) ++ go t
    let dom : Binder → List String := fun
      | .mk _ (.in_ e) _ => go e
      | .mk _ (.type _) _ => []
    match k with
    | .path ⟨[x], _⟩ => [x.text]
    | .set xs | .seq xs => xs.flatMap go
    | .unary _ a | .field a _ => go a
    | .binary _ a b | .index a b | .range a b _ => go a ++ go b
    | .if_ c t o => go c ++ blk t ++ (o.map go).getD []
    | .block b => blk b
    | .struct _ _ fs base =>
      (fs.flatMap fun (x, e) => match e with | some e => go e | none => [x.text]) ++ (base.map go).getD []
    | .method r _ args => go r ++ args.flatMap fun | .mk _ v => go v
    | .call c args => go c ++ args.flatMap fun | .mk _ v => go v
    | .quant _ bs b => bs.flatMap dom ++ blk b
    | .any bs (.arms as) => bs.flatMap dom ++ as.flatMap go
    | .any bs (.block b) => bs.flatMap dom ++ blk b
    | .mapOf a v bs => go a ++ go v ++ bs.flatMap dom
    | _ => []

/-- Depth-first post order: each constant after the constants its value names, visited in
declaration order. -/
def visit (deps : String → List String) : Nat → List String → String → List String
  | 0, done, _ => done
  | n + 1, done, k =>
    if k ∈ done then done
    else ((deps k).foldl (visit deps n) done) ++ [k]

def constOrder (cs : List (ConstantId × Expr)) : List (ConstantId × Expr) :=
  let keys := cs.map (·.1.key)
  let deps := fun k => match cs.find? (·.1.key = k) with
    | some (_, e) => keys.filter (· ∈ names budget e)
    | none => []
  let order := keys.foldl (visit deps (keys.length + 1)) []
  order.filterMap fun k => cs.find? (·.1.key = k)

/-- The outcome of loading and initialization. -/
inductive Loaded where
  | gap (g : Gap)
  | stop (s : LoadStop)
  | ready (ctx : Ctx) (starts : List Val)

def evalConsts (fr : Frame) : List (String × Val) → List (ConstantId × Expr) → Loaded ⊕ Ctx
  | acc, [] => .inr ⟨fr, acc⟩
  | acc, (c, e) :: rest =>
    match eval budget ⟨fr, acc⟩ ⟨[], none⟩ e with
    | .ok v => evalConsts fr (acc ++ [(c.key, v)]) rest
    | .fault => .inl (.stop (.constantFault c.key))
    | .gap g => .inl (.gap g)

def checkAssumptions (ctx : Ctx) : List (AssumptionId × FnItem) → Option Loaded
  | [] => none
  | (a, f) :: rest =>
    match evalBlock budget ctx ⟨[], none⟩ f.body with
    | .ok (.bool true) => checkAssumptions ctx rest
    | .ok (.bool false) => some (.stop (.assumptionRejected a.index))
    | .ok _ => some (.gap (.frame "assumption value"))
    | .fault => some (.stop (.assumptionFault a.index))
    | .gap g => some (.gap g)

def blockSpan : Block → Span
  | .mk _ _ s => s

/-- Run an action body with an optional receiver. -/
def runBody (ctx : Ctx) (self : Option Val) (f : FnItem) : Run :=
  run budget ctx ⟨[], self⟩ (.mk (.block f.body) (blockSpan f.body))

/-- Constants, then assumptions, then init. -/
def load (g : Graph) (m : String) : Loaded :=
  match readFrame g m with
  | .gap g => .gap g
  | .fault => .gap (.frame "frame")
  | .ok fr =>
    match evalConsts fr [] (constOrder fr.consts) with
    | .inl l => l
    | .inr ctx =>
      match checkAssumptions ctx fr.assumptions with
      | some l => l
      | none =>
        match runBody ctx none fr.init with
        | .gap g => .gap g
        | .done _ true => .stop .initFault
        | .done [] false => .stop .emptyStart
        | .done sts false => .ready ctx (dedup sts)

/-- The candidates of `next` at a state, in order with duplicates, and the fault flag. -/
def step (ctx : Ctx) (v : Val) : Run := runBody ctx (some v) ctx.frame.next

/-- The successor states: candidates with the first occurrence of each kept. -/
def successors (ctx : Ctx) (v : Val) : List Val :=
  match step ctx v with
  | .done ws _ => dedup ws
  | .gap _ => []

/-- Does a value satisfy the bounds its declared type states? `none` when the type states no
bound anywhere. Endpoints are literals. -/
def bounded : Nat → TypeExpr → Val → Option (Res Bool)
  | 0, _, _ => some (.gap .fuel)
  | _ + 1, .mk (.range lo hi inc) s, v =>
    some (match literalInt lo, literalInt hi, v with
      | some a, some b, .int z => .ok (decide (a ≤ z) && (if inc then decide (z ≤ b) else decide (z < b)))
      | _, _, _ => .gap (.construct "bound" s))
  | n + 1, .mk (.path ⟨[c], _⟩ [_, t]) _, .map _ vs =>
    if c.text = "Map" then
      match bounded n t (.int 0) with
      | none => none
      | some _ => some (vs.toList.foldl (fun acc w => match acc, bounded n t w with
          | .ok true, some r => r
          | acc, _ => acc) (.ok true))
    else none
  | n + 1, .mk (.path ⟨[c], _⟩ [t]) _, v =>
    match v with
    | .set xs | .seq xs =>
      if c.text = "Set" ∨ c.text = "Seq" then
        match bounded n t (.int 0) with
        | none => none
        | some _ => some (xs.toList.foldl (fun acc w => match acc, bounded n t w with
            | .ok true, some r => r
            | acc, _ => acc) (.ok true))
      else none
    | _ => none
  | _ + 1, _, _ => none

/-- The generated range check: present when some state field declares a bound. -/
def generated (fr : Frame) (v : Val) : Option Pred :=
  match v with
  | .record _ ns vs =>
    let rows := fr.state.fields.filterMap fun d =>
      match field d.name.text ns vs.toList with
      | some w => bounded 8 d.ty w
      | none => some (.gap (.name d.name.text))
    if rows.isEmpty then none
    else some (rows.foldl (fun acc r => match acc, r with
      | .holds, .ok true => .holds
      | .holds, .ok false => .fails
      | .holds, .fault => .fault
      | .holds, .gap g => .gap g
      | acc, _ => acc) .holds)
  | _ => if fr.state.fields.any (fun d => (bounded 8 d.ty (.int 0)).isSome) then some (.gap (.frame "state value")) else none

def predOf : Res Val → Pred
  | .ok (.bool true) => .holds
  | .ok (.bool false) => .fails
  | .ok _ => .gap (.frame "predicate value")
  | .fault => .fault
  | .gap g => .gap g

/-- Every predicate slot at a state, in physical order. -/
def preds (ctx : Ctx) (v : Val) : List Pred :=
  (generated ctx.frame v).toList ++
    ctx.frame.requests.map fun (_, f) => predOf (evalBlock budget ctx ⟨[], some v⟩ f.body)

def firstIndex (p : Pred → Bool) : Nat → List Pred → Option Nat
  | _, [] => none
  | i, x :: xs => if p x then some i else firstIndex p (i + 1) xs

def isGap : Pred → Bool | .gap _ => true | _ => false

/-- The first mandatory failure at a state: a step fault, then the lowest faulting slot,
then the lowest false slot, then an enabled deadlock. A gap anywhere gives no verdict. -/
def diagnose (ctx : Ctx) (v : Val) : Res (Option Failure) :=
  let ps := preds ctx v
  match step ctx v with
  | .gap g => .gap g
  | .done ws fault =>
    match ps.find? isGap with
    | some (.gap g) => .gap g
    | _ =>
      if fault then .ok (some .stepFault) else
      match firstIndex (· == .fault) 0 ps with
      | some i => .ok (some (.predicateFault i))
      | none => match firstIndex (· == .fails) 0 ps with
        | some i => .ok (some (.predicateFalse i))
        | none =>
          if ctx.frame.policy.deadlock ∧ ws = [] then .ok (some .deadlock) else .ok none

def Follows (ctx : Ctx) (v w : Val) : Prop := w ∈ successors ctx v

inductive Reachable (ctx : Ctx) (starts : List Val) : Val → Prop where
  | start : v ∈ starts → Reachable ctx starts v
  | step : Reachable ctx starts v → Follows ctx v w → Reachable ctx starts w

/-- Certified safe: loading and initialization succeed, and no reachable state has a
mandatory failure or a gap. -/
def Safe (g : Graph) (m : String) : Prop :=
  match load g m with
  | .ready ctx starts => ∀ v, Reachable ctx starts v → diagnose ctx v = .ok none
  | _ => False

/-- A trace, final state first, whose last element is a start. -/
def IsTrace (ctx : Ctx) (starts : List Val) : List Val → Prop
  | [] => False
  | [v] => v ∈ starts
  | w :: v :: vs => IsTrace ctx starts (v :: vs) ∧ Follows ctx v w

/-- A certified violation: a legal trace with a clean prefix whose final state has the
reported first failure. -/
def Violation (g : Graph) (m : String) (tr : List Val) (f : Failure) : Prop :=
  match load g m, tr with
  | .ready ctx starts, w :: rest =>
    IsTrace ctx starts (w :: rest) ∧ (∀ v ∈ rest, diagnose ctx v = .ok none) ∧
      diagnose ctx w = .ok (some f)
  | _, _ => False

/-- What loading shows, without the context. -/
inductive LoadObs where
  | gap (g : Gap)
  | stop (s : LoadStop)
  | ready (starts : List Val)
  deriving DecidableEq

def Loaded.obs : Loaded → LoadObs
  | .gap g => .gap g
  | .stop s => .stop s
  | .ready _ starts => .ready starts

/-- A per-state observation after a successful load: the step and every predicate slot. -/
def observe (g : Graph) (m : String) (v : Val) : Option (Run × List Pred) :=
  match load g m with
  | .ready ctx _ => some (step ctx v, preds ctx v)
  | _ => none

def diagnoseAt (g : Graph) (m : String) (v : Val) : Option (Res (Option Failure)) :=
  match load g m with
  | .ready ctx _ => some (diagnose ctx v)
  | _ => none

end SourceSem
