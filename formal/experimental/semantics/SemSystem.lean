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

def constOrder (cs : List (String × Nat × Expr)) : List (String × Nat × Expr) :=
  let keys := cs.map (·.1)
  let deps := fun k => match cs.find? (·.1 = k) with
    | some (_, _, e) => keys.filter (· ∈ names budget e)
    | none => []
  let order := keys.foldl (visit deps (keys.length + 1)) []
  order.filterMap fun k => cs.find? (·.1 = k)

/-- The outcome of loading and initialization. -/
inductive Loaded where
  | gap (g : Gap)
  | stop (s : LoadStop)
  | ready (ctx : Ctx) (starts : List Val)

/-- Each constant's value crosses its declared type: a negative value in a `Nat` position
stops loading at the binding, as the Rust lowering's `ToNat` does while the constant is
evaluated. A declared type this slice does not know is a gap. -/
def evalConsts (fr : Frame) : List (String × Val) → List (String × Nat × Expr) → Loaded ⊕ Ctx
  | acc, [] => .inr ⟨fr, acc⟩
  | acc, (k, entry, e) :: rest =>
    let ctx : Ctx := ⟨fr, acc⟩
    match eval budget ctx ⟨[], none, []⟩ e >>= fun v =>
        match Ident.lookup k fr.constTys with
        | some t => narrow ctx t v
        | none => .gap (.name k) with
    | .ok v => evalConsts fr (acc ++ [(k, v)]) rest
    | .fault => .inl (.stop (.binding k entry))
    | .gap g => .inl (.gap g)

def checkAssumptions (ctx : Ctx) : List (Scope.RequestOcc × FnItem) → Option Loaded
  | [] => none
  | (a, f) :: rest =>
    match evalBlock budget ctx ⟨[], none, []⟩ f.body with
    | .ok (.bool true) => checkAssumptions ctx rest
    | .ok (.bool false) => some (.stop (.assumptionFalse a.index))
    | .ok _ => some (.gap (.frame "assumption value"))
    | .fault => some (.stop (.assumptionFault a.index))
    | .gap g => some (.gap g)

def blockSpan : Block → Span
  | .mk _ _ s => s

/-- Run an action body with an optional receiver. -/
def runBody (ctx : Ctx) (self : Option Val) (f : FnItem) : Run :=
  run budget ctx ⟨[], self, []⟩ (.mk (.block f.body) (blockSpan f.body))

/-- The candidates of `next` at a state, in order with duplicates, and the fault flag.
The fragment's successors (section 2.2: ordered, deduplicated) are `successors` below,
derived from this list by keeping first occurrences; the flag is the step fault. The raw
list is the observation so that order, multiplicity and a fault beside a success stay
visible to correspondence proofs. -/
def step (ctx : Ctx) (v : Val) : Run := runBody ctx (some v) ctx.frame.next

/-- The successor states: candidates with the first occurrence of each kept. -/
def successors (ctx : Ctx) (v : Val) : List Val :=
  match step ctx v with
  | .done ws _ => dedup ws
  | .gap _ => []

/-- A variant whose constructors all lack a payload is a scalar. -/
def scalarType (fr : Frame) (x : String) : Bool :=
  x == "Bool" || x == "Int" || x == "Nat" || fr.domains.any (·.1 == x) ||
    (match Ident.lookup x fr.ctors with
      | some cs => cs.all fun | ⟨_, .none, _⟩ => true | _ => false
      | none => false)

def anyRes (f : TypeExpr → Res Bool) : List TypeExpr → Res Bool
  | [] => .ok false
  | t :: ts => do if ← f t then pure true else anyRes f ts

/-- Does a declared type state a bound anywhere, including in a variant's positional
payloads and through a range alias? A type shape this slice does not read is a gap, so an
unread bound can never drop slot 0. A bound on a table key is a gap. -/
def typeBound (fr : Frame) : Nat → TypeExpr → Res Bool
  | 0, _ => .gap .fuel
  | _ + 1, .mk (.range lo hi inc) _ => do let _ ← boundOf lo hi inc; pure true
  | n + 1, .mk (.path ⟨[c], _⟩ args) s =>
    match c.text, args with
    | "Map", [k, v] => do
      if ← typeBound fr n k then .gap (.construct "bounded table key" s) else typeBound fr n v
    | "Set", [t] | "Seq", [t] => typeBound fr n t
    | x, [] =>
      if scalarType fr x then .ok false
      else match Ident.lookup x fr.ctors, Ident.lookup x fr.aliases with
        | some cs, _ => do
          let marks ← mapM' (fun (c : CtorDecl) => match c.payload with
            | .none => pure false
            | .positional tys => anyRes (typeBound fr n) tys
            | .named _ => .gap (.construct "named payload" c.span)) cs
          pure (marks.any id)
        | none, some t@(.mk (.range _ _ _) _) => typeBound fr n t
        | _, _ => .gap (.construct "field type" s)
    | _, _ => .gap (.construct "field type" s)
  | _ + 1, .mk _ s => .gap (.construct "field type" s)

def allRes (f : Val → Res Bool) : List Val → Res Bool
  | [] => .ok true
  | v :: vs => do if ← f v then allRes f vs else pure false

def allPairs (f : TypeExpr → Val → Res Bool) : List TypeExpr → List Val → Res Bool
  | t :: ts, v :: vs => do if ← f t v then allPairs f ts vs else pure false
  | [], [] => .ok true
  | _, _ => .gap (.frame "payload arity")

def bodyDepth : Nat := 16

/-- Does a value satisfy every bound its declared type states? -/
def withinBound (fr : Frame) : Nat → TypeExpr → Val → Res Bool
  | 0, _, _ => .gap .fuel
  | _ + 1, .mk (.range lo hi inc) s, v => do
    let (a, b) ← boundOf lo hi inc
    match v with
    | .int z => pure (decide (a ≤ z) && decide (z ≤ b))
    | _ => .gap (.construct "bound" s)
  | n + 1, .mk (.path ⟨[c], _⟩ [_, t]) s, v =>
    match c.text, v with
    | "Map", .map _ vs => allRes (withinBound fr n t) vs.toList
    | _, _ => .gap (.construct "bounded value" s)
  | n + 1, .mk (.path ⟨[c], _⟩ [t]) s, v =>
    match c.text, v with
    | "Set", .set xs | "Seq", .seq xs => allRes (withinBound fr n t) xs.toList
    | _, _ => .gap (.construct "bounded value" s)
  | n + 1, .mk (.path ⟨[x], _⟩ []) s, v =>
    match Ident.lookup x.text fr.ctors, Ident.lookup x.text fr.aliases, v with
    | some cs, _, .ctor _ i args =>
      match cs[i]? with
      | some ⟨_, .positional tys, _⟩ => allPairs (withinBound fr n) tys args.toList
      | some ⟨_, .none, _⟩ => .ok true
      | _ => .gap (.construct "constructor" s)
    | some _, _, _ => .gap (.construct "variant value" s)
    | none, some t, _ => withinBound fr n t v
    | none, none, _ => .ok true
  | _ + 1, _, _ => .ok true

/-- Every range type written in a type, in preorder. -/
def rangesIn : Nat → TypeExpr → List TypeExpr
  | 0, _ => []
  | _ + 1, t@(.mk (.range _ _ _) _) => [t]
  | n + 1, .mk (.path _ args) _ => args.flatMap (rangesIn n)
  | _ + 1, _ => []

/-- Range bounds are evaluated at load, after the constants: the alias targets, then the
variant payloads, then the state fields, each in declaration order. The first faulting
bound stops loading. -/
def boundTypes (fr : Frame) : List TypeExpr :=
  fr.aliases.flatMap (fun (_, t) => rangesIn 16 t) ++
  fr.ctors.flatMap (fun (_, cs) => cs.flatMap fun c => match c.payload with
    | .positional tys => tys.flatMap (rangesIn 16)
    | _ => []) ++
  fr.state.fields.flatMap (fun d => rangesIn 16 d.ty)

def checkBounds : List TypeExpr → Option Loaded
  | [] => none
  | t@(.mk (.range lo hi inc) s) :: rest =>
    match boundOf lo hi inc with
    | .ok _ => checkBounds rest
    | .fault => some (.stop (.boundFault s))
    | .gap g => let _ := t; some (.gap g)
  | _ :: rest => checkBounds rest

/-- After every constant is evaluated and the range bounds are computed, each constant's
value must lie within the bounds its declared type states, checked in evaluation order; the
first one outside stops loading at its binding, as the Rust engine's type check of the
constants does before any assumption runs. -/
def checkConstBounds (fr : Frame) (ctx : Ctx) : List (String × Nat × Expr) → Option Loaded
  | [] => none
  | (k, entry, _) :: rest =>
    match Ident.lookup k fr.constTys, Ident.lookup k ctx.consts with
    | some t, some v =>
      match withinBound fr bodyDepth t v with
      | .ok true => checkConstBounds fr ctx rest
      | .ok false => some (.stop (.binding k entry))
      | .fault => some (.gap (.construct "constant bound" (match t with | .mk _ s => s)))
      | .gap g => some (.gap g)
    | _, _ => some (.gap (.name k))

/-- Constants, then range bounds, then constants within their types, then assumptions, then
init. -/
def load (g : Graph) (m : String) : Loaded :=
  match readFrame g m with
  | .gap g => .gap g
  | .fault => .gap (.frame "frame")
  | .ok fr =>
    match evalConsts fr [] (constOrder fr.consts) with
    | .inl l => l
    | .inr ctx =>
      match ((checkBounds (boundTypes fr)).orElse (fun _ => checkConstBounds fr ctx (constOrder fr.consts))).orElse
          (fun _ => checkAssumptions ctx fr.assumptions) with
      | some l => l
      | none =>
        match runBody ctx none fr.init with
        | .gap g => .gap g
        | .done _ true => .stop .initFault
        | .done [] false => .stop .emptyStart
        | .done sts false => .ready ctx (dedup sts)


/-- The generated range check: one slot, present when some state field states a bound. -/
def generated (fr : Frame) (v : Val) : Res (Option Pred) := do
  let marks ← mapM' (fun (d : FieldDecl) => typeBound fr bodyDepth d.ty) fr.state.fields
  if !(marks.any id) then pure none else
  match v with
  | .record _ ns vs =>
    let rows ← mapM' (fun ((d : FieldDecl), b) =>
        if b then match field d.name.text ns vs.toList with
          | some w => withinBound fr bodyDepth d.ty w
          | none => .gap (.name d.name.text)
        else pure true)
      (fr.state.fields.zip marks)
    pure (some (.verdict (if rows.all id then .holds else .fails)))
  | _ => .gap (.frame "state value")

/-- Does the state type state any bound, so that slot 0 exists? -/
def Frame.bounded (fr : Frame) : Res Bool := do
  let marks ← mapM' (fun (d : FieldDecl) => typeBound fr bodyDepth d.ty) fr.state.fields
  pure (marks.any id)

/-- The predicate slots of the selection, by shared identity, in physical order. -/
def Frame.slots (fr : Frame) : Res (List Scope.Slot) := do
  let b ← fr.bounded
  pure ((if b then [.generated] else []) ++ fr.requests.map fun (o, _) => .request o.index)

def predOf : Res Val → Pred
  | .ok (.bool true) => .verdict .holds
  | .ok (.bool false) => .verdict .fails
  | .ok _ => .gap (.frame "predicate value")
  | .fault => .verdict .faults
  | .gap g => .gap g

/-- Every predicate slot at a state, in physical order. -/
def preds (ctx : Ctx) (v : Val) : List Pred :=
  (match generated ctx.frame v with
    | .ok p => p.toList
    | .fault => [.verdict .faults]
    | .gap g => [.gap g]) ++
    ctx.frame.requests.map fun (_, f) => predOf (evalBlock budget ctx ⟨[], some v, []⟩ f.body)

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
      match firstIndex (· == .verdict .faults) 0 ps with
      | some i => .ok (some (.predicateFault i))
      | none => match firstIndex (· == .verdict .fails) 0 ps with
        | some i => .ok (some (.predicateFalse i))
        | none =>
          if ctx.frame.deadlock.enabled ∧ ws = [] then .ok (some .deadlock) else .ok none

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
