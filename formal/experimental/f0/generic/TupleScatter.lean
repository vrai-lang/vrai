import CanonicalEngines

namespace TupleProof.Scatter
open SourceSem F0.Canonical

-- A tuple of two bounded integer columns and a nullary phase column.
-- Only the key domain is unrolled. No row, including a candidate
-- predecessor, is selected by the proof generator.
structure Layout where
  owner : String
  first : String
  second : String
  phase : String
  variant : String
  n : Nat
  route : Nat → Nat

structure Row where
  x : Nat → Int
  y : Nat → Int
  pc : Nat → Nat

def Layout.keys (l : Layout) := List.range l.n
def Layout.tag (l : Layout) (i : Nat) := Val.ctor l.variant i .nil
def Layout.table (l : Layout) (f : Nat → Val) :=
  Val.map (.ofList (l.keys.map fun i => .int (Int.ofNat i))) (.ofList (l.keys.map f))
def Layout.data (l : Layout) (x : Nat → Int) := l.table fun i => .int (x i)
def Layout.tags (l : Layout) (r : Row) := l.table fun i => l.tag (r.pc i)
def Layout.row (l : Layout) (r : Row) :=
  Val.record l.owner [l.first,l.second,l.phase] (.cons (l.data r.x) (.cons (l.data r.y) (.cons (l.tags r) .nil)))

def put {α} (x : Nat → α) (i : Nat) (v : α) (j : Nat) := if j = i then v else x j
def publish (r : Row) (i : Nat) := {r with x := put r.x i 1, pc := put r.pc i 1}
def gather (l : Layout) (r : Row) (i : Nat) :=
  {r with y := put r.y i (r.x (l.route i)), pc := put r.pc i 2}

def Layout.tagTy (l : Layout) := VTy.map (.range 0 ((l.n : Int)-1)) (.variant l.variant)

def emit (l : Layout) (c : Ctx) (r : Row) : Res Val := do
  let vs ← mapM' id [Res.ok (l.data r.x), .ok (l.data r.y), narrowV c l.tagTy (l.tags r)]
  return .record l.owner [l.first,l.second,l.phase] (.ofList vs)

def test (l : Layout) (r : Row) (k i : Nat) :=
  decide (l.tag (r.pc i) = l.tag k)

def branch (b : Bool) (v : Res Val) : Run :=
  match boolOf (.ok (.bool b)) with
  | .ok true => Run.ofRes v
  | .ok false => .done [] false
  | .fault => .done [] true
  | .gap g => .gap g

def pair (l : Layout) (c : Ctx) (r : Row) (i : Nat) :=
  Run.concat [Run.concat [branch (test l r 0 i) (emit l c (publish r i)),
    branch (test l r 1 i) (emit l c (gather l r i))]]

def finished (l : Layout) (r : Row) :=
  allOf (fun i => .ok (.bool (test l r 2 i))) l.keys

def stutter (l : Layout) (r : Row) : Run :=
  match boolOf (finished l r) with
  | .ok true => .done [l.row r] false
  | .ok false => .done [] false
  | .fault => .done [] true
  | .gap g => .gap g

def batch (l : Layout) (c : Ctx) (r : Row) :=
  Run.concat [Run.concat [Run.concat (l.keys.map (pair l c r)), stutter l r]]

def impliesV (a b : Res Val) : Res Val := do
  if ← boolOf a then pure (.bool (← boolOf b)) else pure (.bool true)

def existsMark (l : Layout) (r : Row) :=
  anyOf (fun i => .ok (.bool (decide (Val.int (r.y i) = Val.int 1)))) l.keys

def progress (l : Layout) (r : Row) := impliesV (finished l r) (existsMark l r)

def published (l : Layout) (r : Row) :=
  allOf (fun i => impliesV
    (.ok (.bool (decide (l.tag (r.pc i) ∈ [l.tag 1,l.tag 2]))))
    (.ok (.bool (decide (Val.int (r.x i) = Val.int 1))))) l.keys

def assertion (l : Layout) (r : Row) : Res Val := do
  if ← boolOf (published l r) then
    pure (.bool (← boolOf (do
      if ← boolOf (anyOf (fun i => .ok (.bool (decide (l.tag (r.pc i) ≠ l.tag 2)))) l.keys)
      then pure (.bool true) else pure (.bool (← boolOf (existsMark l r))))))
  else pure (.bool false)

def checks (c : Context) (ds : Eval.Records) (v : Val) :=
  c.ctx.frame.requests.map fun (_,f) =>
    Eval.value c.ctx ds budget ⟨[],some v,[]⟩ (.mk (.block f.body) (blockSpan f.body))

def Layout.intTy (l : Layout) := VTy.map (.range 0 ((l.n : Int)-1)) (.range 0 1)

def bounds (l : Layout) (c : Ctx) (r : Row) : Res (Option Pred) := do
  let within := checkValue ⟨c.frame,[]⟩ .range checkDepth
  let rows ← mapM' (fun (a : Res Bool) => do return some (← a))
    [within l.intTy (l.data r.x), within l.intTy (l.data r.y), within l.tagTy (l.tags r)]
  if rows.all Option.isNone then return none
  return some (.verdict (if rows.all (·.getD true) then .holds else .fails))

def emptyRow : Row := ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩

def declarations (c : Context) : Eval.Records :=
  match F0.Loading.declarations c.plan c.ctx with | .ok ds => ds | _ => []

structure Bridge (l : Layout) (c : Context) : Prop where
  start : c.starts = [l.row emptyRow]
  nonempty : 0 ∈ l.keys
  route : l.keys.all (fun i => decide (l.route i ∈ l.keys)) = true
  records : F0.Loading.declarations c.plan c.ctx = .ok (declarations c)
  gap : ∀ r, ∃ s, generated c.ctx.frame (l.row r) = .gap (.construct "bounded table key" s)
  marked : ∀ r, Eval.generated c.ctx (declarations c) (l.row r) = bounds l c.ctx r
  requests : ∀ r, checks c (declarations c) (l.row r) = [progress l r,assertion l r]
  actions : ∀ r, step c.ctx (l.row r) = batch l c.ctx r
  tags : (List.range 3).all (fun i =>
    decide (checkValue c.ctx .nat 15 (.variant l.variant) (l.tag i) = .ok true) &&
    decide (checkValue ⟨c.ctx.frame,[]⟩ .range 15 (.variant l.variant) (l.tag i) = .ok true)) = true

-- A layout hint only. The bridge must independently match the entire
-- open source step, both ordered requests and the generated check.
def proposeLayout (c : Context) : Option Layout := do
  let [.record owner [x,y,p] (.cons (.map ks (.cons (.int _) _)) (.cons (.map _ (.cons (.int _) _))
    (.cons (.map _ (.cons (.ctor t _ .nil) _)) .nil)))] := c.starts | none
  let n := ks.toList.length
  guard (n > 0)
  return ⟨owner,x,y,p,t,n,fun i => (i+n-1)%n⟩

end TupleProof.Scatter
