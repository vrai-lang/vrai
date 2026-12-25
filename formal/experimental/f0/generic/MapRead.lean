import TupleMap

namespace TupleProof.FiniteMap
open SourceSem Surface

abbrev Pair := Nat × Nat

def Shape.indices (s : Shape) := List.range s.labels.length
def Shape.pairs (s : Shape) := s.indices.flatMap fun i => s.indices.map (i, ·)
def Shape.value (s : Shape) (xs : Row) (i : Nat) := s.cell (atI xs i)

-- Forbid a pair of constructors at any ordered pair of keys.
structure Ban where
  left : Val
  right : Val

inductive Filter where
  | either (a b : Val)
  | except (a : Val)

inductive Local where
  | eq (v : Val)
  | member (vs : List Val)

structure Arm where
  test : Local
  helper : Option Filter
  after : Nat

inductive Call where
  | one (a : Arm)
  | many (as : List Arm)

structure Plan where
  shape : Shape
  starts : List Row
  ban : Ban
  calls : List Call

private def binder (s : Shape) : Binder → Option String
  | .mk p (.type t) _ => do
    guard (typeName? t == some s.domain)
    patternName p
  | _ => none

private def indexed (s : Shape) (x : String) : Expr → Bool
  | .mk (.index (.mk (.field (.mk .selfValue _) n) _) (.mk (.path ⟨[k],_⟩) _)) _ =>
    n.text == s.field && k.text == x
  | _ => false

private def literal (s : Shape) (c : Ctx) (e : Expr) : Option Val := do
  return .ctor s.variant (← constructorIndex s c e) .nil

private def equal (s : Shape) (c : Ctx) (x : String) : Expr → Option Val
  | .mk (.binary .eq a b) _ => do
    guard (indexed s x a)
    literal s c b
  | _ => none

private def predicate (s : Shape) (c : Ctx) : Option Ban := do
  let [(_,f)] := c.frame.requests | none
  let .mk [] (.mk (.quant .all [u,v] (.mk []
      (.mk (.unary .not (.mk (.binary .and a b) _)) _) _)) _) _ := f.body | none
  let x ← binder s u
  let y ← binder s v
  guard (x != y)
  return ⟨← equal s c x a,← equal s c y b⟩

private def helper (s : Shape) (c : Ctx) (e : Expr) : Option Filter := do
  let .mk (.method (.mk .selfValue _) name []) _ := e | none
  let f ← method? c .fn name.text
  let .mk [] (.mk (.quant .all [u] (.mk [] body _)) _) _ := f.body | none
  let x ← binder s u
  match body with
  | .mk (.binary .or a b) _ => return .either (← equal s c x a) (← equal s c x b)
  | .mk (.binary .ne a b) _ =>
    guard (indexed s x a)
    return .except (← literal s c b)
  | _ => none

private def arm (s : Shape) (c : Ctx) (x : String) (body : Block) : Option Arm := do
  let .mk [.require g _] (.mk (.struct _ [] [(field,some (.mk (.method
    (.mk (.field (.mk .selfValue _) n) _) m [k,v]) _))] _) _) _ := body | none
  let .mk (.path ⟨[key],_⟩) _ := argValue k | none
  guard (key.text == x && field.text == s.field && n.text == s.field && m.text == "update")
  let (a,h) ← match g with
    | .mk (.binary .and a b) _ => do pure (a,some (← helper s c b))
    | _ => some (g,none)
  let test ← match a with
    | .mk (.binary .in_ r (.mk (.set es) _)) _ => do
      guard (indexed s x r)
      pure (Local.member (← canon (← es.mapM (literal s c))))
    | _ => (equal s c x a).map Local.eq
  return ⟨test,h,← constructorIndex s c (argValue v)⟩

private def call (s : Shape) (c : Ctx) (x : String) (e : Expr) : Option Call := do
  let .mk (.method (.mk .selfValue _) n [arg]) _ := e | none
  let .mk (.path ⟨[k],_⟩) _ := argValue arg | none
  let f ← method? c .action n.text
  let [.mk p t _] := f.params | none
  guard (x == k.text && typeName? t == some s.domain)
  match f.body with
  | .mk [] (.mk (.any [] (.arms es)) _) _ =>
    return .many (← es.mapM fun a => do
      let .mk (.block b) _ := a | none
      arm s c p.text b)
  | b => return .one (← arm s c p.text b)

def plan (c : Ctx) (starts : List Val) : Option Plan := do
  let (s,rows) ← initial c starts
  guard (!c.frame.deadlock.enabled && s.checked c)
  let ban ← predicate s c
  let .mk [] (.mk (.any [u] (.block (.mk [] (.mk (.any [] (.arms es)) _) _))) _) _ :=
    c.frame.next.body | none
  let x ← binder s u
  return ⟨s,rows,ban,← es.mapM (call s c x)⟩

def readMap (g : Graph) (m : String) : Option Plan := do
  let p ← F0.loaded g m
  plan p.val.1 p.val.2

-- Match source short-circuit evaluation before simplifying under validity.
def Ban.eval (b : Ban) (s : Shape) (xs : Row) (ij : Pair) : Res Val := do
  let x ← boolOf (do
    if ← boolOf (.ok (.bool (decide (s.value xs ij.1 = b.left)))) then
      pure (.bool (← boolOf (.ok (.bool (decide (s.value xs ij.2 = b.right))))))
    else pure (.bool false))
  return .bool (!x)

def Filter.eval (s : Shape) (xs : Row) (f : Filter) (i : Nat) : Res Val :=
  match f with
  | .except a => .ok (.bool (decide (s.value xs i ≠ a)))
  | .either a b => do
    if ← boolOf (.ok (.bool (decide (s.value xs i = a)))) then pure (.bool true)
    else pure (.bool (← boolOf (.ok (.bool (decide (s.value xs i = b))))))

def Local.test (v : Val) : Local → Bool
  | .eq w => decide (v = w)
  | .member ws => decide (v ∈ ws)

def Arm.guardEval (s : Shape) (c : Ctx) (xs : Row) (i : Nat) (a : Arm) : Res Val :=
  let g := Res.ok (Val.bool (a.test.test (s.value xs i)))
  match a.helper with
  | none => g
  | some f => do
    if ← boolOf g then
      pure (.bool (← boolOf (do narrowV c .bool (← allOf (f.eval s xs) s.indices))))
    else pure (.bool false)

def record (s : Shape) (c : Ctx) (ys : Row) : Res Val := do
  let vs ← (do
    let v ← narrowV c s.ty (s.table ys)
    let rest ← Res.ok ([] : List Val)
    pure (v :: rest))
  return .record s.owner [s.field] (.ofList vs)

def Arm.run (s : Shape) (c : Ctx) (xs : Row) (i : Nat) (a : Arm) : Run :=
  match boolOf (a.guardEval s c xs i) with
  | .ok true => Run.ofRes (record s c (xs.set i (Int.ofNat a.after)))
  | .ok false => .done [] false
  | .fault => .done [] true
  | .gap g => .gap g

def Call.run (s : Shape) (c : Ctx) (xs : Row) (i : Nat) : Call → Run
  | .one a => a.run s c xs i
  | .many as => Run.concat [Run.concat (as.map (Arm.run s c xs i))]

def Plan.run (p : Plan) (c : Ctx) (xs : Row) :=
  Run.concat (p.shape.indices.map fun i =>
    Run.concat [Run.concat (p.calls.map (Call.run p.shape c xs i))])

def Plan.source (p : Plan) (c : Ctx) :=
  All p.shape.labels.length fun xs =>
    preds c (p.shape.row xs) = [predOf (allOf (p.ban.eval p.shape xs) p.shape.pairs)] ∧
    step c (p.shape.row xs) = p.run c xs

end TupleProof.FiniteMap
