import F0Input

/- A partial reader. Recognition alone is never evidence of correspondence.
   F0Obligations checks every extracted operation against the loaded source. -/
namespace F0
open Surface SourceSem

inductive Test where
  | lower (n : Int)
  | upper (n : Int)
  | omit (n : Int)
  | bounds (lo hi : Int)

inductive Write where
  | put (n : Int)
  | inc (n : Int) (span : Span)
  | wrap (n modulus : Int) (span : Span)

inductive Action where
  | single (write : Write)
  | branch (pivot : Int) (yes no : Write)

structure Program where
  start : Int
  candidate : List Test
  requested : List Test
  action : Action

private def rhs : Expr → Option Expr
  | .mk (.struct _ [] [(field, some e)] none) _ =>
    if field.text == "x" then some e else none
  | _ => none

private def tailExpr : Block → Option Expr
  | .mk [] e _ => some e
  | _ => none

private def scalar : Expr → Option (BinaryOp × Int)
  | .mk (.binary op (.mk (.field (.mk .selfValue _) f) _) (.mk (.int n) _)) _ =>
    if f.text == "x" && inRange n then some (op,n) else none
  | _ => none

private def test (f : FnItem) : Option Test := do
  match ← scalar (← tailExpr f.body) with
  | (.ge,n) => return .lower n
  | (.le,n) => return .upper n
  | (.ne,n) => return .omit n
  | _ => none

-- Exactly one level of closed action calls, resolved by the source lookup.
private def write (c : Ctx) (e : Expr) : Option Write := do
  let target ← match e with
    | .mk (.method (.mk .selfValue _) name []) _ => do
      let f ← method? c .action name.text
      guard f.params.isEmpty
      tailExpr f.body
    | _ => some e
  let value ← rhs target
  match value with
  | .mk (.int n) _ => guard (inRange n); return .put n
  | .mk (.binary .rem a (.mk (.int k) _)) _ =>
    guard (k > 0 && inRange k)
    let (.add,n) ← scalar a | none
    return .wrap n k (exprSpan target)
  | _ =>
    let (.add,n) ← scalar value | none
    return .inc n (exprSpan target)

def extract (c : Ctx) : Option Program := do
  let fr := c.frame
  let [field] := fr.state.fields | none
  guard (fr.state.name.text == "State" && field.name.text == "x")
  guard (fr.assumptions.isEmpty && !fr.requests.isEmpty)
  let generated ← match field.ty with
    | .mk (.path ⟨[ty],_⟩ []) _ => do guard (ty.text == "Int"); pure []
    | .mk (.range lo hi inc) _ => do
      let .ok (a,b) := boundOf lo hi inc | none
      pure [Test.bounds a b]
    | _ => none
  let .mk (.int start) _ ← rhs (← tailExpr fr.init.body) | none
  guard (inRange start)
  let requests ← fr.requests.mapM fun r => test r.2
  let slots := generated ++ requests
  let next ← tailExpr fr.next.body
  let action ← match next with
    | .mk (.if_ cond t (some (.mk (.block e) _))) _ => do
      let (.eq,pivot) ← scalar cond | none
      pure (Action.branch pivot (← write c (← tailExpr t)) (← write c (← tailExpr e)))
    | _ => do pure (Action.single (← write c next))
  return ⟨start, slots, slots, action⟩

-- A separate, complete induction candidate replaces only the proof predicate.
-- The frame and the ordered physical slots remain the source's.
def read (g : Graph) (model : String := "probe") (candidate : Option (List Test) := none) :
    Option Program := do
  let loadedGraph ← loaded g model
  let p ← extract loadedGraph.val.1
  return {p with candidate := candidate.getD p.requested}

end F0
