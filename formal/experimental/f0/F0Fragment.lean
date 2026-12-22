import F0Input

/- A partial reader. Recognition alone is never evidence of correspondence.
   F0Obligations checks every extracted operation against the loaded source. -/
namespace F0
open Surface SourceSem

inductive Test where
  | lower (n : Int)
  | upper (n : Int)
  | omit (n : Int)

inductive Write where
  | put (n : Int)
  | inc (n : Int) (span : Span)

structure Program where
  start : Int
  tests : List Test
  pivot : Int
  yes : Write
  no : Write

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
  | _ =>
    let (.add,n) ← scalar value | none
    return .inc n (exprSpan target)

def extract (c : Ctx) : Option Program := do
  let fr := c.frame
  let [field] := fr.state.fields | none
  let .mk (.path ⟨[ty],_⟩ []) _ := field.ty | none
  guard (fr.state.name.text == "State" && field.name.text == "x" && ty.text == "Int")
  guard (fr.deadlock.enabled && fr.assumptions.isEmpty && !fr.requests.isEmpty)
  let .mk (.int start) _ ← rhs (← tailExpr fr.init.body) | none
  guard (inRange start)
  let .mk (.if_ cond t (some (.mk (.block e) _))) _ ← tailExpr fr.next.body | none
  let (.eq,pivot) ← scalar cond | none
  let tests ← fr.requests.mapM fun r => test r.2
  return ⟨start, tests, pivot, ← write c (← tailExpr t), ← write c (← tailExpr e)⟩

def read (g : Graph) : Option Program := do
  let p ← loaded g
  extract p.val.1

end F0
