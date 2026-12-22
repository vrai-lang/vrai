import StockInput

namespace Stock
open Surface SourceSem Ledger
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def field (name : String) : Expr → Bool
  | .mk (.field (.mk .selfValue _) f) _ => f.text == name
  | _ => false

private def integer (ctx : Ctx) (e : Expr) (env : Env := ⟨[],none,[]⟩) : Option Int := do
  let .ok (.int n) := eval budget ctx env e | none
  return n

private def delta (ctx : Ctx) (env : Env) (name : String) (e : Expr) : Option Int := do
  let .mk (.binary op src rhs) _ := e | none
  guard (field name src)
  let n ← integer ctx rhs env
  match op with
  | .add => return n
  | .sub => return -n
  | _ => none

-- The reader proposes deltas. Corresponds checks the actual step on every row.
private def action (ctx : Ctx) (call : Expr) : Option Ledger.Arm := do
  let .mk (.method (.mk .selfValue _) m []) _ := call | none
  let fn ← method? ctx .action m.text
  guard fn.params.isEmpty
  let .mk (.require .. :: rest) body _ := fn.body | none
  let empty : Env := ⟨[],none,[]⟩
  let env ← match rest with
    | [] => some empty
    | [.let_ pat none rhs _] => do
      let .ok v := eval budget ctx empty rhs | none
      pure (empty.bind (← patternName pat) v none)
    | _ => none
  let .mk (.struct _ [] [(f,some x),(h,some y)] none) site := body | none
  guard (f.text == "free" && h.text == "held")
  return ⟨← delta ctx env "free" x, ← delta ctx env "held" y, site⟩

private def sumTotal (ctx : Ctx) (fn : FnItem) : Option Int := do
  let .mk [] (.mk (.binary .eq (.mk (.binary .add a b) _) rhs) _) _ := fn.body | none
  guard (field "free" a && field "held" b)
  integer ctx rhs

private def resolve (ctx : Ctx) (e : Expr) : Option FnItem := do
  let (owner,name) ← pair e
  guard (owner.text == ctx.frame.state.name.text)
  let fn ← method? ctx .fn name.text
  guard fn.params.isEmpty
  return fn

-- Read the unique annotation from the unmodified input, including the bodies
-- of its predicates. No candidate is inferred from the requested properties.
private def candidate (g : Graph) (ctx : Ctx) : Option Candidate := do
  let .ok (_,items) := entryItems g | none
  let .ok model := selectModel "conserved" items | none
  let [.set _ (.mk (.seq (sum :: rest)) _) _] := model.entries.filter annotation | none
  let total ← sumTotal ctx (← resolve ctx sum)
  match rest with
  | [] => return ⟨total,none,none⟩
  | [e] =>
    let fn ← resolve ctx e
    let .mk [] (.mk (.binary .and (.mk (.binary .ge a x) _)
      (.mk (.binary .ge b y) _)) _) _ := fn.body | none
    guard (field "free" a && field "held" b)
    return ⟨total,some (← integer ctx x),some (← integer ctx y)⟩
  | _ => none

def readDiagnostic (g : Graph) : Option Program := do
  let p ← F0.loaded (diagnostic g) "conserved"
  let (ctx,starts) := p.val
  let [.record "State" ["free","held"] (.cons (.int x) (.cons (.int y) .nil))] := starts | none
  let .mk [] (.mk (.any [] (.arms [r,c])) _) _ := ctx.frame.next.body | none
  let [(_,sum),(_,bound)] := ctx.frame.requests | none
  let .mk [] (.mk (.binary .le z rhs) _) _ := bound.body | none
  guard (field "held" z)
  return ⟨⟨x,y⟩, ← action ctx r, ← action ctx c, ← sumTotal ctx sum,
    ← integer ctx rhs, ← candidate g ctx⟩

def Diagnostic (g : Graph) (test : Program → Prop) :=
  ∃ p c starts, readDiagnostic g = some p ∧ load (diagnostic g) "conserved" = .ready c starts ∧
    Corresponds c starts p ∧ test p

theorem check {g : Graph} {test : Program → Prop}
    (ok : (F0.loaded (diagnostic g) "conserved").isSome) (hit : (readDiagnostic g).isSome)
    (d : Corresponds ((F0.loaded (diagnostic g) "conserved").get ok).val.1
      ((F0.loaded (diagnostic g) "conserved").get ok).val.2 ((readDiagnostic g).get hit))
    (h : test ((readDiagnostic g).get hit)) : Diagnostic g test :=
  ⟨_,_,_, (Option.some_get hit).symm, ((F0.loaded (diagnostic g) "conserved").get ok).property,
    d,h⟩

#time theorem obligations : Diagnostic original Obligations := by
  apply check isolated (by decide +kernel) (by ledger_bridge)
  normalize_program
  constructor
  case toClosed => ledger_closure
  case sumDefined => ledger_arithmetic
  case conservation => ledger_arithmetic
  case capacity => ledger_arithmetic

end Stock
