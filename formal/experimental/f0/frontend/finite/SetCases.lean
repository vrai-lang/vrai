import FiniteSets
import CanonicalQuote
import F0Graph

namespace Frontend.SetCases
open SourceSem Surface F0.Loading F0.Loading.FiniteSets

def constant (g : Graph) (m k : String) (size : Nat) : Bool := Id.run do
  let .ok p := prepare g m | return false
  let .ok f := frame p m | return false
  let .ok (name,.set xs) := FiniteSets.first f [] (constOrder f.consts) | return false
  return name == k && xs.toList.length == size

def allocation (g : Graph) (m : String) : Bool := Id.run do
  let .ok c := F0.Canonical.read g m | return false
  let .mk [] e _ := c.ctx.frame.next.body | return false
  let e := match e with
    | .mk (.any [] (.arms (x::_))) _ => x
    | other => other
  let .mk (.any [.mk _ (.type a) _,.mk _ (.type b) _] _) _ := e | return false
  let .ok clients := carrier c.ctx a 4096 | return false
  let .ok sets := subsets c.ctx clients.length b | return false
  return clients.length == 3 && sets.length == 4

def voucher (g : Graph) (m : String) : Bool := Id.run do
  let .ok c := F0.Canonical.read g m | return false
  let some f := method? c.ctx .action "vtp_commit" | return false
  let .mk (_ :: .require (.mk (.binary .eq _ a) _) _ ::
      .require (.mk (.binary .eq _ b) _) _ :: _) _ _ := f.body | return false
  let .ok (.set xs) := FiniteSets.identity c.ctx a | return false
  let .ok (.set ys) := FiniteSets.identity c.ctx b | return false
  let atoms := fun (n : String) => (List.range 3).map (Val.atom n)
  return xs.toList == atoms "Holder" && ys.toList == atoms "Counterparty"

private def ctx := ((F0.Canonical.read (F0.graph .direct) "probe").toOption.get (by decide +kernel)).ctx
private def s : Span := ⟨0,1⟩
private def path (x : String) : Path := ⟨[⟨x,s⟩],s⟩
private def boolTy : TypeExpr := .mk (.path (path "Bool") []) s
private def setTy (n : String) : TypeExpr := .mk (.path (path n) [boolTy]) s
private def comp (x : String) (guard : Option Expr) : Expr :=
  .mk (.setOf (.mk (.path (path x)) s) [.mk (.mk (.path (path "i")) s) (.type boolTy) s] guard) s
private def gap {α} : Res α → Bool | .gap _ => true | _ => false

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
theorem controls :
    FiniteSets.identity ctx (comp "i" none) = .ok (.set (.ofList [.bool false,.bool true])) ∧
    gap (FiniteSets.identity ctx (comp "x" none)) ∧
    gap (FiniteSets.identity ctx (comp "i" (some (.mk (.bool false) s)))) ∧
    subsets ctx 1024 (setTy "Set") = .ok
      [.set .nil,.set (.ofList [.bool false]),.set (.ofList [.bool true]),
       .set (.ofList [.bool false,.bool true])] ∧
    gap (subsets ctx 1025 (setTy "Set")) ∧ gap (subsets ctx 0 (setTy "Set")) ∧
    gap (subsets ctx 1 (setTy "Seq")) ∧ gap (carrier ctx boolTy 1) ∧
    gap (carrier ctx (.mk (.range (.mk (.int 0) s) (.mk (.int 4096) s) true) s) 4096) := by
  decide +kernel
end Frontend.SetCases
