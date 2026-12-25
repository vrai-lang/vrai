import PatternBoundary
import CanonicalQuote

namespace Frontend.PatternCases
open SourceSem Surface F0.Loading Frontend.PatternBoundary

-- Inspect the resolved method before match admission. Never substitute the
-- inspected frame into a canonical output.
private def context (g : Graph) (m : String) : Option Ctx := do
  let .ok p := prepare g m | none
  let .ok f := frame p m | none
  let .inr raw := evalConsts f [] (constOrder f.consts) | none
  let .ok ctx := bounds raw | none
  return ctx

def barrier (g : Graph) : Bool := Id.run do
  let some c := context g "six" | return false
  let some f := method? c .fn "as_barrier_pc" | return false
  let .mk [] (.mk (.match_ x arms) _) _ := f.body | return false
  let .mk (.mk (.or (a::alts)) t) body s :: rest := arms | return false
  let bad := Arm.mk (.mk (.or (a :: .mk .wild t :: alts)) t) body s
  return (grouped c ["p"] x arms).isSome &&
    (grouped c ["p"] x (bad::rest)).isNone && (grouped c ["p"] x arms.tail).isNone

private def gap {α} : Res α → Bool | .gap _ => true | _ => false

def stutter (g : Graph) : Bool := Id.run do
  let some c := context g "two_procs" | return false
  let some f := method? c .fn "stutters" | return false
  let .mk [] (.mk (.match_ _ [_, .mk p _ _]) _) _ := f.body | return false
  let .mk (.named path fields false) s := p | return false
  let v := Val.ctor "Stutter" 1 (.ofList [.int 1,.int 2])
  let bind := bindings c "Stutter"
  return bind p v == .ok (some [("ctxt",.int 1),("val",.int 2)]) &&
    bind p (.ctor "Stutter" 0 .nil) == .ok none &&
    gap (bind (.mk (.named path fields.reverse false) s) v) &&
    gap (bind (.mk (.named path fields.tail false) s) v) &&
    gap (bind p (.ctor "Stutter" 1 (.ofList [.int 1,.int 3]))) &&
    gap (bind p (.ctor "Stutter" 1 (.ofList [.int 1])))

def mutex (g : Graph) (m : String) : Bool := Id.run do
  let .ok c := F0.Canonical.read g m | return false
  let some f := method? c.ctx .action "li4b" | return false
  let .mk [_ , .requireLet p _ _] _ _ := f.body | return false
  let bind := bindings c.ctx "Temp" p
  let v := Val.set (.ofList [.atom "Proc" 0])
  return bind (.ctor "Temp" 2 (.ofList [v])) == .ok (some [("others",v)]) &&
    bind (.ctor "Temp" 0 .nil) == .ok none &&
    gap (bind (.ctor "Temp" 1 .nil)) &&
    gap (bind (.ctor "Temp" 2 (.ofList [.set (.ofList [.atom "Proc" 5])]))) &&
    gap (bind (.ctor "Other" 2 (.ofList [v])))

end Frontend.PatternCases
