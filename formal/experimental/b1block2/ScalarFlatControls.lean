import ScalarDevelopment

namespace B1.V1.Tests.Calls
open Surface F0029

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

set_option pp.maxSteps 50

private def letAt : Nat → Machine.Term → Option Machine.Term
  | 0, .bind _ rhs _ => some rhs
  | i+1, .bind _ _ rest => letAt i rest
  | _, _ => none

private def chosen (inlineBody : Bool) : Machine.Term → Bool
  | .piece (.inline (.mk (.if_ ..) _)) => inlineBody
  | .select .. => !inlineBody
  | _ => false

-- Inspect the unannotated RHS after preceding lets, then the actual
-- compiled body. Supplying an Int hint would hide the second path.
def flatCase (g : Graph) (m helper : String) (formal quiet : Bool) : Bool := Id.run do
  let some ctx := context g m | return false
  let some src := Machine.readSource g m | return false
  let [file] := g.files | return false
  let .ok layout := Machine.environment src.frame.header file.ast.items ctx.frame.state
    | return false
  let some f := SourceSem.function? ctx helper | return false
  let some fn := src.plan.functions.find? (·.key == helper) | return false
  let .mk stmts _ _ := f.body
  let some (.let_ _ none e@(.mk (.if_ ..) _) _) := stmts.getLast? | return false
  let some (l,names,_) := Machine.localBindings Machine.expression
    (layout.scope f.params fn.params) false (fn.params.map Prod.fst) stmts.dropLast | return false
  let some rhs := Machine.visit 256 l false names none e | return false
  let some compiled := letAt stmts.dropLast.length fn.body | return false
  unless Machine.shared l names e && Machine.sharedResult l.scalarNames e == formal &&
      chosen formal rhs && chosen formal compiled do return false
  let args : List SourceSem.Val := if formal then [.bool quiet,.int 2,.int 7] else [.bool quiet]
  let values : List TypedTLA.Val := if formal then [.bool quiet,.int 2,.int 7] else [.bool quiet]
  let .ok env := SourceSem.bindParams ctx ⟨[],none,[]⟩ f.params args | return false
  let ρ := (fn.params.zip values).foldl (fun (r : TypedTLA.ValEnv) (p,v) => r.extend p.1 v)
    (fun _ => none)
  let expected : Int := (if quiet then 1 else 6) + (if formal then 1 else 0)
  return decide (SourceSem.evalBlock SourceSem.budget ctx env f.body = .ok (.int expected)) &&
    decide (fn.body.eval src.size ρ = .ok (.int expected))

example : [false,true].all (fun b => flatCase fanGraph "fan" "choose_speed" true b) = true :=
  by decide +kernel
example : [false,true].all (fun b => flatCase fanGraph "fan" "base" false b) = true :=
  by decide +kernel

end B1.V1.Tests.Calls
