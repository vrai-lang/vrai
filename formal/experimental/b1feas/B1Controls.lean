import B1Compare
import B1Equiv

namespace B1Feas
open Pipeline Pipeline.Lowering TypedTLA

private def experiment : Action :=
  .any [.any [], .ret (.intLit 2), .any [.ret (.intLit 1), .any [],
    .req (.boolLit false) (.ret (.intLit 3)), .ret (.intLit 2)],
    .req (.boolLit true) (.ret (.add (.intLit 9223372036854775807) (.intLit 1)))]

example : evalActionM {ints := .checked64} (fun _ => none) (action 8 [] experiment) =
    ([.int 2,.int 1,.int 2],true) := by decide +kernel

private def check (id : String) : IO Pair := do
  let p ← load id
  unless p.ready && compareIR p.ir p.produced 32 do
    throw (IO.userError s!"{id} failed normalized comparison")
  return p

private def state (x : Int) := Val.pair (.int x) (.int 0)

private def result (id : String) (x : Int) (xs : List Int) (fault : Bool) : IO Unit := do
  let p ← check id
  for m in [p.lifted,p.produced,norm 32 p.lifted,norm 32 p.produced] do
    let r := m.evA (Model.env (state x)) m.next
    unless decide (r = (xs.map state,fault)) do
      throw (IO.userError s!"{id} on {x}: {repr r}")

#eval do
  let p ← check "die_hard"
  let m := p.produced
  let .any [a,.any [b,.any [c,.any [d,.any [e,f]]]]] := m.next
    | throw (IO.userError "missing binary choice")
  for xs in [[b,a,c,d,e,f],[a,b,c,d,f],[a,b,c,d,e,e]] do
    if compareIR p.ir {m with next := .any xs} 32 then
      throw (IO.userError "changed ordered choice accepted")
  -- A dormant bind changes neither selected action. Only #608 should object.
  let extra : SpockIR.Action := ⟨"unused",0,[],.bind 0 0 [] .stop⟩
  let more := p.ir.prog.actions.push extra
  let ir := {p.ir with prog := {p.ir.prog with actions := more}}
  let some cx := mkCx ir | throw (IO.userError "substituted context")
  let some l := liftModel cx liftFuel | throw (IO.userError "substituted lift")
  unless modelEq (norm 32 l) (norm 32 m) && !CertifiedRun.continuationFree ir.prog &&
      !compareIR ir m 32 do throw (IO.userError "continuation bypass")
  for id in ["arms2","arms3","arms6","lt","gt","le","ge","single","nested","later",
             "single_let","nested_let","later_let","chain","formal","capture"] do
    discard (check id)
  result "shadow" 0 [0] false
  result "lexical" 0 [1] false
  result "neg" 0 [-1] false
  result "edge" 0 [-9223372036854775807] false
  result "minimum" 0 [-9223372036854775808] false
  result "computed" 0 [-9223372036854775808] false
  result "maximum" 0 [9223372036854775807] false
  result "require" 0 [1] false
  result "require" 1 [] false
  result "enabled" 0 [0] true
  result "disabled" 0 [0] false
  result "only" 0 [] true
  result "mixed" 0 [0] true
  IO.println "29 executed comparisons, ordered choice mutations and dormant continuation checked"

end B1Feas
