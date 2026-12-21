import RustSearchInputs
import CertifiedRun.Order
import Surface.Check.Model

/- Diagnostic oracle only. Compare the actual structural producer to the executed IR. -/
namespace B1Feas
open Pipeline Pipeline.Lowering TypedTLA F0029

structure Pair where
  ir : SpockIR.Ctx
  lifted : Model
  produced : Model
  ordinary : _root_.Surface.Check.St
  ready : Bool

def readJson (file : String) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))

def load (id : String) : IO Pair := do
  let g ← IO.ofExcept (_root_.Surface.decodeGraph (← readJson s!"{id}/graph.json"))
  let p ← IO.ofExcept (SpockIR.decodeProgram (← readJson s!"{id}/ir.json"))
  unless CertifiedRun.continuationFree p do throw (IO.userError "#608")
  let .ok ir := SpockIR.Ctx.load p | throw (IO.userError "IR load")
  let some c := mkCx ir | throw (IO.userError "context")
  let some l := liftModel c liftFuel | throw (IO.userError (refusedPart c))
  let .ok plain := _root_.Surface.Check.checkModel g p.model.name false
    | throw (IO.userError "ordinary")
  let some core := Machine.produce g p.model.name | throw (IO.userError "production")
  return ⟨ir,l,core.model,plain,Finite.ready core⟩

def failures (l e : Model) : List String :=
  let c := l.cfg
  let checks := [("cfg",decide (l.cfg = e.cfg)), ("deadlock",l.deadlock == e.deadlock),
    ("assumes",eqEs c [] l.assumes e.assumes), ("init",Alias.aeqRight c [] l.init e.init),
    ("next",Alias.aeqRight c stateVars l.next e.next),
    ("invs",eqEs c stateVars l.invs e.invs),
    ("constraints",eqEs c stateVars l.constraints e.constraints),
    ("stepConstraints",eqEs c stepVars l.stepConstraints e.stepConstraints),
    ("stepProps",eqEs c stepVars l.stepProps e.stepProps),
    ("terminal",eqOpt c stateVars l.terminal e.terminal)]
  (checks.filter (!·.2)).map Prod.fst

def shape : Nat → Action → String
  | 0, _ => "..."
  | n+1, .any xs => "(" ++ String.intercalate "," (xs.map (shape n)) ++ ")"
  | _, _ => "*"

def inspectPair (id : String) : IO Pair := do
  let p ← load id
  let l := p.lifted
  let e := p.produced
  let bad := failures l e
  unless checkLowering p.ir e == bad.isEmpty do throw (IO.userError "component disagreement")
  let invs := ((l.invs.zip e.invs).map fun (x,y) => eqE l.cfg stateVars [] x y)
  IO.println s!"{id} ready={p.ready} failed={bad} invs={invs} {shape 16 l.next}/{shape 16 e.next}"
  IO.FS.writeFile s!"{id}/terms.txt" s!"{repr l.next}\n{repr e.next}\n{repr l.invs}\n{repr e.invs}"

  return p
end B1Feas
