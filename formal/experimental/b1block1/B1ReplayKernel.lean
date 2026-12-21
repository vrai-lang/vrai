import B1ScopeControls
import B1Named
import RustSearchQuotation

namespace B1.Controls
open F0029 Pipeline

private def readIR (id : String) : IO SpockIR.Program := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (id ++ "/ir.json")) >>= SpockIR.decodeProgram)

elab "recordedIR% " id:str : term => do
  return Lean.toExpr (← readIR id.getString)

elab "recordedRows% " id:str : term => do
  let p ← readIR id.getString
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (id.getString ++ "/rows.json")))
  let xs ← IO.ofExcept (CertifiedRun.readRows p json "rows")
  return Lean.toExpr (p,xs)

def boundary (g : _root_.Surface.Graph) (p : SpockIR.Program) : Option (Nat × Bool × Bool) := do
  let ir ← (SpockIR.Ctx.load p).toOption
  let c ← Machine.produce g p.model.name
  return (Fuel.budget ir c.model, B1Feas.compareIR ir c.model 32, Fuel.profile.test ir c.model)

def replayPair (g : _root_.Surface.Graph) (input : SpockIR.Program × List SpockIR.Val) :
    Option (Bool × Bool) := do
  let (p,xs) := input
  let call := strict p.model.name
  let ir ← (SpockIR.Ctx.load p).toOption
  let c ← Machine.produce g call.model
  let r ← scope g call
  let first ← r.layout.sites[0]?
  guard (accepts g call r.layout && Finite.ready c && Fuel.profile.test ir c.model)
  return (Witness.replayNamedInvC c.model (Named.trace ir xs) first.physical,
    Named.check (call := call) c r.layout ir xs 0)

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option pp.maxSteps 120

example : Fuel.height (.any [.ret (.intLit 1)]) = 2 := by decide +kernel
example : boundary (blockGraph% "arms40") (recordedIR% "arms40") =
    some (40,false,true) := by decide +kernel

def g_conflict := blockGraph% "conflict"
def t_conflict := recordedRows% "conflict"
example : replayPair g_conflict t_conflict =
    some (true,false) := by decide +kernel
def g_both := blockGraph% "both"
def t_both := recordedRows% "both"
example : replayPair g_both t_both =
    some (true,true) := by decide +kernel
def g_die_hard := blockGraph% "die_hard"
def t_die_hard := recordedRows% "die_hard"
example : replayPair g_die_hard t_die_hard =
    some (true,true) := by decide +kernel

end B1.Controls
