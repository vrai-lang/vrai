import RustSearch

/- Diagnostic only. Nothing here constructs an Established result or issues a claim. -/
namespace Deadlock
open F0029 F0029.RustSearch Pipeline Pipeline.Surface
open Lean (Json)

def call (model : String) : _root_.Scope.Invocation :=
  ⟨model,[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model",model),("root",".")]⟩

def probe (raw : Json) : Except String String := do
  let g ← _root_.Surface.decodeGraph (← raw.getObjVal? "graph")
  let m ← raw.getObjValAs? String "model"
  let code ← raw.getObjValAs? Nat "historicalExit"
  let plain := (_root_.Surface.Check.checkModel g m false).toOption.isSome
  let scope := match _root_.Scope.classifyInput limits g (call m) with
    | .inScope _ => "in"
    | .refused r => (reprStr r).replace "\n" " "
  let core := (Machine.produce g m).any (fun c => Finite.ready c && c.model.deadlock)
  let lowered : String := match SpockIR.decodeProgram (← raw.getObjVal? "program") with
    | .error e => e
    | .ok prog => match SpockIR.Ctx.load prog, Tr.accept g m with
      | .ok c, .ok t => toString (Lowering.checkLowering c t.model.M)
      | .error _, _ => "IR load"
      | _, .error _ => "translation"
  return s!"{g.entry} {m} exit={code} plain={plain} scope={scope} core={core} lowering={lowered}"

def inventory (path : System.FilePath) : IO Unit := do
  let rows ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile path)) >>= Json.getArr?)
  for row in rows do
    IO.println (← IO.ofExcept (probe row))

end Deadlock
