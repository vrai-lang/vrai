import B1V1Named
import RustSearchQuotation

namespace B1.V1.Scheduled.Sample
open F0029

-- These are VM observations. No sealed strict observation or staged
-- packet is available from these executions.
structure Run where
  graph : Surface.Graph
  program : SpockIR.Program
  sites : CertifiedRun.Sites
  modelSite : CertifiedRun.Site
  files : List String
  listed : List String
  rows : List SpockIR.Val
  name : Option String
  distinct : Nat
  deriving Lean.ToExpr

def readObservation (dir : String) : IO Run := do
  let json := fun (file : String) => do
    IO.ofExcept (Lean.Json.parse (← IO.FS.readFile s!"captures/{dir}/{file}.json"))
  let graph ← json "graph"
  let g ← IO.ofExcept (Surface.decodeGraph graph)
  let [listing] ← IO.ofExcept (graph.getObjValAs? (List Lean.Json) "inventory")
    | throw (IO.userError "expected one inventory")
  let listed ← IO.ofExcept (listing.getObjValAs? (List String) "invariant")
  let raw ← json "ir"
  let ir ← IO.ofExcept (SpockIR.decodeProgram raw)
  unless listing == Lean.Json.mkObj [("model",.str ir.model.name),
      ("invariant",Lean.toJson listed),("step_property",.arr #[]),("temporal",.arr #[]),
      ("refinement",.arr #[]),("fairness",Lean.toJson (0 : Nat))] do
    throw (IO.userError "unexpected model inventory")
  let actions ← IO.ofExcept (CertifiedRun.declarations raw "actions")
  let fns ← IO.ofExcept (CertifiedRun.declarations raw "fns")
  let ms ← IO.ofExcept ((← IO.ofExcept (raw.getObjVal? "model")).getObjValAs? _ "span")
  let files ← IO.ofExcept (raw.getObjValAs? _ "files")
  let rows ← IO.ofExcept (CertifiedRun.readRows ir (← json "rows") "rows")
  let result ← json "result"
  let outcome ← IO.ofExcept (result.getObjVal? "outcome")
  let name ← match ← IO.ofExcept (outcome.getObjValAs? String "kind") with
    | "invariant" => pure (some (← IO.ofExcept (outcome.getObjValAs? String "name")))
    | "deadlock" => pure none
    | _ => throw (IO.userError "unexpected outcome")
  unless (← json "settings") == RustSearch.settings do throw (IO.userError "VM settings")
  return ⟨g,ir,⟨actions,fns⟩,ms,files,listed,rows,name,← IO.ofExcept (result.getObjValAs? _ "distinct")⟩

elab "vmRun% " id:str : term => do
  return Lean.toExpr (← readObservation id.getString)

def die := vmRun% "die_hard"
def front := vmRun% "front"
def conflict := vmRun% "conflict"
def both := vmRun% "simultaneous"
def stuck := vmRun% "stuck"

def call (r : Run) : Scope.Invocation :=
  ⟨r.program.model.name,[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model",r.program.model.name),("root",".")]⟩

def test (r : Run) (i : Nat) : Option (Bool × Nat × Bool) := do
  let a ← admit r.graph (call r)
  let ir ← (SpockIR.Ctx.load r.program).toOption
  let site ← a.layout.sites[i]?
  return (accepts r.graph (call r) a.layout,site.physical,check a ir r.rows i)

end B1.V1.Scheduled.Sample
