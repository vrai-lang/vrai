import B1V1Wrapper

/- The private matrix already checked the packet and reply against the
   retained route. Read its fixture for quotation. Identity copies, strict
   flags and hashes remain fixture data. There is no live driver here. -/
namespace B1.V1.Scheduled.Matrix
open F0029.RustSearch
open Lean (Json toJson fromJson?)

private def listing (raw : Json) : Except String Listing := do
  let names ← raw.getObjValAs? (List String) "invariant"
  let name ← raw.getObjValAs? String "model"
  unless raw == Json.mkObj [("model",.str name),("invariant",toJson names),
      ("step_property",.arr #[]),("temporal",.arr #[]),("refinement",.arr #[]),
      ("fairness",toJson (0 : Nat))] do throw "unexpected model inventory"
  return ⟨name,names,[],[],[],0⟩

-- The source graph is retained in the packet. No layout, preflight answer
-- or program choice is read from the classifier projection.
def decodeFixture (raw : Json) : Except String (Retained × Packet) := do
  let .obj fields := raw | throw "expected matrix packet"
  let issuer ← raw.getObjValAs? String "contract"
  let w : Wire ← fromJson? raw
  unless Json.obj (fields.erase "contract") == toJson w && w.settings == settings do
    throw "fixture shape or settings"
  let g ← Surface.decodeGraph w.graph
  let program ← SpockIR.decodeProgram w.program
  let requests ← w.requests.mapM (request w.requested)
  let actions ← CertifiedRun.declarations w.program "actions"
  let functions ← CertifiedRun.declarations w.program "fns"
  let model ← (← w.program.getObjVal? "model").getObjValAs? CertifiedRun.Site "span"
  let files ← w.program.getObjValAs? (List String) "files"
  let inventory ← (← w.graph.getObjValAs? (List Json) "inventory").mapM listing
  let kept : Retained := ⟨w.schema,issuer,w.capture,vm,files,model,inventory⟩
  let obs : Observation :=
    ⟨w.observed,← fromJson? w.origin,w.mandatory,w.cached,w.unchecked,w.exit⟩
  let answer ← match w.kind,w.exit with
    | "ok",0 => do
      unless w.rows.isEmpty && w.name.isEmpty && w.origin == .null do throw "mixed closure"
      pure (Answer.closure (← CertifiedRun.readRows program raw "cover"))
    | "invariant",12 => do
      unless w.cover.isEmpty && !w.name.isEmpty && !w.rows.isEmpty &&
        w.origin == toJson w.requested do throw "mixed or unbound trace"
      pure (Answer.invariant w.name (← CertifiedRun.readRows program raw "rows"))
    | _,_ => throw "unsupported kind or exit"
  return (kept,⟨w.requested,obs,w.options,g,program,⟨actions,functions⟩,requests,w.distinct,answer⟩)

def read (dir : String) : IO Wrapper := do
  let raw ← IO.FS.readFile s!"captures/{dir}/matrix-packet.json"
  let (e,p) ← IO.ofExcept (Json.parse raw >>= decodeFixture)
  let some l := layoutOf p
    | throw (IO.userError "no source layout")
  IO.ofExcept (propose p.id e p l)

elab "matrixRead% " dir:str : term => quoteWrapper (read dir.getString)

end B1.V1.Scheduled.Matrix
