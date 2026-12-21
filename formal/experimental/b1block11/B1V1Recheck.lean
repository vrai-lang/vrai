import B1V1Wrapper

/- Post-search projection test only. The private matrix has already checked
   the packet and reply bytes against its retained route. This test has no
   preflight output, cover decision or fallback. No verdict is inferred. -/
namespace B1.V1.Scheduled.Sample
open F0029.RustSearch

private structure Projection where
  schema : String
  issuer : String
  model : String
  options : List (String × String)
  graph : Surface.Graph
  program : SpockIR.Program
  requests : List Request
  deriving Lean.ToExpr

private def projectPacket (dir : String) : IO Projection := do
  let raw ← IO.ofExcept (Lean.Json.parse
    (← IO.FS.readFile s!"captures/{dir}/matrix-packet.json"))
  let issuer ← IO.ofExcept (raw.getObjValAs? String "contract")
  let w : Wire ← IO.ofExcept (Lean.fromJson? raw)
  return ⟨w.schema,issuer,w.requested.model,w.options,
    ← IO.ofExcept (Surface.decodeGraph w.graph),
    ← IO.ofExcept (SpockIR.decodeProgram w.program),
    ← IO.ofExcept (w.requests.mapM (request w.requested))⟩

elab "matrixInput% " dir:str : term => do
  return Lean.toExpr (← projectPacket dir.getString)

private def recheck (x : Projection) : Bool :=
  CertifiedRun.continuationFree x.program &&
  x.schema == "vrai.rust-search/3" && x.issuer == contract &&
  strict x.model x.options && x.program.model.name == x.model &&
  supportedModel x.program.model &&
  (admit x.graph ⟨x.model,x.options⟩).any fun a =>
    stateLayout a.header x.program && decide (x.requests = requested a.layout)

private def rotor := matrixInput% "orbit"
private def meterInput := matrixInput% "front"
private def jugInput := matrixInput% "die_hard"

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem reclassified :
    recheck rotor = true ∧ recheck meterInput = true ∧ recheck jugInput = true :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

-- Reject an ineligible graph even with the original tag and positive hint.
theorem stale :
    recheck {rotor with graph := {rotor.graph with entry := ""}} = false ∧
    recheck {rotor with issuer := "vrai.recording/1"} = false ∧
    recheck {rotor with requests := rotor.requests.reverse} = false :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms reclassified
#print axioms stale
end B1.V1.Scheduled.Sample
