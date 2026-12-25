import ProofStatement
import SemQuote

namespace ProofSource
open Lean

deriving instance ToExpr, ToJson, FromJson for Scope.Slot
deriving instance ToExpr, ToJson, FromJson for Request
deriving instance ToExpr, ToJson, FromJson for RangeSite
deriving instance ToExpr, ToJson, FromJson for Atoms
deriving instance ToExpr, ToJson, FromJson for Constructor
deriving instance ToExpr, ToJson, FromJson for Layout
deriving instance ToExpr, ToJson, FromJson for Cell
deriving instance ToExpr, ToJson, FromJson for Binding
deriving instance ToExpr for Packet

structure Wire where
  tag : String
  graph : String
  model : String
  binding : Binding
  deriving ToJson, FromJson

def decode (text : String) : Except String Surface.Graph :=
  Json.parse text >>= Surface.decodeGraph

def propose : IO Unit := do
  let raw ← IO.FS.readFile "graph.json"
  let model ← IO.FS.readFile "model"
  let g ← IO.ofExcept (decode raw)
  let some b := binding g model | throw (IO.userError "unsupported input")
  IO.FS.writeFile "packet.json" (toJson (Wire.mk version raw model b)).compress

elab "original_graph%" : term => do SourceSem.quoteGraph (← IO.FS.readFile "graph.json")
elab "target_model%" : term => do return toExpr (← IO.FS.readFile "model")
elab "read_packet%" : term => do
  let text ← IO.FS.readFile "packet.json"
  let wire : Wire ← IO.ofExcept (Json.parse text >>= fromJson?)
  unless (toJson wire).compress == text do throwError "noncanonical packet"
  let g ← IO.ofExcept (decode wire.graph)
  -- Retain exactly what each independent elaborator consumed for transport comparison.
  IO.FS.writeFile (toString (← getMainModule) ++ ".packet") text
  return toExpr (Packet.mk wire.tag g wire.model wire.binding)

end ProofSource
