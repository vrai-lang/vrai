import SemFrameInductive
import LedgerPilot

namespace Stock
open Surface SourceSem
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def original : Graph := ledger_graph% "stock.json"

theorem source_gap : load original "conserved" = .gap (.frame "model entry") := by rfl

-- A load gap prevents issuance. It does not witness a reachable failure.
theorem unavailable : ¬ Safe original "conserved" := by simp [Safe, source_gap]

open InductiveFrame

structure Input (g : Graph) where
  metadata : Metadata
  accepted : InductiveFrame.read g "conserved" = .ok (some metadata)
  ctx : Ctx
  starts : List Val
  ready : load (operational g "conserved" (some metadata)) "conserved" = .ready ctx starts

def input (g : Graph) : Option (Input g) := do
  match h : InductiveFrame.read g "conserved" with
  | .ok (some a) =>
    let p ← F0.loaded (operational g "conserved" (some a)) "conserved"
    return ⟨a,h,p.val.1,p.val.2,p.property⟩
  | _ => none

theorem isolated : (input original).isSome := by decide +kernel

end Stock
