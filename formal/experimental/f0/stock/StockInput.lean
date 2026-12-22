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

def annotation : ModelEntry → Bool
  | .set k _ _ => k.text == "inductive"
  | _ => false

-- Diagnostic only. Keep every other node, including its original source span.
def diagnostic (g : Graph) : Graph :=
  { g with files := g.files.map fun f =>
    { f with ast := { items := f.ast.items.map fun
      | .model m => .model (if m.name.text == "conserved" then
          { m with entries := m.entries.filter (!annotation ·) } else m)
      | x => x } } }

theorem isolated : (F0.loaded (diagnostic original) "conserved").isSome := by decide +kernel

end Stock
