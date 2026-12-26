import V11ResponseQuote

/-! Forged evidence for a trigger that can go unanswered. -/

namespace F0.V11.Response.Controls
set_option Elab.async false
set_option maxRecDepth 65536

def forgotten : ConfinedContext := confined% "graph.json" "forgotten"
def graph : Surface.Graph := inputGraph% "graph.json"
def zero : V := .con 0 [.int 0]
def one : V := .con 0 [.int 1]
def fake : Evidence :=
  ⟨.node .leaf zero 1 (.node .leaf one 0 .leaf), .split 1 (.often 0) (.often 0)⟩

def probe : Option (List Bool) := do
  let (k, _) :: _ := forgotten.standings | none
  let [q] ← read graph "forgotten" forgotten k | none
  return [
    valid forgotten q ⟨.leaf, .done⟩ zero,
    valid forgotten q { fake with number := .node .leaf zero 1 .leaf } zero,
    valid forgotten q fake zero,
    edge forgotten.fairness q fake one 0 one,
    valid forgotten q fake one]

-- Missing trigger, lost successor, then a valid prefix with a fair
-- stutter at one. The stutter and its row must both be rejected.
example : probe = some [false, false, true, false, false] := kernel_rfl%

end F0.V11.Response.Controls
