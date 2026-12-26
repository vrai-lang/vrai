import V11DirectQuote

/-! Test candidate clauses independently of proposal. -/
namespace F0.V11.Response.Direct.Controls
set_option Elab.async false
set_option maxRecDepth 65536

def graph : Surface.Graph := inputGraph% "graph.json"

def accepts (model : String) (n : Nat) (x : Int) : Option Bool := do
  let .ok c := readQ graph model | none
  let (k, _) :: _ := c.standings | none
  let qs ← Response.read graph model c k
  guard (qs.length == 2)
  return row c (qs.map (·, n)) (.con 0 [.int x])

-- A different clause works at each waiting state. Neither one works at both.
example : accepts "alternating" 0 0 = some true := kernel_rfl%
example : accepts "alternating" 0 1 = some false := kernel_rfl%
example : accepts "alternating" 1 0 = some false := kernel_rfl%
example : accepts "alternating" 1 1 = some true := kernel_rfl%
-- Check every outcome, even if the first would settle the goal.
example : accepts "nondeterministic" 0 0 = some false := kernel_rfl%
-- A raw reply outside the bound is enabled. It cannot justify a fair continuation.
example : accepts "blocked" 0 0 = some true := kernel_rfl%
example : accepts "always_enabled" 1 0 = some false := kernel_rfl%

end F0.V11.Response.Direct.Controls
