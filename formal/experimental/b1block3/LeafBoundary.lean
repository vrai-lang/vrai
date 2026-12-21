import LeafGraphs
import B1Cross

namespace B1.V1.Leaf.Controls
open Surface

-- Scheduling affects lexical reading only. Check the old Named.check
-- precondition and the independent crossing on the original graph.
def boundary (g : Graph) (model : String) (old : Bool) : Bool := Id.run do
  let c : Scope.Invocation := ⟨model,[("experimental-certified-run",""),
    ("experimental-require-certification",""),("model",model),("root",".")]⟩
  let some q := classify g c | return false
  let some h := header g c | return false
  let l := q.reading.layout
  return Lex.resolveAll (schedule h) == some q.reading.uses && cross g c l && agrees g model l &&
    accepts g c l == old && l.delta == 1 && l.binding.generated.length == 2 &&
    l.sites.map B1.Site.physical == [1]

theorem order : boundary dieGraph "die_hard" true = true ∧ boundary fanGraph "fan" false = true :=
  by decide +kernel

end B1.V1.Leaf.Controls
