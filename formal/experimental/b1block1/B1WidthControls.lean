import B1Repeated
import B1InventoryControls
import B1Fuel
import B1Compare
import B1Cross

namespace B1.Repeated
open F0029 Pipeline TypedTLA

-- Out-of-range controls and the actual next edges are checked outside
-- the timed proof, including wraparound from the inclusive upper bound.
#eval do
  for width in [256,1024] do
    let id := s!"bounds{width}"
    let p ← B1Feas.load id
    let g ← Controls.graph id
    let call := Controls.strict "probe"
    let some r := scope g call | throw (IO.userError "no scalar scope")
    let m := p.produced
    let [bound,_] := m.invs | throw (IO.userError "no generated check")
    let start := width - 20
    unless p.ready && accepts g call r.layout && r.layout.delta == 1 &&
        Fuel.profile.test p.ir m &&
        decide (m.evA (fun _ => none) m.init = ([row start],false)) do
      throw (IO.userError s!"{id} preconditions")
    for i in [:20] do
      let v := row (start + i)
      let w := row (start + (i+1)%20)
      unless decide (m.evA (Model.env v) m.next = ([w],false)) &&
          decide (m.ev (Model.env v) bound = EvalRes.ok (.bool true)) do
        throw (IO.userError s!"{id} failed at {i}")
    for v in [Val.pair (.int (-1)) (.int 0),row width] do
      unless decide (m.ev (Model.env v) bound = EvalRes.ok (.bool false)) do
        throw (IO.userError "out-of-range state passed")
    IO.println s!"{id} checked 20 steps and both exclusions"

end B1.Repeated
