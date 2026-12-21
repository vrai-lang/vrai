import RustSearchInputs
import SurfaceQuote

namespace B1.Repeated
open F0029 Pipeline TypedTLA

elab "rangeGraph% " id:str : term => do
  F0029.quoteGraph (← IO.FS.readFile (id.getString ++ "/graph.json"))

def row (x : Nat) := Val.pair (.int (Int.ofNat x)) (.int 0)

-- The real producer, one slot-zero predicate, and twenty different
-- environments near the end of the materialized interval.
def batch (g : _root_.Surface.Graph) (width : Nat) : Bool := Id.run do
  let some c := Machine.produce g "probe" | return false
  let [bound,_] := c.model.invs | return false
  if c.source.index 0 != 1 then return false
  let test := fun x => c.model.ev (Model.env (row x)) bound
  return (List.range 20).all fun i =>
    decide (test (width - 20 + i) = .ok (.bool true))

end B1.Repeated
