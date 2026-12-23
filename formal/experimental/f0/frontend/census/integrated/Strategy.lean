import TupleEnum
import MapRead

namespace Frontend.Integrated

-- The scan and the theorem generator must prefer the same statement.
def canonicalAvailable (g : Surface.Graph) (m : String) : Bool :=
  (TupleProof.read g m none).isSome || (TupleProof.FiniteMap.readMap g m).isSome

end Frontend.Integrated
