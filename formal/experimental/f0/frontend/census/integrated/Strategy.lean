import TupleEnum
import MapRead

namespace Frontend.Integrated

-- The scan and the theorem generator must prefer the same statement.
def canonicalAvailable (g : Surface.Graph) (m : String) : Bool :=
  match F0.loaded g m with
  | none => false
  | some pair =>
    match TupleProof.selectContext pair.val.1 pair.val.2 with
    | some (.tuple _) | some (.finiteMap _) => true
    | _ => false

end Frontend.Integrated
