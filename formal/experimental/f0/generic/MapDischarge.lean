import MapProof
import TupleDischarge

namespace TupleProof.FiniteMap
open SourceSem

theorem fromMap (g : Surface.Graph) (m : String)
    (ready : (F0.loaded g m).isSome) (hit : (readMap g m).isSome)
    (init : initial ((F0.loaded g m).get ready).val.1 ((F0.loaded g m).get ready).val.2 =
      some (((readMap g m).get hit).shape,((readMap g m).get hit).starts))
    (off : ((F0.loaded g m).get ready).val.1.frame.deadlock.enabled = false)
    (ok : ((readMap g m).get hit).shape.checked ((F0.loaded g m).get ready).val.1 = true)
    (bridge : ((readMap g m).get hit).source ((F0.loaded g m).get ready).val.1)
    (check : ((readMap g m).get hit).check = true) : Safe g m :=
  establish ((F0.loaded g m).get ready).property _ init off ok bridge check

macro "map_source" : tactic => `(tactic| (
  unfold Plan.source
  repeat' intro
  exact ⟨rfl,rfl⟩))

macro "prove_map" : tactic => `(tactic| (
  apply fromMap _ _ (by decide +kernel) (by decide +kernel) rfl rfl rfl
  · map_source
  · rfl))

-- Only clients importing this extension see the additional proof strategy.
macro_rules
  | `(tactic| prove_tuple) => `(tactic| first | prove_tuple_with none | prove_map)

end TupleProof.FiniteMap
