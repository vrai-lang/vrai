import SpecializationDiscoveryDeclarations
import SpecializationDiscoverySource
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace Independence.Discovery

open Lean Elab Command in
run_cmd do
  for decl in [``read_origin, ``reader,
               ``split_run, ``resolved_ground, ``owner_at, ``method_origin, ``definition_origin] do
    let axioms ← collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms for {decl}: {axioms}"

#print axioms read_origin
#print axioms reader
#print axioms split_run
#print axioms resolved_ground
#print axioms owner_at
#print axioms method_origin
#print axioms definition_origin
end Independence.Discovery
