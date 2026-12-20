import SpecializationDiscoverySource
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace Independence.Discovery

open Lean Elab Command in
run_cmd do
  for decl in [``read_origin, ``reader] do
    let axioms ← collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms for {decl}: {axioms}"

#print axioms read_origin
#print axioms reader
end Independence.Discovery
