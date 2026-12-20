import SpecializationChainScan
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace Independence.Chain

open Lean Elab Command in
run_cmd do
  for decl in [``scan,
               ``exhausted] do
    let axioms ← collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms for {decl}: {axioms}"

#print axioms scan
#print axioms exhausted

end Independence.Chain
