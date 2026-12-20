import SpecializationCases
import SpecializationProvider
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace Independence

open Lean Elab Command in
run_cmd do
  for decl in [``independent, ``observations, ``RecordingProof.certified, ``siblings,
               ``Cases.Family.stable, ``Cases.Family.production, ``Provider.independent] do
    let axioms ← collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms for {decl}: {axioms}"

#print axioms observations
#print axioms RecordingProof.certified
#print axioms Cases.Family.stable
#print axioms Cases.Family.production
#print axioms Provider.independent
end Independence
