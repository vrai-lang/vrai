import SpecializationGeneralBoundKeys
import SpecializationGeneralCatalog
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace Independence.General

open Lean Elab Command in
run_cmd do
  for decl in [``endpoint,
               ``Tables.write,
               ``Tables.current,
               ``BoundRead.keep,
               ``Regression.sharedKey,
               ``Catalog.Well.resolved,
               ``Catalog.unitAt] do
    let axioms ← collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms for {decl}: {axioms}"

#print axioms endpoint
#print axioms Tables.write
#print axioms Tables.current
#print axioms BoundRead.keep
#print axioms Regression.sharedKey
#print axioms Catalog.Well.resolved
#print axioms Catalog.unitAt

end Independence.General
