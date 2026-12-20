import SpecializationGeneralBoundKeys
import SpecializationGeneralCatalog
import SpecializationGeneralRegistry
import SpecializationGeneralArguments
import SpecializationGeneralCache
import SpecializationGeneralEnsure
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
               ``Catalog.unitAt,
               ``Catalog.Well.present,
               ``Catalog.Well.declarations,
               ``Builtins.ground,
               ``lookupT,
               ``resolve,
               ``Tables.shown,
               ``allocName,
               ``freshAlloc,
               ``Ready.hit,
               ``Ready.miss,
               ``Job.check,
               ``stamp,
               ``matched,
               ``ensure] do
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
#print axioms Catalog.Well.present
#print axioms Catalog.Well.declarations
#print axioms Builtins.ground
#print axioms lookupT
#print axioms resolve
#print axioms Tables.shown
#print axioms allocName
#print axioms freshAlloc
#print axioms Ready.hit
#print axioms Ready.miss
#print axioms Job.check
#print axioms stamp
#print axioms matched
#print axioms ensure

end Independence.General
