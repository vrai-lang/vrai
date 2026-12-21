import PourIdentity
import PourControls
import CallControls
import B0V1Inventory

open Lean B1.V1 F0029.B0.V1.Inventory
set_option maxHeartbeats 96000000

private def checkProof (root : Name) (required : List Name := []) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let nodes ← constants env root
  for name in required do
    unless nodes.contains name do throwError "missing {name} in {root}"
  for name in [``Receiver.atSite,``Receiver.stageFirst,``Receiver.Staged,``Receiver.Written,
      ``Leaf.root,``Leaf.Valid.compile,``Leaf.Covered,``Pass.Source.buildLeaves,`F0029.Machine.readSource,`F0029.Machine.produce] do
    if nodes.contains name then throwError "unexpected {name} in {root}"
  for (m,_) in ← imports env root do
    if [`LeafGraphs,`PassGraph,`ChainGraphs,`ScalarSelection,`ScalarSamples].contains m then
      throwError "sample dependency {m} in {root}"

private def strictCall : List Name :=
  [``Receiver.invoke,``Receiver.arguments,``Receiver.callEvidence,``Receiver.Rel.staged,
    ``Receiver.Scope.hidden,``Receiver.Free.entries,``Strict.call,``Strict.translate,``Strict.reached_fault,
    ``Receiver.locate,``Pass.aligned,``Pass.finish,``Receiver.Free.All.compile,``Flat.derive,
    ``Receiver.Derives.project,``Receiver.Derives.add,``F0029.Machine.ValueIn.complete]

private def original : List Name :=
  [``Receiver.insideCall,``Receiver.Inside.budget,``Strict.root_room,``Strict.call_room] ++ strictCall

private def writes : List Name :=
  [``Receiver.AppliedAt.assign,``Receiver.Applied.assignment,``Receiver.Applied.binding,
    ``Receiver.Applied.continueAt,``Receiver.Inside.fieldSize,``Receiver.extend,
    ``Receiver.Derives.sub,``Receiver.Result.sub] ++ original

run_cmd checkProof ``Receiver.arguments
run_cmd checkProof ``Receiver.callEvidence
run_cmd checkProof ``Receiver.invoke [``Receiver.arguments,``Receiver.callEvidence,``Strict.call]
run_cmd checkProof ``Receiver.insideCall [``Receiver.locate,``Receiver.invoke,``Receiver.Inside.budget]
run_cmd checkProof ``Receiver.Derives.sub
run_cmd checkProof ``Receiver.Applied.assignment
run_cmd checkProof ``Receiver.Calls.later strictCall
run_cmd checkProof ``Receiver.Calls.unused strictCall
run_cmd checkProof ``Receiver.Calls.masked [``Receiver.invoke,``Receiver.arguments,``Strict.call]
run_cmd checkProof ``Receiver.Calls.freeBody [``Receiver.isolated]
run_cmd checkProof ``Receiver.Calls.gaps [``Strict.no_gap,``Receiver.Calls.unused]
run_cmd checkProof ``Receiver.Pour.identity
run_cmd checkProof ``Receiver.Pour.Mirror.reversed
run_cmd checkProof ``Receiver.Pour.callFive original
run_cmd checkProof ``Receiver.Pour.callThree original
run_cmd checkProof ``Receiver.Pour.Mirror.callFive original
run_cmd checkProof ``Receiver.Pour.assignSmall writes
run_cmd checkProof ``Receiver.Pour.assignBig writes
run_cmd checkProof ``Receiver.Pour.mirrorSmall writes
run_cmd checkProof ``Receiver.Pour.changedBig writes
run_cmd checkProof ``Receiver.Pour.changedSmall writes
run_cmd checkProof ``Receiver.Pour.reachedOverflow writes

#print axioms Receiver.arguments
#print axioms Receiver.callEvidence
#print axioms Receiver.invoke
#print axioms Receiver.insideCall
#print axioms Receiver.Derives.sub
#print axioms Receiver.Applied.assignment
#print axioms Receiver.Calls.later
#print axioms Receiver.Calls.unused
#print axioms Receiver.Calls.masked
#print axioms Receiver.Calls.freeBody
#print axioms Receiver.Calls.gaps
#print axioms Receiver.Pour.identity
#print axioms Receiver.Pour.Mirror.reversed
#print axioms Receiver.Pour.callFive
#print axioms Receiver.Pour.callThree
#print axioms Receiver.Pour.Mirror.callFive
#print axioms Receiver.Pour.assignSmall
#print axioms Receiver.Pour.assignBig
#print axioms Receiver.Pour.mirrorSmall
#print axioms Receiver.Pour.changedBig
#print axioms Receiver.Pour.changedSmall
#print axioms Receiver.Pour.reachedOverflow
