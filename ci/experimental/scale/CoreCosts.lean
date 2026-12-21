import CorePlan

namespace F0029.Indexed.Sample
open Pipeline TypedTLA
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
private def tick (file label : String) : IO Unit :=
  IO.FS.withFile file .append fun f => do f.putStrLn s!"{label} {← IO.monoNanosNow}"

noncomputable def costBase (i : Nat) := decide (((table.toList.drop i).take 16).length = 16)
noncomputable def costStep (i : Nat) := ((table.toList.drop i).take 16).all fun s =>
  !(planCore.1.evA (Model.env s) planCore.1.next).2
noncomputable def costTargets (i : Nat) := ((table.toList.drop i).take 16).all fun s =>
  (planCore.1.evA (Model.env s) planCore.1.next).1.all (table.mem ·)
noncomputable def costFull (i : Nat) := Certificate.block planCore.1 table i 16
