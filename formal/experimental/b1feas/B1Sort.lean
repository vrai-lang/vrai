import TypedTLA.Eval
open TypedTLA
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

def ascending : List Val := (List.range 4096).map (fun (i : Nat) => Val.int i)
theorem sort4096 : sortVals ascending = ascending := by decide +kernel
#print axioms sort4096
