import TypedTLA.Eval
open TypedTLA
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

-- Force the whole spine and every element in the actual ascending interval.
theorem range4096 : makeRangeSet 0 4095 =
    (List.range 4096).map (fun (i : Nat) => Val.int i) := by decide +kernel
#print axioms range4096
