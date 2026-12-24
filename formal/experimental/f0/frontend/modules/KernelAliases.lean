import KernelCases

namespace F0.Modules.Kernel
open Surface
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def german_control : Graph := inputFile% "german_control"
#time theorem german_control_two_nodes : linked german_control "two_nodes" = true := by decide +kernel

def german_data : Graph := inputFile% "german_data"
#time theorem german_data_two_nodes : linked german_data "two_nodes" = true := by decide +kernel

def lock_hs : Graph := inputFile% "lock_hs"
#time theorem lock_hs_two_procs : linked lock_hs "two_procs" = true := by decide +kernel

def peterson : Graph := inputFile% "peterson"
#time theorem peterson_two_procs : linked peterson "two_procs" = true := by decide +kernel

end F0.Modules.Kernel
