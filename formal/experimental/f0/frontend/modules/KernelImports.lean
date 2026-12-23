import KernelCases

namespace F0.Modules.Kernel
open Surface
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def barriers : Graph := inputFile% "barriers"
#time theorem barriers_six : linked barriers "six" = true := by decide +kernel

def braf : Graph := inputFile% "braf"
#time theorem braf_braf : linked braf "braf" = true := by decide +kernel

def ewd998_pcal : Graph := inputFile% "ewd998_pcal"
#time theorem ewd998_pcal_three : linked ewd998_pcal "three" = true := by decide +kernel

end F0.Modules.Kernel
