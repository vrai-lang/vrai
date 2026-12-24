import KernelCases

namespace F0.Modules.Kernel
open Surface
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def ab_correctness : Graph := inputFile% "ab_correctness"
#time theorem ab_correctness_two_data : starts ab_correctness "two_data" = true := by decide +kernel

def increment_abstract : Graph := inputFile% "increment_abstract"
#time theorem increment_abstract_two_threads : starts increment_abstract "two_threads" = true := by decide +kernel

def lock : Graph := inputFile% "lock"
#time theorem lock_two_procs : starts lock "two_procs" = true := by decide +kernel

def pcr_clean : Graph := inputFile% "pcr_clean"
#time theorem pcr_clean_five : starts pcr_clean "five" = true := by decide +kernel

def simple_allocator : Graph := inputFile% "simple_allocator"
#time theorem simple_allocator_three_clients : starts simple_allocator "three_clients" = true := by decide +kernel

def voucher_life_cycle : Graph := inputFile% "voucher_life_cycle"
#time theorem voucher_life_cycle_three_vouchers : starts voucher_life_cycle "three_vouchers" = true := by decide +kernel

end F0.Modules.Kernel
