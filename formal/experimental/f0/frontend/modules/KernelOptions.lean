import KernelCases

namespace F0.Modules.Kernel
open Surface
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def paxos : Graph := inputFile% "paxos"
#time theorem paxos_one_acceptor : linked paxos "one_acceptor" = true := by decide +kernel
#time theorem paxos_three_acceptors : linked paxos "three_acceptors" = true := by decide +kernel
#time theorem paxos_three_ballots : linked paxos "three_ballots" = true := by decide +kernel

def pcr_product : Graph := inputFile% "pcr_product"
#time theorem pcr_product_five : linked pcr_product "five" = true := by decide +kernel

def pcr_stages : Graph := inputFile% "pcr_stages"
#time theorem pcr_stages_five : linked pcr_stages "five" = true := by decide +kernel

def voucher_transaction : Graph := inputFile% "voucher_transaction"
#time theorem voucher_transaction_issue : linked voucher_transaction "issue" = true := by decide +kernel
#time theorem voucher_transaction_transfer : linked voucher_transaction "transfer" = true := by decide +kernel
#time theorem voucher_transaction_redeem : linked voucher_transaction "redeem" = true := by decide +kernel
#time theorem voucher_transaction_cancel : linked voucher_transaction "cancel" = true := by decide +kernel

end F0.Modules.Kernel
