import KernelLoads
import KernelImports
import KernelAliases
import KernelOptions
import B0V1Inventory
import Lean.Util.CollectAxioms

open Lean F0029.B0.V1.Inventory F0.Modules F0.Modules.Kernel
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

run_cmd do
  let checks := [
    ``moduleParts_eq, ``hasChar_eq,
    ``F0.Modules.Kernel.child,
    ``F0.Modules.Kernel.grandchild,
    ``F0.Modules.Kernel.expectedOwner,
    ``F0.Modules.Kernel.hidden,
    ``F0.Modules.Kernel.ab_correctness_two_data,
    ``F0.Modules.Kernel.barriers_six,
    ``F0.Modules.Kernel.braf_braf,
    ``F0.Modules.Kernel.ewd998_pcal_three,
    ``F0.Modules.Kernel.german_control_two_nodes,
    ``F0.Modules.Kernel.german_data_two_nodes,
    ``F0.Modules.Kernel.increment_abstract_two_threads,
    ``F0.Modules.Kernel.lock_two_procs,
    ``F0.Modules.Kernel.lock_hs_two_procs,
    ``F0.Modules.Kernel.paxos_one_acceptor,
    ``F0.Modules.Kernel.paxos_three_acceptors,
    ``F0.Modules.Kernel.paxos_three_ballots,
    ``F0.Modules.Kernel.pcr_clean_five,
    ``F0.Modules.Kernel.pcr_product_five,
    ``F0.Modules.Kernel.pcr_stages_five,
    ``F0.Modules.Kernel.peterson_two_procs,
    ``F0.Modules.Kernel.simple_allocator_three_clients,
    ``F0.Modules.Kernel.voucher_life_cycle_three_vouchers,
    ``F0.Modules.Kernel.voucher_transaction_issue,
    ``F0.Modules.Kernel.voucher_transaction_transfer,
    ``F0.Modules.Kernel.voucher_transaction_redeem,
    ``F0.Modules.Kernel.voucher_transaction_cancel]
  unless checks.length == 28 do throwError "incomplete module checks"
  for root in checks do
    let axs ← collectAxioms root
    unless axs.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axiom {root} {axs}"
    logInfo m!"AXIOMS {root} {axs}"
    requireClean root root.toString
