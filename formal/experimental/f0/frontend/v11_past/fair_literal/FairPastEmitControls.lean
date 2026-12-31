import FairPastEmit
import FairPastControls
import B0V1Inventory

/-! Disposable generator controls. The comparison reads the theorem from
the compiled decision, never a status or witness printed by the producer. -/
namespace FairPastEmit.Controls
open F0.V11 FairPastStatementV11
open Lean

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

-- Re-read the parser export independently of FairJob and spell out every
-- component of the expected outcomes, including the stuttering ending.
def graph : Surface.Graph := inputGraph% "history.json"
def good : Input := fairPast% "history.json" "history_ok"
def bad : Input := fairPast% "history.json" "history_bad"
def zero : V := .con 0 [.int 0]
def finish : V := .con 0 [.int 2]

def expectedHolds : Prop := Claim graph "history_ok" good.request .holds
def expectedSkip : Prop :=
  Claim graph "history_bad" bad.request (.refuted [zero, finish] 1 ⟨[zero], finish, []⟩)
def expectedDelayed : Prop :=
  Claim graph "history_bad" bad.request
    (.refuted [zero, zero, finish] 2 ⟨[zero, zero], finish, []⟩)

-- These cases use the reviewed data of history_ok, history_bad, missing
-- and stale_prefix. The same emitter handles both valid refutations.
def casesToWrite : List (String × String × Tree × Proposal) :=
  [("holds", "history_ok", Tests.three, .holds Tests.route Tests.product),
   ("missing", "history_ok", Tests.three, .holds Tests.route .leaf),
   ("skip", "history_bad", Tests.two, .refuted Tests.front 1 Tests.fast),
   ("wrong", "history_bad", Tests.two, .refuted Tests.front 0 Tests.fast),
   ("delayed", "history_bad", Tests.two,
     .refuted [Tests.s 0, Tests.s 0, Tests.s 2] 2 ⟨[Tests.s 0, Tests.s 0], Tests.s 2, []⟩)]

run_cmd do
  let env ← getEnv
  for (label, model, states, proposal) in casesToWrite do
    match emit env Tests.history model states proposal with
    | .error msg => throwError "cannot emit {label}: {msg}"
    | .ok text => IO.FS.writeFile (label ++ "/FairPastDecision.lean") text

open F0029.B0.V1.Inventory in
def compareRequest (expected : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let root := `FairJob.verified
  let some (.thmInfo info) := env.find? root | throwError "missing theorem {root}"
  unless info.levelParams.isEmpty && info.type.isAppOfArity ``Claim 4 do
    throwError "expected a closed Claim"
  unless (← owner env root) == `FairPastDecision do throwError "unexpected theorem owner"
  let deps ← imports env root
  let some (_, direct) := deps[0]? | throwError "missing decision imports"
  unless direct.filter (· != `Init) == #[`FairPastCert] do
    throwError "unexpected decision imports {direct}"
  logInfo m!"IMPORTS {direct} closure {deps.size}"
  let axs ← collectAxioms root
  for ax in axs do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo m!"AXIOMS {root} {axs.toList}"
  let some (.defnInfo want) := env.find? expected | throwError "missing expectation"
  match Kernel.isDefEq env {} info.type want.value with
  | .error _ => throwError "kernel comparison incomplete"
  | .ok false => throwError "REQUEST MISMATCH {expected}"
  | .ok true => logInfo m!"REQUEST MATCH {expected}"

end FairPastEmit.Controls
