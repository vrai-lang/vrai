import V11JointQuote

/-! Exercise the emitted check itself, including wrong slot certificates.
The proposer never gets to choose which states these controls check. -/
set_option Elab.async false
set_option maxRecDepth 65536
open F0.V11

def subject : ConfinedContext := confined% "graph.json" "pair_filter"
def zero : V := .con 0 [.int 0]
def one : V := .con 0 [.int 1]
def states : Tree := .node (.node .leaf zero .leaf) one .leaf
def heights : Map Nat := .node .leaf zero 1 .leaf
def plan : FairTable.Plan := ⟨subject, Stabilization.descends subject heights⟩
def rule := stabilizes% "graph.json" "pair_filter" 5 1
replaytest prepared := eventuallyAlways% "graph.json" "pair_filter" 5 1

example : prepared = Replay.together plan (Stabilization.row subject rule) := kernel_rfl%
-- The step filter excludes the explicit self step. Its slot cannot name the source.
example : prepared states zero [0, 1] = true := kernel_rfl%
example : prepared states zero [2, 1] = false := kernel_rfl%
-- Hiding the admitted edge or omitting the excluded edge is invalid too.
example : prepared states zero [0, 0] = false := kernel_rfl%
example : prepared states zero [1] = false := kernel_rfl%
-- At the stationary state both raw steps are excluded. Implicit stutter remains.
example : prepared states one [0, 0] = true := kernel_rfl%
example : prepared states one [0, 1] = false := kernel_rfl%
