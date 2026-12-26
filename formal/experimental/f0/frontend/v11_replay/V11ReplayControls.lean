import V11JointQuote

/-! Exercise the emitted check itself, including wrong slot certificates.
The proposer never gets to choose which states these controls check. -/
set_option Elab.async false
set_option maxRecDepth 65536
open F0.V11

def subject : ConfinedContext := confined% "graph.json" "pair_filter"
def zero : V := .con 0 [.int 0]
def one : V := .con 0 [.int 1]
open Replay.Graded (tag)
def startRow := tag zero 1
def endRow := tag one 0
def states : Tree := .node (.node .leaf startRow .leaf) endRow .leaf
def rule := stabilizes% "graph.json" "pair_filter" 5 1
replaytest prepared := eventuallyAlways% "graph.json" "pair_filter" 5 1

example : prepared = Replay.Graded.together subject rule := kernel_rfl%
-- The step filter excludes the explicit self step. Its slot cannot name the source.
example : prepared states startRow [0, 1] = true := kernel_rfl%
example : prepared states startRow [2, 1] = false := kernel_rfl%
-- Hiding the admitted edge or omitting the excluded edge is invalid too.
example : prepared states startRow [0, 0] = false := kernel_rfl%
example : prepared states startRow [1] = false := kernel_rfl%
-- At the stationary state both raw steps are excluded. Implicit stutter remains.
example : prepared states endRow [0, 0] = true := kernel_rfl%
example : prepared states endRow [0, 1] = false := kernel_rfl%

-- The correct destination with no decrease cannot justify a changing step.
example : prepared states (tag zero 0) [0, 1] = false := kernel_rfl%
-- An additional higher copy cannot hide a bad row at the smaller rank.
def duplicate : Tree := .node states (tag zero 0) .leaf
example : Replay.cover prepared duplicate duplicate
    (.node (.node (.node .leaf [0, 2] .leaf) [0, 0] .leaf) [0, 2] .leaf) = false := kernel_rfl%
