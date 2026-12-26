import V11RecurrenceQuote

/-! Rejected evidence, independently of which witnesses the proposer tries. -/

namespace F0.V11.Recurrence.Controls
set_option Elab.async false

def zero : V := .con 0 [.int 0]
def one : V := .con 0 [.int 1]
def two : V := .con 0 [.int 2]

def raw : ConfinedContext := confined% "graph.json" "raw"
def blocked : ConfinedContext := confined% "graph.json" "blocked"
def trapped : ConfinedContext := confined% "graph.json" "trapped"
def finished : ConfinedContext := confined% "graph.json" "finished"

def loopAt (v : V) (tail : List V) : Map Way := .node .leaf v (.loop ⟨[], v, tail⟩) .leaf

-- Raw enabledness prevents stuttering. A loop taking an exit is illegal too.
example : route raw (loopAt zero []) zero = false := kernel_rfl%
example : route raw (loopAt zero [two]) zero = false := kernel_rfl%
-- The action is enabled, but a step filter bars the actual pair.
example : route blocked (loopAt zero [one]) zero = false := kernel_rfl%
-- A fair loop at the start does not settle a later reachable state.
example : route trapped (loopAt zero []) zero = true := kernel_rfl%
example : route trapped (loopAt one []) one = false := kernel_rfl%
-- Stuttering remains available at a goal where the fair action is disabled.
example : route finished (loopAt one []) one = true := kernel_rfl%
-- Two admitted hops cannot justify each other without strict descent.
def circular : Map Way := .node .leaf zero (.step 1 one) (.node .leaf one (.step 1 zero) .leaf)
example : route raw circular zero = false := kernel_rfl%

end F0.V11.Recurrence.Controls
