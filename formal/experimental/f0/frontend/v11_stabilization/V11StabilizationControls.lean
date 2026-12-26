import V11StabilizationQuote

/-! A constant rank cannot justify a changing step, and cutting off a
raw exit does not give permission to stop. -/
namespace F0.V11.Stabilization.Controls
set_option Elab.async false
set_option maxRecDepth 65536

def settles : ConfinedContext := confined% "graph.json" "settles"
def blocked : ConfinedContext := confined% "graph.json" "blocked"
def zero : V := .con 0 [.int 0]
def two : V := .con 0 [.int 2]
def three : V := .con 0 [.int 3]

example : descends settles .leaf zero (legal.steps settles.base zero) = false := kernel_rfl%
example : descends settles .leaf three (legal.steps settles.base three) = true := kernel_rfl%
example : descends blocked .leaf two (legal.steps blocked.base two) = false := kernel_rfl%

end F0.V11.Stabilization.Controls
