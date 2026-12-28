import V11TwoQuote

namespace F0.V11.TwoEdges
set_option Elab.async false
set_option maxRecDepth 65536

def toggle : TwoContext := two% "unit_steps_ok/g.json" "unit_steps_ok"
def jump : TwoContext := two% "unit_steps_bad/g.json" "unit_steps_bad"
def states : Tree := tree% "unit_steps_ok/c.cert.json"
def ps : List Proof := proofs% "unit_steps_ok/c.cert.json" "2.0"
def bad : Loop V := lasso% "unit_steps_bad/c.cert.json" "2.0"

example : provesTwo toggle ⟨2, 0⟩ states ps = true := kernel_rfl%
example : brokenTwo jump ⟨2, 0⟩ bad = true := kernel_rfl%
example : brokenTwo toggle ⟨2, 0⟩ bad = false := kernel_rfl%

def dropSelf (p : Proof) : Proof :=
  { p with arcs := p.arcs.eraseP (fun a => a.src == a.dst) }

example : provesTwo toggle ⟨2, 0⟩ states (ps.map dropSelf) = false := kernel_rfl%

-- Both readers share the closure. Their evidence belongs to different occurrences.
def sibling : TwoContext := two% "sibling/g.json" "sibling"
def shared : Tree := tree% "sibling/c.cert.json"
def stateProof : Proof := proof% "sibling/c.cert.json" "2.0"
def stepProofs : List Proof := proofs% "sibling/c.cert.json" "2.1"
example : proves sibling.temporal ⟨2, 1⟩ shared stateProof = false := kernel_rfl%
example : provesTwo sibling ⟨2, 0⟩ shared stepProofs = false := kernel_rfl%

def missed : TwoContext := two% "missed/g.json" "missed"
def parked : Loop V := lasso% "missed/c.cert.json" "2.1"
example : brokenT missed.temporal ⟨2, 1⟩ parked = true := kernel_rfl%
example : brokenTwo missed ⟨2, 0⟩ parked = false := kernel_rfl%

def still : TwoContext := two% "stutter/g.json" "stutter"
def counter : Loop V := lasso% "stutter/c.cert.json" "2.1"
example : brokenTwo still ⟨2, 1⟩ counter = true := kernel_rfl%
example : brokenTwo still ⟨2, 0⟩ counter = false := kernel_rfl%
example : brokenTwo still ⟨1, 1⟩ counter = false := kernel_rfl%

def closing : TwoContext := two% "closing/g.json" "closing"
def n (i : Int) : V := .con 0 [.int i]
example : brokenTwo closing ⟨2, 1⟩ ⟨[], n 0, [n 1, n 2]⟩ = true := kernel_rfl%
-- Returning to 1 instead would also decrease, but is no step of this source.
example : brokenTwo closing ⟨2, 1⟩ ⟨[n 0], n 1, [n 2]⟩ = false := kernel_rfl%

end F0.V11.TwoEdges
