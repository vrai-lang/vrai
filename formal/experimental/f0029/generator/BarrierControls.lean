import ParametricBase

/- Development controls on the emitted base and the anchor interpreter.
   No proof phase imports these examples. -/
namespace F0029.Induction.Run.Barrier
open Machine TypedTLA Pipeline Pipeline.SymEval Parametric
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

def cold := Val.inl (.bool false)
def running := Val.inr (.inl (.bool false))
def waiting := Val.inr (.inr (.inl (.bool false)))
def boot := Val.inl (.bool false)
def gather := Val.inr (.inl (.bool false))
def invalid := Val.inl (.bool true)

def row (a b phase : Val) (booted : List Val) :=
  Record.state encode [(.atom 0,a),(.atom 1,b)] (booted,phase)

def both := [Val.atom 0,Val.atom 1]
def start := row cold cold boot []
def first := row running cold boot [.atom 0]
def second := row cold running boot [.atom 1]
def ready := row running running boot both

-- Either peer can boot first. The only next move then belongs to the other
-- peer, so a fixed actor cannot establish progress on both reachable rows.
theorem changingActor :
    target.source.initial = ([start],false) ∧
    target.source.successors start = ([first,second],false) ∧
    target.source.successors first = ([ready],false) ∧
    target.source.successors second = ([ready],false) := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

-- The supplied observations alone admit a malformed phase or seat.
-- Neither may be hidden by picking a different symbolic table witness.
def spurious (v : Val) :=
  observed target v = true ∧ target.source.successors v = ([],false) ∧
  ¬ Record.rep 2 encode wellFormed v

theorem invalidPhase : spurious (row running running invalid both) := by
  refine ⟨by kernel_rfl,by kernel_rfl,?_⟩
  rintro ⟨m,f,⟨xs,p⟩,eq,_,wf⟩
  simp [row,Record.state,encode] at eq
  obtain ⟨_,_,rfl⟩ := eq
  simp [wellFormed,invalid] at wf

theorem invalidSeat : spurious (row waiting invalid gather both) := by
  refine ⟨by kernel_rfl,by kernel_rfl,?_⟩
  rintro ⟨m,f,x,eq,t,wf⟩
  simp [row,Record.state] at eq
  obtain ⟨rfl,_⟩ := eq
  have seat := t.read 1
  have bad : f 1 = invalid := Option.some.inj (seat.symm.trans (by kernel_rfl))
  have bound := wf.1 1
  simp [bad,invalid] at bound

-- Keeping the first seat but dropping the second still returns a boot
-- result for the first actor. That success cannot justify fault freedom.
def missing := Record.state encode [(.atom 0,cold)] ([],boot)
theorem actorFault :
    can (target.source.successors missing) ∧
    ¬ AllResults (fun _ => True) (target.source.successors missing) := by
  have exactRun : target.source.successors missing =
      ([Record.state encode [(.atom 0,running)] ([.atom 0],boot)],true) := by kernel_rfl
  simp [exactRun,can,AllResults]

#print axioms changingActor
#print axioms invalidPhase
#print axioms invalidSeat
#print axioms actorFault
run_cmd audit ``changingActor
run_cmd audit ``invalidPhase
run_cmd audit ``invalidSeat
run_cmd audit ``actorFault
end F0029.Induction.Run.Barrier
