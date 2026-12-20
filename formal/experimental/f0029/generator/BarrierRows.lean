import Induction

/- Test data only. The generator and the finite search consume the model
   independently of these expected states. -/
namespace F0029.Barrier
open TypedTLA

def cold := Val.inl (.bool false)
def running := Val.inr (.inl (.bool false))
def waiting := Val.inr (.inr (.inl (.bool false)))
def boot := Val.inl (.bool false)
def gather := Val.inr (.inl (.bool false))
def release := Val.inr (.inr (.bool false))

def row (a b phase : Val) (booted : List Val) :=
  Val.pair (.map [(.atom 0,a),(.atom 1,b)]) (.pair (.set booted) phase)

def both := [Val.atom 0,Val.atom 1]
def start := row cold cold boot []
def first := row running cold boot [.atom 0]
def second := row cold running boot [.atom 1]
def ready := row running running boot both
def started := row running running gather both
def arrived := row waiting running gather both
def early := row waiting running release both

end F0029.Barrier
