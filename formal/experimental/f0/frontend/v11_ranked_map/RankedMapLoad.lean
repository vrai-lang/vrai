import RankedMap
import SymRefine

/-!
# Read the spec clauses independently of the model's starts

The symbolic start check proves that the model reader returns a context.
Its initial states can be numerous. Prove the clause reading for *every*
step table, then instantiate it with the one from the actual load.
-/

namespace F0.V11.Sym.RankedMap

def withSteps (a : FairContext) (s : StepContext) : FairContext :=
  { a with base := { a.base with steps := s } }

structure Reading (g : Surface.Graph) (m : String) (a : FairContext) : Prop where
  free : StepFree g m
  placed : AroundR g m .finite a.base.standings a.base.refined
  clauses : ∀ s, WithinRank.readFrom g m { a.base with steps := s } = some (withSteps a s)

/-- Recover the same reading as the finite loader, including the actual
starts and the actual step context. No property of a placeholder is used. -/
theorem Reading.load {g m a scope} (h : Reading g m a) {c : Context} (b : BoundC g m scope c) :
    WithinRank.read g m = some (withSteps a ⟨c, c.base, none, []⟩) := by
  have steps : BoundS g m scope ⟨c, c.base, none, []⟩ := ⟨readS_free h.free b.1, b.2⟩
  unfold WithinRank.read
  rw [(boundR steps h.placed).1]
  exact h.clauses _

/-- Candidate for the writer and the quotation. Its base is never trusted.
The conclusion of `Reading.load` replaces the entire step table. -/
def candidate (g : Surface.Graph) (m : String) : Option FairContext := do
  let (standing, selected) ← placings g m .finite
  let c ← (Loads.readCR (fun _ _ => .done [.bool false] false) g m).toOption
  let stub := { c with base := { c.base with starts := [] } }
  WithinRank.readFrom g m ⟨⟨stub, stub.base, none, []⟩, standing, selected⟩

end F0.V11.Sym.RankedMap
