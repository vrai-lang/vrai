import SemSystem

/- Gate F0 scratch. No certificate format or search premise. -/
namespace F0
open SourceSem

theorem safe {g : Surface.Graph} {model : String} {ctx : Ctx} {starts : List Val}
    (loaded : load g model = .ready ctx starts)
    (I : Val → Prop)
    (initial : ∀ v ∈ starts, I v)
    (preserve : ∀ v, I v → ∀ w, Follows ctx v w → I w)
    (clean : ∀ v, I v → diagnose ctx v = .ok none) :
    Safe g model := by
  unfold Safe
  rw [loaded]
  intro v reached
  apply clean
  induction reached with
  | start h => exact initial _ h
  | step _ edge ih => exact preserve _ ih _ edge

#print axioms safe
end F0
