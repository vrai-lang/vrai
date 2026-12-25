import RustSearch
import RustSearchQuotation
import Lean.Util.CollectAxioms

namespace F0029.RustSearch
/-- Quote one private input. Evaluation proposes the result. The
    consumer must still prove it on the same quoted packet. -/
elab "rustCapture%" : term => quoteCapture inspect

-- Expand to the original statement head, including in the statement audit.
scoped notation "packetContract%" => Established

def matchesResult (p : Packet) (r : Result) : Bool :=
  match inspect p with
  | .ok actual => decide (actual = r)
  | .error _ => false

theorem matchesResult_sound {p : Packet} {r : Result} (h : matchesResult p r = true) :
    Established p r := by
  unfold matchesResult at h
  cases e : inspect p with
  | error msg => rw [e] at h; cases h
  | ok actual =>
    rw [e] at h
    have equal : actual = r := of_decide_eq_true h
    exact equal ▸ inspect_sound e

#print axioms Links.translated
#print axioms validate
#print axioms matchesResult_sound

run_cmd do
  for decl in [``replay_ok, ``Links.translated, ``validate, ``check, ``refuse_mismatch,
      ``refuse_disagreement, ``verify_sound, ``matchesResult_sound] do
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "unapproved dependency in {decl}"

end F0029.RustSearch
