import CanonicalQuote

namespace F0.Canonical.Controls
open Surface
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def valid : Graph := inputGraph% "valid.json"
def pending : Coverage :=
  .projected [] [(3, ["cases/abstract_model.spock#main"], ["State","project"])]

theorem positive : Initialized valid "check" pending 1 := initialized (by decide +kernel)

/-- Even a change to an original graph field ignored by execution prevents
a context from being rebound to the other input. -/
theorem crossed {g g' m m' scope scope' c} (h : Bound g m scope c)
    (changed : g ≠ g' ∨ m ≠ m' ∨ scope ≠ scope') : ¬ Bound g' m' scope' c := by
  intro h'
  obtain ⟨hg,hm⟩ := identity h
  obtain ⟨hg',hm'⟩ := identity h'
  exact changed.elim (· (hg.symm.trans hg')) fun bad =>
    bad.elim (· (hm.symm.trans hm')) (· (h.2.symm.trans h'.2))

theorem changedGraph (c) (h : Bound valid "check" pending c) :
    ¬ Bound { valid with models := [] } "check" pending c := by
  apply crossed h
  left
  intro eq
  have ne : valid.models ≠ [] := by decide +kernel
  exact ne (congrArg Graph.models eq)

theorem missingFiles : accepts { valid with files := [] } "check" pending 1 = false := by
  decide +kernel

def single : Graph := inputGraph% "generic_pipeline.json"
theorem missingModel : accepts {single with models := []} "calibrated_batch" .full 1 =
    false := by decide +kernel
theorem missingEntry : accepts {single with entry := "other.spock"} "calibrated_batch" .full 1 =
    false := by decide +kernel

def gap (g : Graph) : String :=
  match read g "check" with
  | .error (.gap (.frame why)) | .error (.gap (.construct why _)) => why
  | _ => "unexpected"

theorem bounds :
    gap (inputGraph% "outside.json") = "field range" ∧
    gap (inputGraph% "overflow.json") = "bound arithmetic" ∧
    gap (inputGraph% "empty.json") = "empty range" ∧
    gap (inputGraph% "divisionProduct.json") = "binder budget" := by decide +kernel

end F0.Canonical.Controls
