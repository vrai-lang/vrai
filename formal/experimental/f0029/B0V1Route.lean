import B0Admission

/-! The same decision governs preflight and the recording proof for a
    grammar exclusion. Resource failures have no provider. -/
namespace F0029.B0.V1

def recording := "vrai.recording/1"

inductive Provider where
  | source
  | recording
  deriving DecidableEq, Repr

def route (g : Surface.Graph) (m : String) : Except String Provider :=
  match classify installed g m with
  | .ok _ => .ok .source
  | .excluded r =>
    match r.cause with
    | .limit .. => .error s!"B0 budget exhausted: {repr r}"
    | _ => .ok .recording

theorem selectsSource (ok : Eligible installed g m) : route g m = .ok .source := by
  obtain ⟨q,h⟩ := ok
  unfold route
  rw [classify_ok.mpr h]

theorem exhausted {r : Reason} (first : FirstExclusion installed g m r)
    (limit : r.cause = .limit k used allowed) :
    route g m = .error s!"B0 budget exhausted: {repr r}" := by
  simp only [route,classify_excluded.mpr first,limit]

end F0029.B0.V1
