import B0Bounds

/-! B0 admission is total on syntax, including inputs the ordinary checker
    rejects. Ordinary acceptance is a separate premise of translation. -/
namespace F0029.B0
open Surface Rules

def Eligible (l : Limits) (g : Graph) (m : String) : Prop :=
  ∃ q, SpecB0 g m q ∧ Within l q

def admission (l : Limits) (g : Graph) (m : String) : Rules Reading := do
  let q ← source g m
  enforce l (costs q)
  return q

def FirstExclusion (l : Limits) (g : Graph) (m : String) (r : Reason) : Prop :=
  Scope.FirstRefusal (admission l g m).catalog r

def classify (l : Limits) (g : Graph) (m : String) : Result Reading :=
  (admission l g m).run

theorem classify_ok : classify l g m = .ok q ↔ SpecB0 g m q ∧ Within l q := by
  unfold classify admission Within
  rw [ok_iff, bind_iff]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨⟨⟩,hw,h⟩ := bind_iff.mp h
    change Yields (.done p) q at h
    cases h
    exact ⟨source_iff.mp hp,enforce_iff.mp hw⟩
  · rintro ⟨hs,hw⟩
    exact ⟨q,source_iff.mpr hs,bind_iff.mpr ⟨(),enforce_iff.mpr hw,.done⟩⟩

theorem classify_excluded : classify l g m = .excluded r ↔ FirstExclusion l g m r :=
  Rules.excluded_iff

theorem disjoint (eligible : Eligible l g m) (first : FirstExclusion l g m r) : False := by
  obtain ⟨q,hq⟩ := eligible
  have h := classify_excluded.mpr first
  rw [classify_ok.mpr hq] at h
  contradiction

/-- Existence and uniqueness alone do not specify executable behavior.
    The same reason, with its original site, must be returned. -/
theorem exclusion (outside : ¬ Eligible l g m) :
    ∃ r, FirstExclusion l g m r ∧ (∀ r', FirstExclusion l g m r' → r' = r) ∧
      classify l g m = .excluded r := by
  cases h : classify l g m with
  | ok q => exact False.elim (outside ⟨q,classify_ok.mp h⟩)
  | excluded r =>
    have first := classify_excluded.mp h
    exact ⟨r,first,fun _ other => Scope.FirstRefusal.unique _ other first,rfl⟩

theorem reading_unique (a : SpecB0 g m p) (b : SpecB0 g m q) : p = q :=
  Result.ok.inj ((ok_iff.mpr (source_iff.mpr a)).symm.trans
    (ok_iff.mpr (source_iff.mpr b)))

theorem classify_independent (l : Limits) (g : Graph) (m : String)
    (outcomes : List (String × Option String)) :
    classify l {g with lowered := outcomes} m = classify l g m := rfl

end F0029.B0
