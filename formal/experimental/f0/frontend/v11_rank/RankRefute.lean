import V11Ranking
import V11Cert

/-!
# Rankings that prove nothing

For the controls. `lacks` takes a path from a start and says which obligation fails at its end. If one does, no
certificate and no other proof can give `LiveK` for that ranking (`not_live`). `not_live_unread` says the same of a ranking that
the reader refuses.

A failed obligation does not refute the property, which may hold for another reason or by another ranking.
-/

namespace F0.V11
open Surface SourceSem
open F0.Canonical (Coverage)

/-- An obligation of `Ranked.Owes`, by its name there. -/
inductive Kind where
  | answers | runs | natural | node | edge | stay | sub | agree
  deriving DecidableEq, Repr

def yes : Res Bool → Bool
  | .ok b => b
  | _ => false

theorem yes_iff {r : Res Bool} : yes r = true ↔ r = .ok true := by
  cases r <;> simp [yes]

section
variable (r : Ranked) (c : Context)

def waits (v : V) : Bool := yes (r.says r.from_ v) && match r.says r.to_ v with | .ok b => !b | _ => false

def moves (v : V) : List V := match r.after c v with | .ok ws => ws.filter (!v.same ·) | _ => []

def goes (v w : V) : Bool := mem w (c.base.edges v) && yes (c.lets (some v) w)

/-- The obligation fails at `v`, or on the step from `v` to `w`. -/
def lacks (v w : V) : Kind → Bool
  | .answers => match r.says r.from_ v, r.says r.to_ v with | .ok _, .ok _ => false | _, _ => true
  | .runs => match r.after c v with | .ok _ => false | _ => true
  | .natural => waits r v && match r.rankAt v with | .ok z => decide (z < 0) | _ => true
  | .node => waits r v && (moves r c v).all fun w => !yes (c.lets (some v) w)
  | .edge => goes c v w && (waits r v && waits r w) && match r.rankAt v, r.rankAt w with
      | .ok x, .ok y => decide (x < y) || (mem w (moves r c v) && decide (x ≤ y))
      | _, _ => true
  | .stay => goes c v w && yes (r.says r.from_ v) && !yes (r.says r.from_ w) && !yes (r.says r.to_ w)
  | .sub => mem w (moves r c v) && !mem w (c.base.edges v)
  | .agree => mem w (moves r c v) && (moves r c v).all fun w => !yes (c.lets (some v) w)

/-- Follow the steps of the constrained system. -/
def along (v : V) : List V → Option V
  | [] => some v
  | w :: ws => if goes c v w then along w ws else none

def begins (v : V) : Bool := mem v c.base.starts && yes (c.lets none v)
end

section
variable {r : Ranked} {c : Context}

theorem waits_iff {v} : waits r v = true ↔ r.Waits v := by
  unfold waits Ranked.Waits
  rw [Bool.and_eq_true, yes_iff]
  cases r.says r.to_ v with
  | ok b => cases b <;> simp
  | _ => simp

theorem goes_iff {v w} : goes c v w = true ↔ c.Goes v w := by
  simp only [goes, Bool.and_eq_true, mem_iff, yes_iff, Context.Goes]

theorem moves_iff {v w} : w ∈ moves r c v ↔ r.Moves c v w := by
  unfold moves Ranked.Moves
  cases r.after c v with
  | ok ws =>
    simp only [List.mem_filter, Bool.not_eq_true', Res.ok.injEq, exists_eq_left', and_comm (b := w ∈ ws)]
    refine and_congr_right fun _ => ?_
    rw [← Bool.not_eq_true, same_iff]
  | _ => simp

theorem along_within {ws} : ∀ {v u}, c.Within v → along c v ws = some u → c.Within u := by
  induction ws with
  | nil => intro v u i h; cases h; exact i
  | cons w ws ih =>
    intro v u i h
    unfold along at h
    split at h
    · rename_i g
      have g := goes_iff.mp g
      exact ih (.step i g.1 g.2) h
    · cases h

theorem stuck {v} (h : ((moves r c v).all fun w => !yes (c.lets (some v) w)) = true) : ¬ r.Enabled c v := by
  rintro ⟨w, move, lets⟩
  have := List.all_eq_true.mp h w (moves_iff.mpr move)
  simp [yes_iff.mpr lets] at this

/-- An obligation that fails at a reachable state is one that the ranking owes and does not have. -/
theorem lacks_sound {k v w} (i : c.Within v) (h : lacks r c v w k = true) : ¬ r.Owes c := by
  intro o
  cases k with
  | answers =>
    obtain ⟨p, q, ep, eq⟩ := o.answers v i
    simp [lacks, ep, eq] at h
  | runs =>
    obtain ⟨ws, e⟩ := o.runs v i
    simp [lacks, e] at h
  | natural =>
    simp only [lacks, Bool.and_eq_true] at h
    obtain ⟨z, e, pos⟩ := o.natural v i (waits_iff.mp h.1)
    simp only [e, decide_eq_true_eq] at h
    omega
  | node =>
    simp only [lacks, Bool.and_eq_true] at h
    exact stuck h.2 (o.node v i (waits_iff.mp h.1))
  | edge =>
    simp only [lacks, Bool.and_eq_true] at h
    obtain ⟨⟨g, a, b⟩, h⟩ := h
    have g := goes_iff.mp g
    obtain ⟨x, y, ex, ey, le, lt⟩ := o.edge v w i g (waits_iff.mp a) (waits_iff.mp b)
    simp only [ex, ey, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_iff] at h
    rcases h with h | ⟨m, h⟩
    · omega
    · have := lt ⟨moves_iff.mp m, g.2⟩
      omega
  | stay =>
    simp only [lacks, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨g, p⟩, a⟩, b⟩ := h
    rcases o.stay v w i (goes_iff.mp g) (yes_iff.mp p) with e | e
    · rw [yes_iff.mpr e] at a; cases a
    · rw [yes_iff.mpr e] at b; cases b
  | sub =>
    simp only [lacks, Bool.and_eq_true, Bool.not_eq_true', mem_iff] at h
    have := mem_iff.mpr (o.sub v w i (moves_iff.mp h.1))
    rw [this] at h
    cases h.2
  | agree =>
    simp only [lacks, Bool.and_eq_true, mem_iff] at h
    exact stuck h.2 (o.agree v i ⟨w, moves_iff.mp h.1⟩)
end

/-- **No proof.** The path starts in the model, and an obligation fails at its end. -/
theorem not_live {g m k scope c rs r s path v w kind} (load : readC g m = .ok c)
    (read : rankedOf g m k = .ok (rs, r)) (first : begins c s = true) (walk : along c s path = some v)
    (fails : lacks r c v w kind = true) : ¬ LiveK g m k scope := by
  rintro ⟨c', _, _, bound, read', _, holds⟩
  cases Except.ok.inj (bound.1.symm.trans load)
  cases Except.ok.inj (read'.symm.trans read)
  simp only [begins, Bool.and_eq_true, mem_iff, yes_iff] at first
  exact lacks_sound (along_within (.start first.1 first.2) walk) fails holds.owes

/-- Nor of a ranking that the reader refuses. -/
theorem not_live_unread {g m k scope e} (h : rankedOf g m k = .error e) : ¬ LiveK g m k scope := by
  rintro ⟨_, _, _, _, read, _⟩
  cases h.symm.trans read

open Lean in
/-- The model with its starts, for a proof file. -/
elab "loaded% " path:str model:str : term => do
  match readC (← graphFile path.getString) model.getString with
  | .ok c => pure (toExpr c)
  | .error _ => throwError "the model does not load"

end F0.V11
