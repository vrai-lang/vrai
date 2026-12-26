import ChoiceCheck

/-! An edge may leave the symbolic record shape if the target has been
checked too and cannot change again. A terminal declaration alone does not
justify stopping. -/
namespace F0.V11.Boundary
open Sym BranchInduct BranchRegion

def both (a b : Sx Bool) : Sx Bool :=
  a.bind fun pass => if pass then b else .ok false

theorem both_ok {a b} (ok : both a b = .ok true) : a = .ok true ∧ b = .ok true := by
  cases a with
  | ok pass => cases pass <;> simp_all [both, Sx.bind]
  | _ => cases ok

def atoms (js : List JudgedW) (s : Sv) (c : Cube) : Sx Bool :=
  allS (fun j => allS (fun i => LocalChoices.testAtom j s i c) j.form.atoms) js

def alive (p : Program) (s : Sv) (c : Cube) (ws : List Sv) : Sx Bool :=
  if !p.deadlock || !ws.isEmpty then .ok true
  else match p.terminal with
    | some i => predicate p.prog i c s
    | none => .ok false

def inBounds (p : Program) (s : Sv) (c : Cube) : Sx Bool :=
  if p.bounded then sWithin p.prog.defs c typeDepth p.state s else .ok true

/-- Check at the source of an edge and pass its targets to the continuation. -/
def visit (p : Program) (js : List JudgedW) (s : Sv) (c : Cube)
    (post : Sv → Sx Bool) : Sx Bool :=
  if !p.invariants.isEmpty then .ok false
  else (action p.prog p.next c s).bind fun ws =>
    both (inBounds p s c) (both (alive p s c ws) (both (atoms js s c) (allS post ws)))

def Clean (p : Program) (js : List JudgedW) (v : V) : Prop :=
  p.diagnostic v = .ok none ∧ ∀ j ∈ js, j.Answers v

theorem visit_sound {p js s c ρ post} (sat : Cube.Sat c ρ)
    (ok : visit p js s c post = .ok true) :
    Clean p js (s.inst ρ) ∧
    ∀ w ∈ p.edges (s.inst ρ), ∃ t : Sv, t.inst ρ = w ∧ post t = .ok true := by
  unfold visit Sx.bind at ok
  split at ok
  · cases ok
  rename_i slots
  have empty : p.invariants = [] := by simpa using slots
  split at ok <;> try contradiction
  rename_i ws act
  obtain ⟨range, other⟩ := both_ok ok
  obtain ⟨live, rest⟩ := both_ok other
  obtain ⟨answers, all⟩ := both_ok rest
  have look : p.look (s.inst ρ) = .ok (insts ρ ws, none) := by
    apply look_ok (p := p) (v := s.inst ρ) (action_sound sat act)
    · apply slots_hold (T := fun _ => p.prog) rfl
      · intro bounded
        have agree := within_agrees (defs := p.prog.defs) (n := typeDepth) (t := p.state) (s := s) sat
        simp only [inBounds, bounded, ite_true] at range
        rw [range] at agree
        exact agree
      · simp [empty]
    · unfold alive at live
      split at live
      · rename_i h
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
        rcases h with off | ne
        · exact .inl off
        · exact .inr (.inl (by cases ws <;> simp [insts] at ne ⊢))
      · split at live
        · rename_i i e
          exact .inr (.inr ⟨i, e, predicate_sound sat live⟩)
        · cases live
  have good : p.diagnostic (s.inst ρ) = .ok none := by simp [Program.diagnostic, look]
  refine ⟨⟨good, ?_⟩, ?_⟩
  · intro j hj i hi
    have h := allS_mem (allS_mem answers j hj) i hi
    simp only [LocalChoices.testAtom, Sx.bind] at h
    split at h <;> try contradiction
    rename_i b eq
    obtain ⟨a, value, _⟩ := isValue_sound sat eq
    exact ⟨a, value⟩
  · intro w m
    obtain ⟨t, mt, eq⟩ := (edges sat good act _).mp m
    exact ⟨t, eq, allS_mem all t mt⟩

def lands (p : Program) (js : List JudgedW) (f : Fam) (c : Cube) (s : Sv) : Sx Bool :=
  if fits f c s then .ok true else visit p js s c fun t => .ok (c.equal s t)

def covers (p : Program) (js : List JudgedW) (f : Fam) : Bool :=
  p.starts.all (fun v => fits f nothing.cube (.val v)) &&
    BranchInduct.check p.prog (fun c => visit p js f.term c (lands p js f c)) deep ⟨f.cube, []⟩

theorem covers_sound {p js f} (ok : covers p js f = true) :
    p.Safe ∧ ∀ j ∈ js, ∀ v, Reached p v → j.Answers v := by
  obtain ⟨starts, check⟩ := (Bool.and_eq_true _ _).mp ok
  let finished := fun v => Clean p js v ∧ ∀ w ∈ p.edges v, w = v
  have each {v} (inside : f.Has v) : Clean p js v ∧ ∀ w ∈ p.edges v, f.Has w ∨ finished w := by
    obtain ⟨ρ, c, rfl, sat, good⟩ := on_shape check inside
    obtain ⟨clean, exits⟩ := visit_sound sat good
    refine ⟨clean, fun w m => ?_⟩
    obtain ⟨s, rfl, h⟩ := exits _ m
    unfold lands at h
    split at h
    · exact .inl (fits_sound sat (by assumption))
    · obtain ⟨valid, stuck⟩ := visit_sound sat h
      refine .inr ⟨valid, fun t edge => ?_⟩
      obtain ⟨u, rfl, eq⟩ := stuck _ edge
      exact (equal_sound sat (Sx.ok.inj eq)).symm
  have all {v} (r : Reached p v) : f.Has v ∨ finished v := by
    induction r with
    | start m =>
      rename_i v
      exact .inl (fits_sound (ρ := fun _ => default) (s := .val v)
        (nothing_valid (T := fun _ => p.prog)).sat (List.all_eq_true.mp starts v m))
    | step _ edge ih =>
      rcases ih with h | h
      · exact (each h).2 _ edge
      · exact .inr ((h.2 _ edge).symm ▸ h)
  have valid {v} (r : Reached p v) : Clean p js v :=
    (all r).elim (fun h => (each h).1) (fun h => h.1)
  exact ⟨fun _ r => (valid r).1, fun j hj _ r => (valid r).2 j hj⟩

end F0.V11.Boundary
