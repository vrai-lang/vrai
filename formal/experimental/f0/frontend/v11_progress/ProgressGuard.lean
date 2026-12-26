import ProgressSym

/-!
# Conditional invariants that accompany a progress request

For `p ==> always q`, a second invariant need only cover the starts where `p` holds.
Check the exception at the start, then close the second invariant under every step
without asking for `p` again. No exception is allowed on a successor.
-/

namespace F0.V11.Progress
open F0.V11.Sym

inductive Admission where
  | except (t : Total)
  | inside (t : Landing)

section
variable (c : Context) (h : Hint) (i : Nat) (j : JudgedT) (d : Duty) (fs : List Frame)

def localHint (cube : Cube) : Hint := { h with cube, steps := j.table }

def admitsStart (s : Sv) (x : Ctx) : Admission → Bool
  | .except t => enters (tables c.base.prog h) d none s x (.vacuous t)
  | .inside t => Sym.lands c h fs x s t

def guardedStart : Task Admission :=
  let T := tables c.base.prog h
  ⟨T, nothing, budget, [], .call i [], oneGoal T (admitsStart c h d fs)⟩

def guardedStep : Task Land :=
  ⟨tables c.base.prog h, source c h, budget, [h.shape], .call c.base.next [.var 0], Sym.lands c h fs⟩

def throughout : Duty := { d with every := true, given := none, later := false, persistent := false }
end

section
variable {c : Context} {h : Hint} {i : Nat} {f : Fairness} {j : JudgedT} {d : Duty} {fs : List Frame}

private theorem remains (free : c.constraints = []) (frames : Framed (tables c.base.prog h) h fs) :
    GoalSound (tables c.base.prog h) (Sym.lands c h fs) (Inside c h) := by
  intro x s t ρ valid ok
  have flat : ∀ v, c.lets none v = c.base.admits c.filters v := by
    obtain ⟨p, ks⟩ := c
    cases free
    intro v
    rfl
  rcases Sym.lands_sound flat frames x s t ρ valid ok with ⟨_, inv⟩ | ⟨bad, _⟩
  · exact inv
  · cases (free_lets free).symm.trans bad

/-- The cube is a proposal. In particular no assumption about its relationship to
the global invariant is needed. The three checks establish exactly what is used. -/
theorem persistent_of (a : Hint) (local_ : hinted c a = true) (atoms : a.steps = j.table)
    (frames : Framed (tables c.base.prog a) a fs) (first : d.every = false) (now : d.later = false)
    {t u w} (start : Done (guardedStart c a i d fs) t) (step : Done (guardedStep c a fs) u)
    (goal : Done (entryTask c a i j (throughout d) none) w) : DutyCheck c h i f j d := by
  have free : c.constraints = [] := by
    simp only [hinted, Bool.and_eq_true] at local_
    exact List.isEmpty_iff.mp local_.1
  refine .kept first now (Inside c a) ?_ ?_ ?_
  · intro raw ran v m given
    have sound : GoalSound (tables c.base.prog a) (guardedStart c a i d fs).goal
        (fun s => d.Given j s → Inside c a s) := by
      intro x s t ρ valid ok p
      refine case_sound (T := tables c.base.prog a) (f := admitsStart c a d fs s)
        (fun y k v e => ?_) valid ok
      cases k with
      | inside l => exact remains free frames y s l ρ v e
      | except l =>
        simp only [admitsStart, enters] at e
        split at e
        · rename_i r eq
          have tab : tables c.base.prog a .steps = j.table := atoms
          have := (core_means (j := j) (Nat.le_refl _) rfl (tab ▸ tells_sound (env := [s]) v e)).mp (p r eq)
          cases this
        · cases e
    obtain ⟨ws, got, all⟩ := done_sound start sound (nothing_valid (ρ := fun _ => .bool false))
    change run c.base.prog budget [] (.call i []) = _ at got ran
    cases ran.symm.trans got
    exact all v m given
  · intro steps v inv held w edge
    obtain ⟨ρ, rfl, valid⟩ := inside_valid (m := c.base.prog) (s := a.steps) local_ held
    obtain ⟨ws, ran, all⟩ := done_sound step (remains free frames) valid
    exact all w ((steps_of steps inv ran).mp edge)
  · intro v held
    have reached : Entered j a.q (throughout d) none v :=
      one_sound local_ held (enters_sound rfl rfl) goal
    rcases reached (by rintro _ ⟨⟩) with yes | ⟨_, no, _⟩
    · exact yes
    · cases no
end

end F0.V11.Progress
