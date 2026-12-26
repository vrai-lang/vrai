import RecoveryTask
import ProgressSchedule

namespace F0.V11.Progress.Suffix
open F0.V11.Sym

variable {c : Context} {h : Hint} {f r : Fairness} {j : JudgedT}

def Service (c : Context) (h : Hint) (f : Fairness) (k : Clause) : Prop :=
  ∃ t u, Done (serveTask (Filter.raw c) (Filter.bare h) f k) t ∧
    Done (Filter.permitTask c (constrained c h) f k) u

inductive Plan (c : Context) (h : Hint) (f : Fairness) : Prop where
  | direct (checks : ∀ k ∈ f.clauses, Service c h f k)
  | detours (q : Prog) (weak : f.clauses.all (!·.strong) = true)
      (checks : ∀ k ∈ f.clauses, Recovery.Service c h f q k)

theorem Plan.runs {vs} (plan : Plan c h f) (cov : Filter.Covered c vs h) (states : c.steps = []) :
    (∀ x, (Loads.startAt c vs).Within x → Filter.Continues (Loads.startAt c vs) f x) ∧
    ∀ k ∈ f.clauses, Filter.Runs c vs f k := by
  cases plan with
  | direct service =>
    have each : ∀ k ∈ f.clauses, Filter.Service (Loads.startAt c vs) { f with clauses := [k] } k ∧
        Filter.Runs c vs f k := by
      intro k m
      obtain ⟨_, _, member, admit⟩ := service k m
      exact Filter.serviceWith (f := { f with clauses := [k] }) cov rfl states
        (constrained_hint c h) (constrained_inside cov) member admit
    refine ⟨fun _ reach => ?_, fun k m => (each k m).2⟩
    exact servesOn (Loads.startAt c vs).Goes (f := f) (fun x w k m => (each k m).1.runs x w)
      (fun x w k m y take => ((each k m).1.allowed x w y take).1)
      (fun _ w _ edge => .step w edge.1 edge.2) reach
  | detours q weak checks =>
    obtain ⟨serve, runs⟩ := Recovery.schedule cov states checks
    simp only [List.all_eq_true, Bool.not_eq_true'] at weak
    exact ⟨fun _ reach => Recovery.continues weak serve reach, runs⟩

theorem proved {g m scope init} {frames cert pick subs s}
    (around : Loads.AroundC g m c init) (same : c.base.scope = scope)
    (starts : startCheck c h init frames cert pick subs = true) (body : stepCheck c h s = true)
    (asked : read g m = some (f, r, j)) (states : c.steps = [])
    (plan : Plan c h f)
    (total : ∀ k ∈ r.clauses, ∃ t, Done (definedTask c (Filter.bare h) r k) t)
    {a b : Clause} (ma : a ∈ r.clauses) (mb : b ∈ r.clauses)
    {d e t} {i : Nat} (formula : j.form = .always (.eventually (.atom i)))
    (apart : Done (separateTask c (Filter.bare h) r a b) d)
    (atoms : Done (answerTask c (Filter.bare h) j) e)
    (go : Done (readyTask c (retained h) f j i) t) : Claim g m scope := by
  obtain ⟨vs, ran, _, bound, safe, inv⟩ := Sym.covers h around same starts body
  obtain ⟨_, ran', _, _, v, mem, ok⟩ := init_sound starts
  cases ran.symm.trans ran'
  have cov : Filter.Covered c vs h := ⟨inv, fun x reach => by
    obtain ⟨_, look, _⟩ := step_sound body (lets_starts.symm.trans (within_lets reach)) (inv x reach)
    exact ⟨_, look⟩⟩
  obtain ⟨continues, each⟩ := plan.runs cov states
  have runs : ∀ k ∈ r.clauses, Filter.Runs c vs r k := fun k m => defined cov (total k m).choose_spec
  refine ⟨_, _, _, _, bound, safe, asked, ⟨v, mem_compact.mpr mem, lets_starts.trans ok⟩, ?_, ?_⟩
  · intro x reach
    refine ⟨continues x reach, ?_, ?_, ?_⟩
    · intro k m
      obtain ⟨_, ran⟩ := each k m _ reach
      exact ⟨_, changes_of ran⟩
    · intro k m
      obtain ⟨ws, ran⟩ := runs k m _ reach
      exact ⟨_, changes_of ran⟩
    · obtain ⟨ρ, rfl, valid⟩ := cov.valid j.table reach
      obtain ⟨us, ran, all⟩ := done_sound atoms
        (oneGoal_sound (P := fun x => ∀ i ∈ j.form.atoms, ∃ b, j.truth i x = .ok b) (answered_sound rfl)) valid
      have one : run c.base.prog budget [h.shape.inst ρ] (.ret (.var 0)) = .done [h.shape.inst ρ] false := rfl
      cases one.symm.trans ran
      exact all _ List.mem_cons_self
  · intro σ run fair only
    have disjoint := separate cov runs ma mb apart
    have enabled := ready cov each go
    rw [JudgedT.Sat, formula]
    exact fun n _ => recurrent disjoint enabled run fair only n

end F0.V11.Progress.Suffix
