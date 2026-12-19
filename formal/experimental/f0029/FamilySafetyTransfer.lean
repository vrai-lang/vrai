import FamilyReaders
import Pipeline.Surface.Verify

namespace F0029.Family
open Machine TypedTLA Pipeline

variable {g : _root_.Surface.Graph} {name : String}

/-- Exact observations on a plain production model, including all
faults, ordered occurrences and duplicate candidates. -/
structure OutcomesAgree (M : Model) (src : Source g name) : Prop where
  plain : M.plain = true
  assumptions : M.assumes.map (M.ev (fun _ => none)) = src.assumptions
  initial : M.evA (fun _ => none) M.init = src.initial
  successors : ∀ v, M.evA (Model.env v) M.next = src.successors v
  observations : ∀ v, M.invs.map (M.ev (Model.env v)) = src.observations v
  policy : M.deadlock = src.frame.header.deadlock

theorem OutcomesAgree.safe_iff {M : Model} {src : Source g name} (a : OutcomesAgree M src) :
    Safe M ↔ src.safe := by
  have starts : M.Init = src.starts := by
    funext v
    rw [Model.Init,Source.starts,a.initial]
  have follows : M.Next = src.follows := by
    funext v w
    rw [Model.Next,Source.follows,a.successors]
  have holds (v : Val) : M.Holds v ↔ ∀ r ∈ src.observations v, r = .ok (.bool true) := by
    simp [← a.observations v,Model.Holds]
  simp [Safe,Model.Global,Model.Local,Model.NotDead,Source.safe,← a.assumptions,a.policy,
    a.initial,a.successors,starts,follows,holds,and_assoc]

theorem frontend_safe {fe : Surface.Frontend} {r : Surface.Meaning} {src : Source g name}
    (ok : fe.meaning name = .ok r) (a : OutcomesAgree r.model src) (safe : src.safe) :
    Surface.ElabSafe fe name :=
  ⟨r,ok,a.plain,a.safe_iff.mpr safe⟩

#print axioms frontend_safe
run_cmd Induction.audit ``frontend_safe
end F0029.Family
