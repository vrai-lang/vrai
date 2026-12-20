import FamilySafetyTransfer
import Pipeline.Surface.Tr.Reading
import FiniteVerdict
import Induction

/- A production translation and the observations needed to consume a fixed
certificate. Keep the graph and selector together when moving between readers. -/
namespace F0029.Instance
open Machine Pipeline Pipeline.Surface Pipeline.Surface.Tr TypedTLA
set_option Elab.async false

abbrev Request := _root_.Surface.Graph × String

structure Linked (q : Request) (out : TFull) : Prop where
  accepted : Tr.accept q.1 q.2 = .ok out
  agreement : ∀ c : Checked q.1 q.2, Family.OutcomesAgree out.meaning.model c.source

variable {g : _root_.Surface.Graph} {name : String} {c : Checked g name} {M : Model}

private theorem all_eval {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    xs.all (fun x => p (f x)) = (xs.map f).all p := by
  simp [List.all_map,Function.comp_def]

/-- The original tree, including its shape and order, has exactly the
same verdict under both evaluators. This also applies to corrupt trees. -/
theorem sameTree (a : Family.OutcomesAgree M c.source) (t : VTree) :
    checkTree M t = checkTree c.model t := by
  have localEq : checkAt M t = checkAt c.model t := by
    funext v
    simp only [checkAt, a.successors, c.successors, a.policy,
      all_eval _ (M.ev (Model.env v)) isTrue,
      all_eval _ (c.model.ev (Model.env v)) isTrue,a.observations,c.observations]
    rfl
  rw [checkTree,checkTree,localEq]
  simp only [Pipeline.checkGlobal,a.initial,c.initial,
    all_eval _ (M.ev (fun _ => none)) isTrue,
    all_eval _ (c.model.ev (fun _ => none)) isTrue,a.assumptions,c.assumptions]

variable {q : Request} {out : TFull} (link : Linked q out) {checked : Checked q.1 q.2}
include link

theorem Linked.closure {t : VTree} (proof : Finite.Certified checked (.closure t)) :
    checkTree out.meaning.model t = true ∧ ElabSafe (Tr.Frontend.tr q.1) q.2 := by
  have a := link.agreement checked
  have ok := (sameTree a t).trans proof.result.1
  exact ⟨ok,out.meaning,tr_meaning_of_accept link.accepted,a.plain,checkTree_sound _ _ ok⟩

theorem Linked.inductiveSafe (proof : Induction.Result checked) :
    ElabSafe (Tr.Frontend.tr q.1) q.2 :=
  Family.frontend_safe (tr_meaning_of_accept link.accepted) (link.agreement checked) proof.source

#print axioms sameTree
run_cmd Induction.audit ``sameTree
#print axioms Linked.closure
run_cmd Induction.audit ``Linked.closure
#print axioms Linked.inductiveSafe
run_cmd Induction.audit ``Linked.inductiveSafe
end F0029.Instance
