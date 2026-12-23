import FiniteCheck
import ExpandedSystem

namespace Frontend.Expanded
open SourceSem Surface Finite

def policy := "expanded-match-table/1"

structure Selection where
  plan : F0.Loading.Plan
  ctx : Ctx
  starts : List Val

def select (g : Graph) (m : String) : Except String Selection := do
  let (p,.ready c (v::vs)) ← F0.Loading.read g m | throw "initialization"
  let some ctx := ExpandedMatch.lower c | throw "match admission"
  return ⟨p,ctx,v::vs⟩

def omitted (p : F0.Loading.Plan) : List (String × Nat) :=
  let settings := p.view.metadata.excluded.map fun
    | (.set k .., i) => (k.text,i)
    | (_, i) => ("?",i)
  settings ++ p.pending.map (fun r => ("refines", r.position))

def check (s : Selection) (w : Witness) : Bool :=
  w.policy == policy && w.omitted == omitted s.plan &&
  match w.states,w.failure with
  | vs,none =>
    s.starts.all (fun x => decide (x ∈ vs)) &&
    vs.all (fun x => (successors s.ctx x).all (fun y => decide (y ∈ vs)) &&
      decide (ExpandedSystem.diagnose s.ctx x = .ok none))
  | v::vs,some f =>
    traceB s.ctx s.starts (v::vs) &&
      vs.all (fun x => decide (ExpandedSystem.diagnose s.ctx x = .ok none)) &&
      decide (ExpandedSystem.diagnose s.ctx v = .ok (some f))
  | [],some _ => false

def Outcome (s : Selection) (w : Witness) : Prop :=
  w.policy = policy ∧ w.omitted = omitted s.plan ∧
  match w.states,w.failure with
  | _,none => ∀ v, Reachable s.ctx s.starts v → ExpandedSystem.diagnose s.ctx v = .ok none
  | v::vs,some f =>
    IsTrace s.ctx s.starts (v::vs) ∧ (∀ x ∈ vs, ExpandedSystem.diagnose s.ctx x = .ok none) ∧
      ExpandedSystem.diagnose s.ctx v = .ok (some f)
  | [],some _ => False

theorem sound {s w} (h : check s w = true) : Outcome s w := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  have ok := h.2
  split at ok <;> try contradiction
  · simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    intro v hv
    exact (ok.2 v (reachable_mem ok.1 (fun x hx y hy => (ok.2 x hx).1 y hy) hv)).2
  · simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact ⟨traceB_sound ok.1.1,ok.1.2,ok.2⟩

def rejects (s : Selection) (w : Witness) : Bool :=
  !check s {w with policy := Finite.policy} &&
  match w.failure with
  | none => !check s {w with states := w.states.take (if w.states.length > 1 then 1 else 0)}
  | some f => !check s {w with states := w.states.dropLast} &&
      !check s {w with failure := some (if f == .predicateFalse 0 then .predicateFalse 1 else .predicateFalse 0)}

def verify (g : Graph) (m : String) (w : Witness) : Bool :=
  match select g m with
  | .ok s => check s w
  | _ => false

def Result (g : Graph) (m : String) (w : Witness) : Prop :=
  ∃ s, select g m = .ok s ∧ Outcome s w

theorem verified {g m w} (h : verify g m w = true) : Result g m w := by
  unfold verify at h
  split at h <;> try contradiction
  exact ⟨_,by assumption,sound h⟩

def controls (g : Graph) (m : String) (w : Witness) : Bool :=
  match select g m with
  | .ok s => rejects s w
  | _ => false

end Frontend.Expanded
