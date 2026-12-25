import LoadingStart
import FiniteSearch

/- A separate diagnostic for the expanded loader. A successful context
   replay does not repair a rejected SemSystemV2 graph load. -/
namespace LoadedFinite
open SourceSem Frontend.Finite Surface

def select (g : Graph) (m : String) : Except String (Ctx × List Val) := do
  let (p,.ready c (x::xs)) ← F0.Loading.read g m | throw "initialization drift"
  let some d := SemSystemV2.lower p.view.graph m | throw "unsupported: match admission"
  if let .ready .. := load d m then throw "unexpected V2 load"
  -- No changes to methods or their environments are justified by this path.
  unless SemSystemV2.unchanged p.view.graph do throw "unsupported: changed methods"
  return (c,x::xs)

def proposeLoaded (g : Graph) (m : String) (fuel : Nat) : Except String (List Val × Option Failure) := do
  let (c,xs) ← select g m
  let tr := (search c fuel xs (xs.map ([·]))).getD []
  if let v :: _ := tr then
    match diagnose c v with
    | .ok (some f) => return (tr,some f)
    | .gap .fuel => throw "limit: evaluator fuel"
    | .gap gap => throw ("unsupported: " ++ describe gap)
    | _ => throw "diagnostic drift"
  let states := (explore c fuel xs xs).eraseDups
  if states.length > fuel then throw "limit: state count"
  unless closedSafe c xs states do throw "limit: incomplete exploration"
  return (states,none)

end LoadedFinite

namespace LoadedFinite
open SourceSem Frontend.Finite Surface

abbrev Candidate := List Val × Option Failure

def check (g : Graph) (m : String) (w : Candidate) : Bool :=
  match select g m with
  | .error _ => false
  | .ok (c,xs) =>
    match w with
    | (vs,none) => closedSafe c xs vs
    | (v::vs,some f) => traceB c xs (v::vs) &&
        vs.all (fun x => decide (diagnose c x = .ok none)) &&
        decide (diagnose c v = .ok (some f))
    | _ => false

def Result (g : Graph) (m : String) (w : Candidate) : Prop :=
  ∃ c xs, select g m = .ok (c,xs) ∧
    match w with
    | (_,none) => ∀ v, Reachable c xs v → diagnose c v = .ok none
    | (v::vs,some f) => IsTrace c xs (v::vs) ∧ (∀ x ∈ vs, diagnose c x = .ok none) ∧
        diagnose c v = .ok (some f)
    | _ => False

theorem sound {g m w} (h : check g m w) : Result g m w := by
  unfold check at h
  split at h <;> try contradiction
  rename_i c xs eq
  refine ⟨c,xs,eq,?_⟩
  split at h <;> try contradiction
  · simp only [closedSafe,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    intro v hv
    exact (h.2 v (reachable_mem h.1 (fun x hx y hy => (h.2 x hx).1 y hy) hv)).2
  · simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    exact ⟨traceB_sound h.1.1,h.1.2,h.2⟩

def rejects (g : Graph) (m : String) (w : Candidate) : Bool :=
  match w with
  | (vs,none) => !check g m (vs.take (if vs.length > 1 then 1 else 0),none)
  | (vs,some f) => !check g m (vs.dropLast,some f) &&
      !check g m (vs,some (if f == .predicateFalse 0 then .predicateFalse 1 else .predicateFalse 0))

elab "loadedCandidate% " model:str : term => do
  match proposeLoaded (← input) model.getString 512 with
  | .error e => throwError "search refused: {e}"
  | .ok w =>
    IO.FS.writeFile "candidate.json" (Lean.toJson w).compress
    return Lean.toExpr w

end LoadedFinite
