import SpecializationDiscoveryMeter

/-! Run the caller exactly once. Inspect only the work it actually left queued. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

structure Execution where
  callerErrors : List Diag
  callersDone : St
  first : Drain
  lowered : St
  second : Drain
  info : ModelInfo
  final : St

inductive Halt where
  | diagnostic (d : Diag)
  | first
  | second

def execute (n : Nat) (s : St) : Except Halt Execution :=
  match before.run s with
  | .error d => .error (.diagnostic d)
  | .ok (es,a) =>
    match meter n [] ([],false) a with
    | none => .error .first
    | some (.error d) => .error (.diagnostic d)
    | some (.ok b) =>
      match (between (es ++ b.errors)).run b.state with
      | .error d => .error (.diagnostic d)
      | .ok (info,c) =>
        match meter n [] ([],false) c with
        | none => .error .second
        | some (.error d) => .error (.diagnostic d)
        | some (.ok d) =>
          match (after info d.errors).run d.state with
          | .error err => .error (.diagnostic err)
          | .ok (out,z) => .ok ⟨es,a,b,c,d,out,z⟩

def erase : Except Halt Execution → Except Diag (ModelInfo × St)
  | .ok r => .ok (r.info,r.final)
  | .error (.diagnostic d) => .error d
  | .error _ => .error limit

theorem execute_eq (s : St) : erase (execute checkDepth s) = (Check.run false).run s := by
  rw [production_phases,phases,execute]
  simp only [StateT.run_bind,← measured]
  split <;> simp only [*,Bind.bind,Except.bind,forget] <;> try rfl
  split <;> simp only [*] <;> try rfl
  split <;> simp only [*] <;> try rfl
  split <;> simp only [*] <;> try rfl
  split <;> simp only [*] <;> rfl

theorem execute_stable {s n m r} (le : n ≤ m) (h : execute n s = r)
    (done : r ≠ .error .first ∧ r ≠ .error .second) : execute m s = r := by
  subst r
  unfold execute at *
  split <;> try rfl
  rename_i _ _ a _
  cases u : meter n [] ([],false) a with
  | none => simp [*] at done
  | some b =>
    rw [meter_stable rfl u le]
    cases b with
    | error => rfl
    | ok b =>
      simp only
      split <;> try rfl
      rename_i _ _ c _
      cases v : meter n [] ([],false) c with
      | none => simp [*] at done
      | some d => rw [meter_stable rfl v le]

theorem executed {g name src n r} (input : meteredSource g name = some src)
    (h : execute (min n checkDepth) src.start = r)
    (done : r ≠ .error .first ∧ r ≠ .error .second) :
    checkModelInfo g name true false = (do
      let (info,st) ← erase r
      return (info,{st with effects := []})) := by
  rw [metered_reader input,Source.finish,← execute_eq,execute_stable (Nat.min_le_right ..) h done]

theorem both_drains {s n r} (h : execute n s = .ok r) :
    before.run s = .ok (r.callerErrors,r.callersDone) ∧
    meter n [] ([],false) r.callersDone = some (.ok r.first) ∧
    (∃ info, (between (r.callerErrors ++ r.first.errors)).run r.first.state = .ok (info,r.lowered) ∧
      (after info r.second.errors).run r.second.state = .ok (r.info,r.final)) ∧
    meter n [] ([],false) r.lowered = some (.ok r.second) ∧
    r.first.polls.length ≤ n ∧ r.second.polls.length ≤ n := by
  unfold execute at h
  iterate 5 (split at h <;> try contradiction)
  cases h
  refine ⟨by assumption,by assumption,⟨_,by assumption,by assumption⟩,by assumption,?_,?_⟩ <;>
    simpa using poll_budget (log := []) (p := ([],false)) rfl (by assumption)

def Execution.recording (r : Execution) : St := {r.final with effects := []}

theorem execution_ok {g name src n r} (input : meteredSource g name = some src)
    (h : execute (min n checkDepth) src.start = .ok r) :
    checkModelInfo g name true false = .ok (r.info,r.recording) :=
  executed input h (by simp)

theorem execution_rejected {g name src n d} (input : meteredSource g name = some src)
    (h : execute (min n checkDepth) src.start = .error (.diagnostic d)) :
    checkModelInfo g name true false = .error d :=
  executed input h (by simp)

end Independence.Discovery
