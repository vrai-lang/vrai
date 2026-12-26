import V11ResponseCert
import V11FairTable

/-! A fixed fairness clause suffices when every raw changing outcome
answers the request and that clause is enabled wherever the goal is
false. The choice of clause is per binder instance, never per state. -/

namespace F0.V11.Response.Direct
open SourceSem (Res)

def covers (f : Fairness) (q : Request) (k : Clause) (v : V) : Bool :=
  said (q.test q.goal v) || match f.changes k v with
    | .ok ws => !ws.isEmpty && ws.all fun w => said (q.test q.goal w)
    | _ => false

theorem enabled {f q k v} (ok : covers f q k v = true)
    (miss : q.test q.goal v ≠ .ok true) :
    ¬f.Disabled k v ∧ ∀ w, f.Takes k v w → q.test q.goal w = .ok true := by
  have h := (Bool.or_eq_true _ _ |>.mp ok).resolve_left fun good => miss (said_iff.mp good)
  split at h
  · rename_i ws found
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.isEmpty_iff] at h
    refine ⟨fun e => h.1 (Res.ok.inj (found.symm.trans e)), ?_⟩
    rintro w ⟨us, other, mem⟩
    cases Res.ok.inj (other.symm.trans found)
    exact said_iff.mp (List.all_eq_true.mp h.2 w mem)
  · cases h

theorem owed {c : ConfinedContext} {q k σ}
    (clause : k ∈ c.fairness.clauses)
    (check : ∀ v, c.context.Within v → covers c.fairness q k v = true)
    (run : c.context.Behaves σ) (fair : c.fairness.Fair σ) : q.Owed σ := by
  intro n _
  apply Classical.byContradiction
  intro no
  have always := fun m (le : n ≤ m) => enabled (check _ (run.within m)) fun b => no ⟨m, le, b⟩
  rcases fair k clause with h | h
  · split at h
    · obtain ⟨m, ge, d⟩ := h n
      exact (always m ge).1 d
    · obtain ⟨m, d⟩ := h
      exact (always (max n m) (Nat.le_max_left _ _)).1 (d _ (Nat.le_max_right _ _))
  · obtain ⟨m, ge, t⟩ := h n
    exact no ⟨m + 1, Nat.le.step ge, (always m ge).2 _ t⟩

abbrev Chosen := List (Request × Nat)

def supported (f : Fairness) (q : Request) (i : Nat) (v : V) : Bool :=
  f.clauses[i]?.any fun k => covers f q k v

def row (c : ConfinedContext) (xs : Chosen) (v : V) : Bool :=
  c.fairness.answered v && xs.all fun (q, k) =>
    isOk (q.test q.trigger v) && isOk (q.test q.goal v) && supported c.fairness q k v

theorem checked {g m scope c k all ns ways} {xs : Chosen}
    (bound : BoundQ g m scope c) (requests : read g m c k = some (xs.map Prod.fst))
    (free : c.refined.steps.properties = [] ∧ c.refined.refined = [])
    (first : FastC.starts c.context all ns = true) (body : FairTable.Covered ⟨c, FairTable.routing c ways⟩ all all)
    (begins : c.base.starts.any (admitted c.context none) = true)
    (rows : all.every (row c xs) = true) : Claim g m scope k := by
  have safe : FastC.Covered c.context all all := body.safe
  have inside := FastC.inside first safe
  have ok := fun v hv => Tree.every_mem rows (inside v hv)
  simp only [row, Bool.and_eq_true, Fairness.answered_iff, List.all_eq_true, isOk_iff] at ok
  obtain ⟨v, hv, start⟩ := List.any_eq_true.mp begins
  refine ⟨c, _, bound, requests, ⟨(StepContext.safe_nil free.1).mpr (FastC.closed first safe), by simp [free.2]⟩,
    ⟨v, hv, admitted_iff.mp start⟩, ?_, Recurrence.continuation (ways := ways) (fun w hw => FairTable.route (body w (inside w hw)).2), ?_⟩
  · intro w hw
    refine ⟨(ok w hw).1, ?_⟩
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact ((ok w hw).2 x hx).1
  · intro σ run fair q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have good := fun w hw => ((ok w hw).2 x hx).2
    cases at_ : c.fairness.clauses[x.2]? with
    | none =>
      have := good v (Context.Within.start hv (admitted_iff.mp start))
      simp [supported, at_] at this
    | some k =>
      apply owed (List.mem_of_getElem? at_) _ run fair
      intro w hw
      simpa only [supported, at_, Option.any_some] using good w hw

end F0.V11.Response.Direct
