import SpecializationDiscoveryPhases

/-! Observe the head at each production poll, including the terminal empty poll. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

structure Drain where
  polls : List (Option Pending)
  errors : List Diag
  state : St

abbrev Meter := Option (Except Diag Drain)

def close (log : List (Option Pending)) (p : Progress) (s : St) : Meter :=
  if p.2 then some (.ok ⟨log.reverse,p.1,s⟩) else none

def meter : Nat → List (Option Pending) → Progress → St → Meter
  | 0,log,p,s => close log p s
  | n+1,log,p,s =>
    let log' := s.pending.head? :: log
    match (poll 0 p).run s with
    | .error d => some (.error d)
    | .ok (.done q,t) => close log' q t
    | .ok (.yield q,t) => meter n log' q t

def forget : Meter → Except Diag (List Diag × St)
  | none => .error limit
  | some (.error d) => .error d
  | some (.ok r) => .ok (r.errors,r.state)

theorem close_eq (log p s) : forget (close log p s) = (finishPoll p).run s := by
  rcases p with ⟨es,_|_⟩ <;> rfl

theorem meter_eq (n i log p s) : forget (meter n log p s) =
    (forIn (List.range' i n) p poll >>= finishPoll).run s := by
  induction n generalizing i log p s with
  | zero => exact close_eq log p s
  | succ n ih =>
    rw [meter,List.range'_succ,List.forIn_cons,bind_assoc,StateT.run_bind]
    change _ = (poll 0 p).run s >>= _
    cases e : (poll 0 p).run s with
    | error => rfl
    | ok pair =>
      rcases pair with ⟨q,t⟩
      cases q with
      | done q => exact close_eq _ q t
      | yield q => exact ih (i+1) _ q t

theorem measured (s) : forget (meter checkDepth [] ([],false) s) = drainPending.run s := by
  rw [General.production]
  exact meter_eq _ 0 _ _ _

theorem yielded {p s q t} (h : (poll 0 p).run s = .ok (.yield q,t)) : q.2 = p.2 := by
  unfold poll at h
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at h
  split at h <;> try contradiction
  · cases h
  rename_i mb rest _
  simp only [StateT.run_bind,StateT.run_modify,pure_bind] at h
  cases e : (Independence.Body.lower mb).run {s with pending := rest} with
  | error => rw [e] at h <;> cases h
  | ok result =>
    rcases result with ⟨_|d,z⟩ <;> rw [e] at h <;> cases h <;> rfl

theorem meter_stable {n log p s r} (falseFlag : p.2 = false) (h : meter n log p s = some r) {m} (le : n ≤ m) :
    meter m log p s = some r := by
  induction n generalizing log p s m with
  | zero => simp [meter,close,falseFlag] at h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [meter] at h ⊢
      split at h <;> simp only [*] <;> try exact h
      exact ih ((yielded (by assumption)).trans falseFlag) h (by omega)

theorem poll_budget {n log p s r} (flag : p.2 = false)
    (h : meter n log p s = some (.ok r)) : r.polls.length ≤ log.length + n := by
  induction n generalizing log p s with
  | zero => simp [meter,close,flag] at h
  | succ n ih =>
    rw [meter] at h
    split at h
    · cases h
    · simp only [close] at h
      split at h <;> try contradiction
      cases h
      simp only [List.length_reverse,List.length_cons]
      omega
    · have bound := ih ((yielded (by assumption)).trans flag) h
      simp only [List.length_cons] at bound
      omega

end Independence.Discovery
