import SemVerdict

/-!
# The engine's order of failures, and when it agrees with `diagnose` (#581, #585)

`diagnose` names, at one state, a step fault first, then the lowest faulting slot, then the
lowest false slot, then an enabled deadlock. The Rust engine checks a state's slots in
physical order (the generated range check in slot 0, then the invariant occurrences) and
reports the first that is false or faults. Only when every slot holds does it compute the
successors, where it reports a step fault and then an enabled deadlock. `engineDiagnose`
states that order over the same observations, and leaves `diagnose` as it is.

Both orders find a failure at exactly the same states (`engine_none_iff`), so safety and the
existence of a violation do not depend on the order. They name the same failure exactly
when `ordersAgree` holds (`orders_agree_iff`): either no slot fails, or the step does not
fault and the first failing slot faults or no slot faults. Two shapes disagree: a failing
slot beside a step fault, and a false slot before a faulting one.

The characterization is per state. Across states the engine checks a successor's slots
before a later action of the parent runs, so it can report a failure on a successor where
the parent's step faults. The semantics' parent is then not clean, that trace does not
replay, and the report is withheld (`successor_first` in the controls). That
`engineDiagnose` matches the engine is a trusted step at the reported last state only.

A reported failure is certified only when both orders name it at the last state of a
replayed trace (`checkReported`). That is exactly a replay together with the checked
agreement condition at the trace's last state (`checkReported_iff`, `replay_engine`). When
they disagree, no failure can be certified for that trace (`reported_agree`).
-/

namespace SourceSem
open Surface

/-- The first slot, in physical order, that is false or faults, and its verdict. -/
def firstFailing : Nat → List Pred → Option (Nat × Verdict)
  | _, [] => none
  | i, .verdict .holds :: ps => firstFailing (i + 1) ps
  | i, .verdict v :: _ => some (i, v)
  | i, .gap _ :: ps => firstFailing (i + 1) ps

/-- What `diagnose` names when nothing is a gap. -/
def pick (ps : List Pred) (ws : List Val) (fault enabled : Bool) : Option Failure :=
  if fault = true then some .stepFault else
  match firstIndex (· == .verdict .faults) 0 ps with
  | some i => some (.predicateFault i)
  | none => match firstIndex (· == .verdict .fails) 0 ps with
    | some i => some (.predicateFalse i)
    | none => if enabled = true ∧ ws = [] then some .deadlock else none

/-- What the engine names when nothing is a gap. -/
def enginePick (ps : List Pred) (ws : List Val) (fault enabled : Bool) : Option Failure :=
  match firstFailing 0 ps with
  | some (i, .faults) => some (.predicateFault i)
  | some (i, _) => some (.predicateFalse i)
  | none => if fault = true then some .stepFault else
    if enabled = true ∧ ws = [] then some .deadlock else none

/-- The engine's first failure at a state. A gap anywhere gives no verdict, as in
`diagnose`. -/
def engineDiagnose (ctx : Ctx) (v : Val) : Res (Option Failure) :=
  let ps := preds ctx v
  match step ctx v with
  | .gap g => .gap g
  | .done ws fault =>
    match ps.find? isGap with
    | some (.gap g) => .gap g
    | _ => .ok (enginePick ps ws fault ctx.frame.deadlock.enabled)

/-- When the two orders name the same failure. -/
def ordersAgree (ps : List Pred) (fault : Bool) : Bool :=
  match firstFailing 0 ps with
  | none => true
  | some (_, v) => !fault && (v == .faults || (firstIndex (· == .verdict .faults) 0 ps).isNone)

/-! ## List facts -/

theorem firstFailing_none {k : Nat} {ps : List Pred} (ng : ∀ p ∈ ps, isGap p = false)
    (h : firstFailing k ps = none) :
    firstIndex (· == .verdict .faults) k ps = none ∧ firstIndex (· == .verdict .fails) k ps = none := by
  induction ps generalizing k with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    have ng' : ∀ q ∈ ps, isGap q = false := fun q m => ng q (.tail _ m)
    cases p with
    | gap g => simp [isGap] at ng
    | verdict v =>
      cases v with
      | holds =>
        simp only [firstFailing] at h
        obtain ⟨a, b⟩ := ih ng' h
        simp [firstIndex, a, b]
      | fails => simp [firstFailing] at h
      | faults => simp [firstFailing] at h

theorem firstFailing_faults {k i : Nat} {ps : List Pred}
    (h : firstFailing k ps = some (i, .faults)) :
    firstIndex (· == .verdict .faults) k ps = some i := by
  induction ps generalizing k with
  | nil => simp [firstFailing] at h
  | cons p ps ih =>
    cases p with
    | gap g =>
      simp only [firstFailing] at h
      simp [firstIndex, ih h]
    | verdict v =>
      cases v with
      | holds => simp only [firstFailing] at h; simp [firstIndex, ih h]
      | fails => simp [firstFailing] at h
      | faults => simp [firstFailing] at h; simp [firstIndex, h]

theorem firstFailing_fails {k i : Nat} {ps : List Pred}
    (h : firstFailing k ps = some (i, .fails)) :
    firstIndex (· == .verdict .fails) k ps = some i ∧
      ∀ j, firstIndex (· == .verdict .faults) k ps = some j → i < j := by
  induction ps generalizing k with
  | nil => simp [firstFailing] at h
  | cons p ps ih =>
    cases p with
    | gap g =>
      simp only [firstFailing] at h
      obtain ⟨a, b⟩ := ih h
      exact ⟨by simp [firstIndex, a], fun j e => b j (by simpa [firstIndex] using e)⟩
    | verdict v =>
      cases v with
      | holds =>
        simp only [firstFailing] at h
        obtain ⟨a, b⟩ := ih h
        exact ⟨by simp [firstIndex, a], fun j e => b j (by simpa [firstIndex] using e)⟩
      | fails =>
        simp [firstFailing] at h
        subst h
        refine ⟨by simp [firstIndex], fun j e => ?_⟩
        simp [firstIndex] at e
        have := (firstIndex_some e).1
        omega
      | faults => simp [firstFailing] at h

theorem firstFailing_holds {k i : Nat} {ps : List Pred}
    (h : firstFailing k ps = some (i, .holds)) : False := by
  induction ps generalizing k with
  | nil => simp [firstFailing] at h
  | cons p ps ih =>
    cases p with
    | gap g => exact ih h
    | verdict v =>
      cases v with
      | holds => exact ih h
      | fails => simp [firstFailing] at h
      | faults => simp [firstFailing] at h

/-! ## The characterization -/

/-- The two orders name the same failure exactly when `ordersAgree` holds. -/
theorem picks_agree_iff {ps : List Pred} {ws : List Val} {fault enabled : Bool}
    (ng : ∀ p ∈ ps, isGap p = false) :
    enginePick ps ws fault enabled = pick ps ws fault enabled ↔ ordersAgree ps fault = true := by
  unfold enginePick pick ordersAgree
  cases hf : firstFailing 0 ps with
  | none =>
    obtain ⟨a, b⟩ := firstFailing_none ng hf
    simp [a, b]
  | some r =>
    obtain ⟨i, v⟩ := r
    cases v with
    | holds => exact (firstFailing_holds hf).elim
    | faults =>
      have a := firstFailing_faults hf
      cases fault <;> simp [a]
    | fails =>
      obtain ⟨a, b⟩ := firstFailing_fails hf
      cases fault with
      | true => simp
      | false =>
        cases e : firstIndex (· == .verdict .faults) 0 ps with
        | none => simp [a]
        | some j =>
          have := b j e
          simp <;> omega

theorem diagnose_pick {ctx : Ctx} {v : Val} {ws : List Val} {fault : Bool}
    (hs : step ctx v = .done ws fault) (ng : ∀ p ∈ preds ctx v, isGap p = false) :
    diagnose ctx v = .ok (pick (preds ctx v) ws fault ctx.frame.deadlock.enabled) := by
  have hg : (preds ctx v).find? isGap = none := List.find?_eq_none.mpr fun p m => by simp [ng p m]
  unfold diagnose pick
  rw [hs]
  dsimp only
  rw [hg]
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all

theorem engine_pick {ctx : Ctx} {v : Val} {ws : List Val} {fault : Bool}
    (hs : step ctx v = .done ws fault) (ng : ∀ p ∈ preds ctx v, isGap p = false) :
    engineDiagnose ctx v = .ok (enginePick (preds ctx v) ws fault ctx.frame.deadlock.enabled) := by
  have hg : (preds ctx v).find? isGap = none := List.find?_eq_none.mpr fun p m => by simp [ng p m]
  unfold engineDiagnose
  rw [hs]
  dsimp only
  rw [hg]

/-- Where neither order meets a gap, they agree exactly when `ordersAgree` holds. -/
theorem orders_agree_iff {ctx : Ctx} {v : Val} {ws : List Val} {fault : Bool}
    (hs : step ctx v = .done ws fault) (ng : ∀ p ∈ preds ctx v, isGap p = false) :
    engineDiagnose ctx v = diagnose ctx v ↔ ordersAgree (preds ctx v) fault = true := by
  rw [engine_pick hs ng, diagnose_pick hs ng, Res.ok.injEq]
  exact picks_agree_iff ng

theorem engine_gap {ctx : Ctx} {v : Val} {r : Option Failure} (h : engineDiagnose ctx v = .ok r) :
    ∃ ws fault, step ctx v = .done ws fault ∧ ∀ p ∈ preds ctx v, isGap p = false := by
  unfold engineDiagnose at h
  cases hs : step ctx v with
  | gap g => rw [hs] at h; cases h
  | done ws fault =>
    refine ⟨ws, fault, rfl, ?_⟩
    rw [hs] at h
    dsimp only at h
    cases hg : (preds ctx v).find? isGap with
    | none => exact fun p m => by simpa using List.find?_eq_none.mp hg p m
    | some q =>
      cases q with
      | gap g => rw [hg] at h; cases h
      | verdict x => have := List.find?_some hg; simp [isGap] at this

theorem diagnose_gap {ctx : Ctx} {v : Val} {r : Option Failure} (h : diagnose ctx v = .ok r) :
    ∃ ws fault, step ctx v = .done ws fault ∧ ∀ p ∈ preds ctx v, isGap p = false := by
  cases diagnose_explains h with
  | stepFault ws hs ng => exact ⟨ws, true, hs, ng⟩
  | predicateFault ws _ hs ng => exact ⟨ws, false, hs, ng⟩
  | predicateFalse ws _ hs ng => exact ⟨ws, false, hs, ng⟩
  | deadlock hs hp => exact ⟨[], false, hs, fun p m => by simp [hp p m, isGap]⟩
  | clean ws hs hp => exact ⟨ws, false, hs, fun p m => by simp [hp p m, isGap]⟩

theorem picks_none_iff {ps : List Pred} {ws : List Val} {fault enabled : Bool}
    (ng : ∀ p ∈ ps, isGap p = false) :
    enginePick ps ws fault enabled = none ↔ pick ps ws fault enabled = none := by
  constructor
  · intro h
    have agree : ordersAgree ps fault = true := by
      unfold enginePick at h
      unfold ordersAgree
      split at h <;> simp_all
    rw [← (picks_agree_iff ng).mpr agree, h]
  · intro h
    unfold pick at h
    unfold enginePick
    cases hf : firstFailing 0 ps with
    | none =>
      obtain ⟨a, b⟩ := firstFailing_none ng hf
      rw [a, b] at h
      split at h <;> simp_all
    | some r =>
      obtain ⟨i, v⟩ := r
      cases v with
      | holds => exact (firstFailing_holds hf).elim
      | faults => have := firstFailing_faults hf; split at h <;> simp_all
      | fails => have := (firstFailing_fails hf).1; split at h <;> (try split at h) <;> simp_all

/-- Both orders find a failure at exactly the same states. -/
theorem engine_none_iff {ctx : Ctx} {v : Val} :
    engineDiagnose ctx v = .ok none ↔ diagnose ctx v = .ok none := by
  constructor
  · intro h
    obtain ⟨ws, fault, hs, ng⟩ := engine_gap h
    rw [diagnose_pick hs ng]
    rw [engine_pick hs ng] at h
    exact congrArg _ ((picks_none_iff ng).mp (Res.ok.inj h))
  · intro h
    obtain ⟨ws, fault, hs, ng⟩ := diagnose_gap h
    rw [engine_pick hs ng]
    rw [diagnose_pick hs ng] at h
    exact congrArg _ ((picks_none_iff ng).mpr (Res.ok.inj h))

/-! ## Certifying the reported failure -/

/-- The engine names `f` at the last state of `tr`. -/
def engineNames (g : Graph) (m : String) (tr : List Val) (f : Failure) : Bool :=
  match load g m, tr.getLast? with
  | .ready ctx _, some w => decide (engineDiagnose ctx w = .ok (some f))
  | _, _ => false

def EngineNames (g : Graph) (m : String) (tr : List Val) (f : Failure) : Prop :=
  match load g m, tr.getLast? with
  | .ready ctx _, some w => engineDiagnose ctx w = .ok (some f)
  | _, _ => False

/-- A reported failure is certified when the trace replays to it under `diagnose` and the
engine's order names it too. -/
def checkReported (g : Graph) (m : String) (tr : List Val) (f : Failure) : Bool :=
  checkReplay g m tr f && engineNames g m tr f

theorem checkReported_sound {g : Graph} {m : String} {tr : List Val} {f : Failure}
    (h : checkReported g m tr f = true) : Replay g m tr f ∧ EngineNames g m tr f := by
  simp only [checkReported, Bool.and_eq_true] at h
  refine ⟨checkReplay_sound h.1, ?_⟩
  have e := h.2
  unfold engineNames at e
  unfold EngineNames
  split at e
  · simpa using e
  · cases e

theorem path_last {ctx : Ctx} {f : Failure} :
    ∀ {v : Val} {ws : List Val}, Path ctx f v ws →
      ∃ w, (v :: ws).getLast? = some w ∧ diagnose ctx w = .ok (some f)
  | v, [], p => ⟨v, rfl, p⟩
  | _, w :: ws, ⟨_, _, p⟩ => by
    obtain ⟨x, e, d⟩ := path_last p
    exact ⟨x, by simpa [List.getLast?_cons_cons] using e, d⟩

/-- A certified report means the two orders agree at the trace's last state. So where they
disagree, no failure is certified for the trace. -/
theorem reported_agree {g : Graph} {m : String} {tr : List Val} {f : Failure}
    (h : checkReported g m tr f = true) :
    match load g m, tr.getLast? with
    | .ready ctx _, some w => engineDiagnose ctx w = diagnose ctx w
    | _, _ => False := by
  obtain ⟨r, e⟩ := checkReported_sound h
  unfold Replay at r
  unfold EngineNames at e
  split at r
  · rename_i ctx starts s rest hl
    obtain ⟨w, hw, d⟩ := path_last r.2
    rw [hl] at e ⊢
    simp only [hw] at e ⊢
    rw [e, d]
  · cases r

/-- The checked agreement condition at the last state of a trace. -/
def agreeAt (g : Graph) (m : String) (tr : List Val) : Bool :=
  match load g m, tr.getLast? with
  | .ready ctx _, some w =>
    match step ctx w with
    | .done _ fault => ordersAgree (preds ctx w) fault
    | .gap _ => false
  | _, _ => false

/-- A replay and the checked agreement condition give the engine's report. -/
theorem replay_engine {g : Graph} {m : String} {tr : List Val} {f : Failure}
    (r : Replay g m tr f) (a : agreeAt g m tr = true) : EngineNames g m tr f := by
  unfold Replay at r
  unfold agreeAt at a
  unfold EngineNames
  split at r
  · rename_i ctx starts s rest hl
    obtain ⟨w, hw, d⟩ := path_last r.2
    obtain ⟨ws, fault, hs, ng⟩ := diagnose_gap d
    rw [hl] at a ⊢
    simp only [hw, hs] at a ⊢
    rw [(orders_agree_iff hs ng).mpr a, d]
  · cases r

theorem engineNames_iff {g : Graph} {m : String} {tr : List Val} {f : Failure} :
    engineNames g m tr f = true ↔ EngineNames g m tr f := by
  unfold engineNames EngineNames
  split <;> simp

/-- `checkReported` is exactly a checked replay and the checked agreement condition. -/
theorem checkReported_iff {g : Graph} {m : String} {tr : List Val} {f : Failure} :
    checkReported g m tr f = true ↔ checkReplay g m tr f = true ∧ agreeAt g m tr = true := by
  constructor
  · intro h
    refine ⟨by simp only [checkReported, Bool.and_eq_true] at h; exact h.1, ?_⟩
    have e := reported_agree h
    have r := (checkReported_sound h).1
    unfold Replay at r
    unfold agreeAt
    split at r
    · rename_i ctx starts s rest hl
      obtain ⟨w, hw, d⟩ := path_last r.2
      obtain ⟨ws, fault, hs, ng⟩ := diagnose_gap d
      rw [hl] at e ⊢
      simp only [hw] at e ⊢
      rw [hs]
      exact (orders_agree_iff hs ng).mp e
    · cases r
  · intro ⟨h, a⟩
    simp only [checkReported, Bool.and_eq_true]
    exact ⟨h, engineNames_iff.mpr (replay_engine (checkReplay_sound h) a)⟩

end SourceSem
