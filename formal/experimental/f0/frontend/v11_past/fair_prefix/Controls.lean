import V11PastPrefix
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Hand-written controls for the kernel lemmas. Atoms name states and are interpreted by equality. -/

namespace F0.V11.PastPrefixControls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def initial : V := .int 0
def ready : V := .int 1
def finished : V := .int 2
def trapped : V := .int 3
def alarm : V := .int 4

def advance : Clause := ⟨false, 0⟩

/-- The first step can visit ready, skip it or enter a trap. The weakly fair action
returns finished even in the trap, where the program has no outgoing edge.
The invariant forbids alarm. A run can visit alarm and still park fairly at finished. -/
def fixture : TemporalContext :=
  let invariant : Core := .op .ne [.var 0, .lit alarm]
  let step : Act := .ite (.op .eq [.var 0, .lit initial])
    (.arms [.ret (.lit ready), .ret (.lit finished), .ret (.lit trapped)])
    (.require (.op .ne [.var 0, .lit trapped]) (.arms [.ret (.lit finished), .ret (.lit alarm)]))
  let p : Program := ⟨.full, ⟨[invariant], [step], []⟩, 0, [0], .int, false, false, none, [initial]⟩
  let f : Fairness := ⟨⟨[], [.ret (.lit finished)], []⟩, [advance]⟩
  ⟨⟨⟨⟨p, []⟩, p, none, []⟩, [], []⟩, f, [], []⟩

def normal : Nat → V
  | 0 => initial
  | 1 => ready
  | _ + 2 => finished

def jump (v : V) : Nat → V
  | 0 => initial
  | _ + 1 => v

def seenReady : Past V := .once (.atom ready)
def ordered : Past V := .implies (.atom finished) seenReady

theorem jump_behaves (v : V) (edge : v ∈ fixture.base.edges initial) :
    fixture.base.Behaves (jump v) := by
  refine ⟨List.mem_cons_self, ?_⟩
  intro i
  cases i with
  | zero => exact Or.inr edge
  | succ _ => exact Or.inl rfl

theorem parks_fair {σ : Nat → V} (k : Nat) (parks : ∀ i, σ (i + k) = finished) :
    fixture.fairness.Fair σ := by
  intro a ha
  change a ∈ [advance] at ha
  have eq := List.mem_singleton.mp ha
  subst a
  left
  change ∀ n, ∃ m, n ≤ m ∧ fixture.fairness.Disabled advance (σ m)
  intro n
  refine ⟨n + k, Nat.le_add_right n k, ?_⟩
  rw [parks]
  unfold Fairness.Disabled
  decide +kernel

/-- Even at the same time and on fair behaviors, substituting just the endpoint
would replace a missed ready state by a visit to it. -/
theorem same_endpoint :
    fixture.base.Behaves normal ∧ fixture.fairness.Fair normal ∧
    fixture.base.Behaves (jump finished) ∧ fixture.fairness.Fair (jump finished) ∧
    normal 2 = jump finished 2 ∧ seenReady.Sat Eq normal 2 ∧ ¬ seenReady.Sat Eq (jump finished) 2 := by
  refine ⟨⟨List.mem_cons_self, ?_⟩, parks_fair 2 (fun _ => rfl),
    jump_behaves finished (by decide +kernel), parks_fair 1 (fun _ => rfl),
    rfl, ⟨1, by decide, rfl⟩, ?_⟩
  · intro i
    match i with
    | 0 => exact Or.inr (show ready ∈ fixture.base.edges initial from by decide +kernel)
    | 1 => exact Or.inr (show finished ∈ fixture.base.edges ready from by decide +kernel)
    | _ + 2 => exact Or.inl rfl
  · rintro ⟨i, _, hit⟩
    change ready = jump finished i at hit
    cases i with
    | zero => exact (by decide : ready ≠ initial) hit
    | succ _ => exact (by decide : ready ≠ finished) hit

/-- On 0,1,2,2 the immediately preceding state is 2, but the last distinct one is 1. -/
theorem stutter :
    normal 3 = normal 2 ∧ ¬ (Past.previously (.atom ready)).Sat Eq normal 3 ∧
      (Past.prevDistinct (.atom ready)).Sat Eq normal 3 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro prev
    have atTwo := (Past.previously_later (P := Eq) (σ := normal) (n := 2) (p := .atom ready)).1.mp prev
    exact (by decide : ready ≠ finished) atTwo
  · apply (Past.prevDistinct_stutter (P := Eq) (σ := normal) (n := 2) (p := .atom ready) rfl).mpr
    refine ⟨1, by decide, by decide, ?_, rfl⟩
    intro i gt le
    rw [show i = 2 by omega]

/-- No legal continuation of the trap can disable or take the weakly fair action. -/
theorem no_escape : ¬ fixture.Continues trapped := by
  rintro ⟨τ, start, runs, fair⟩
  have dead : fixture.base.edges trapped = [] := by decide +kernel
  have fixed : ∀ i, τ i = trapped := by
    intro i
    induction i with
    | zero => exact start
    | succ i ih =>
      rcases runs i with same | edge
      · exact same.trans ih
      · rw [ih, dead] at edge
        cases edge
  have enabled : fixture.fairness.changes advance trapped = .ok [finished] := by decide +kernel
  rcases fair advance List.mem_cons_self with off | taken
  · change ∀ n, ∃ m, n ≤ m ∧ fixture.fairness.Disabled advance (τ m) at off
    obtain ⟨m, _, disabled⟩ := off 0
    unfold Fairness.Disabled at disabled
    rw [fixed, enabled] at disabled
    cases disabled
  · obtain ⟨m, _, ws, got, member⟩ := taken 0
    rw [fixed, enabled] at got
    cases got
    rw [fixed] at member
    exact (by decide : trapped ∉ [finished]) member

def avoidsTrap : Past V := .not (.once (.atom trapped))

/-- A real bad prefix, yet every fair behavior avoids this failure. -/
theorem unfair_only :
    fixture.base.Behaves (jump trapped) ∧ ¬ avoidsTrap.Sat Eq (jump trapped) 1 ∧
    ∀ σ, fixture.base.Behaves σ → fixture.fairness.Fair σ → (Timed.always avoidsTrap).Sat Eq σ := by
  refine ⟨jump_behaves trapped (by decide +kernel), fun h => h ⟨1, by decide, rfl⟩, ?_⟩
  intro σ behavior fair n
  rintro ⟨i, _, hit⟩
  change trapped = σ i at hit
  have cont := TemporalContext.continues_of_fair (c := fixture) behavior.2 fair i
  rw [← hit] at cont
  exact no_escape cont

/-- In the same graph the skip is a genuine fair failure, despite the other branch's trap. -/
theorem fair_skip :
    ∃ ρ, fixture.base.Behaves ρ ∧ fixture.fairness.Fair ρ ∧ (∀ i, i ≤ 2 → ρ i = jump finished i) ∧
      ¬ ordered.Sat Eq ρ 2 ∧ ¬ (Timed.always ordered).Sat Eq ρ := by
  obtain ⟨_, _, behavior, fair, _, _, missed⟩ := same_endpoint
  have cont := TemporalContext.continues_of_fair (c := fixture) behavior.2 fair 2
  exact TemporalContext.Continues.failing_past (c := fixture) (σ := jump finished) (n := 2)
    (P := Eq) (p := ordered) cont behavior.1 (fun i _ => behavior.2 i) (fun h => missed (h rfl))

/-- A fair alternative to parking. It visits alarm once, arbitrarily late. -/
def detour (delay i : Nat) : V := if i = delay + 1 then alarm else finished

/-- Even checking a fixed number of additional states can miss a safety failure.
The whole skip stays clean, but the spliced run fails slot 0 after the chosen delay. -/
theorem delayed_alarm (delay : Nat) :
    let ρ := splice (jump finished) (detour delay) 2
    fixture.base.Behaves ρ ∧ fixture.fairness.Fair ρ ∧ ¬ ordered.Sat Eq ρ 2 ∧
      (∀ i, fixture.base.diagnostic (jump finished i) = .ok none) ∧
      (∀ i, i ≤ 2 + delay → fixture.base.diagnostic (ρ i) = .ok none) ∧
      fixture.base.diagnostic (ρ (2 + (delay + 1))) = .ok (some (.predicateFalse 0)) := by
  dsimp only
  have join : detour delay 0 = jump finished 2 := by simp [detour, jump]
  have visits (i : Nat) : detour delay i = alarm ∨ detour delay i = finished := by
    unfold detour
    split
    · exact .inl rfl
    · exact .inr rfl
  have runs : fixture.base.Runs (detour delay) := by
    intro i
    right
    rcases visits i with a | a <;> rcases visits (i + 1) with b | b <;> rw [a, b] <;> decide +kernel
  have fair : fixture.fairness.Fair (detour delay) := by
    refine parks_fair (delay + 2) ?_
    intro i
    unfold detour
    exact ite_eq_right (by omega)
  obtain ⟨_, _, skipRun, _, _, _, missed⟩ := same_endpoint
  obtain ⟨behavior, kept⟩ := TemporalContext.splice_fair (c := fixture) (σ := jump finished)
    (τ := detour delay) (n := 2) skipRun.1 (fun i _ => skipRun.2 i) join runs fair
  have clean : ∀ i, fixture.base.diagnostic (jump finished i) = .ok none := by
    intro i
    cases i with
    | zero => decide +kernel
    | succ _ => exact (by decide +kernel : fixture.base.diagnostic finished = .ok none)
  refine ⟨behavior, kept, ?_, clean, ?_, ?_⟩
  · intro h
    have atCut := (ordered.sat_prefix (P := Eq) (splice_prefix join)).mp h
    exact missed (atCut rfl)
  · intro i hi
    unfold splice
    split
    · exact clean i
    · unfold detour
      rw [ite_eq_right (show i - 2 ≠ delay + 1 by omega)]
      exact clean 2
  · rw [splice_suffix]
    unfold detour
    rw [ite_eq_left rfl]
    decide +kernel

open Lean in
run_cmd do
  for root in [``Past.sat_prefix, ``splice, ``splice_prefix, ``splice_suffix, ``splice_steps_iff,
      ``TemporalContext.splice_fair, ``TemporalContext.continues_of_fair,
      ``TemporalContext.Continues.failing_past, ``jump_behaves, ``parks_fair,
      ``same_endpoint, ``stutter, ``no_escape, ``unfair_only, ``fair_skip, ``delayed_alarm] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.PastPrefixControls
