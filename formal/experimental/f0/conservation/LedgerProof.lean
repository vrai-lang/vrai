import F0Obligations
import LedgerBridge

namespace Ledger
open SourceSem

def Counts.valid (s : Counts) := F0.defined s.free ∧ F0.defined s.held

def lower (x : Int) : Option Int → Prop
  | none => True
  | some n => n ≤ x

def Candidate.holds (i : Candidate) (s : Counts) :=
  s.valid ∧ s.free + s.held = i.total ∧ lower s.free i.freeLower ∧ lower s.held i.heldLower

def Defined (p : Program) (a : Arm) (balance : Counts → Int) :=
  ∀ s, p.candidate.holds s → balance s > 0 → (a.update s).valid

def Preserves (p : Program) (a : Arm) (balance : Counts → Int) :=
  ∀ s, p.candidate.holds s → balance s > 0 → (a.update s).valid →
    p.candidate.holds (a.update s)

structure Closed (p : Program) : Prop where
  initial : p.candidate.holds p.start
  reserveDefined : Defined p p.reserve Counts.free
  cancelDefined : Defined p p.cancel Counts.held
  reservePreserved : Preserves p p.reserve Counts.free
  cancelPreserved : Preserves p p.cancel Counts.held

structure Obligations (p : Program) : Prop extends Closed p where
  sumDefined : ∀ s, p.candidate.holds s → F0.defined (s.free + s.held)
  conservation : ∀ s, p.candidate.holds s → s.free + s.held = p.total
  capacity : ∀ s, p.candidate.holds s → s.held ≤ p.limit

private theorem checked_ok {z} (h : F0.defined z) : checked z = .ok (.int z) := by
  have range : inRange z = true := by
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]
    exact h
  simp [checked, range]

-- A disabled arm contributes no candidate. Both enabled arms read s.
private theorem branch {p : Program} {s : Counts} {c : Ctx} {a : Arm}
    {balance : Counts → Int} (hx : p.candidate.holds s)
    (store : a.stores c) (ok : Defined p a balance) (keep : Preserves p a balance) :
    ∃ ws, a.run c s (balance s) = .done ws false ∧
      ∀ w ∈ ws, ∃ t, w = row t ∧ p.candidate.holds t := by
  rw [Arm.run]
  by_cases enabled : balance s > 0
  · have valid := ok s hx enabled
    rw [decide_eq_true enabled]
    refine ⟨[row (a.update s)], ?_, ?_⟩
    · change emit c a.site (checked (a.update s).free) (checked (a.update s).held) = _
      rw [checked_ok valid.1, checked_ok valid.2]
      exact store _
    · intro w hw
      exact ⟨_, List.mem_singleton.mp hw, keep s hx enabled valid⟩
  · rw [decide_eq_false enabled]
    exact ⟨[], rfl, by simp⟩

private theorem step_ok {c starts p} (d : Corresponds c starts p) (o : Closed p)
    {s} (hx : p.candidate.holds s) :
    ∃ ws, step c (row s) = .done ws false ∧
      ∀ w ∈ ws, ∃ t, w = row t ∧ p.candidate.holds t := by
  obtain ⟨rs,r,hr⟩ := branch hx d.reserve o.reserveDefined o.reservePreserved
  obtain ⟨cs,k,hc⟩ := branch hx d.cancel o.cancelDefined o.cancelPreserved
  refine ⟨rs ++ cs, ?_, ?_⟩
  · rw [d.actions, Program.run, r, k]
    simp [Run.concat, Run.join]
  · intro w hw
    exact (List.mem_append.mp hw).elim (hr w) (hc w)

private theorem before_dedup {w : Val} {ws : List Val} (h : w ∈ dedup ws) : w ∈ ws := by
  induction ws with
  | nil => exact h
  | cons v vs ih =>
    rw [dedup, List.mem_cons] at h
    exact List.mem_cons.mpr (h.imp_right fun m => ih (List.mem_filter.mp m).1)

private theorem slots_ok {p : Program} (o : Obligations p) {s} (hx : p.candidate.holds s) :
    p.slots s = [.verdict .holds, .verdict .holds] := by
  rw [Program.slots, add, checked_ok (o.sumDefined s hx), o.conservation s hx,
    decide_eq_true (o.capacity s hx)]
  simp [predOf, Bind.bind, Res.bind, pure]

theorem establish {g c starts p} (ready : load g "conserved" = .ready c starts)
    (d : Corresponds c starts p) (o : Obligations p) : Safe g "conserved" := by
  apply F0.safe ready (fun v => ∃ s, v = row s ∧ p.candidate.holds s)
  · intro v hv
    rw [d.initial, List.mem_singleton] at hv
    exact ⟨_, hv, o.initial⟩
  · rintro _ ⟨s,rfl,hx⟩ w hw
    obtain ⟨ws,e,keep⟩ := step_ok d o.toClosed hx
    simp only [Follows, successors, e] at hw
    exact keep w (before_dedup hw)
  · rintro _ ⟨s,rfl,hx⟩
    obtain ⟨ws,e,_⟩ := step_ok d o.toClosed hx
    rw [diagnose, d.slots, slots_ok o hx, e, d.deadlock]
    rfl

end Ledger
