import V11FairRefineCert
import V11TemporalSplit
import V11StepFast

/-!
# Replaying rankings for fair requests, one state at a time

A ranking numbers states for each clause and supplies the rules for equal or decreasing
numbers. No arc list, image, action result or enabledness flag comes from the proposer.
The same check covers the implicit stutter. Non-vacuity is a separate obligation.
-/

namespace F0.V11.FairRank

structure Ranks where
  numbers : Map (List Nat)
  rules : List Empty

def Ranks.number (p : Ranks) (j : Nat) (v : V) : Nat :=
  (((p.numbers.find v).getD [])[j]?).getD 0

def arc (c : FairContext) (f : FairRefined) (p : Ranks) (k : Clause) (j : Nat) (v w : V) : Arc :=
  ⟨p.number j v, p.number j w, fairMarks c.model.fairness v w 0 c.model.fairness.clauses ++
    if f.goals.fairness.idle k (f.refined.seen v) then [] else [enabledMark c]⟩

/-- A step takes the goal, leaves a state where a weak goal is disabled, or respects
the ranking. For a strong goal its being enabled infinitely often is an extra condition. -/
def allows (c : FairContext) (f : FairRefined) (p : Ranks) (k : Clause) (j : Nat) (v w : V) : Bool :=
  f.goals.fairness.took k (f.refined.seen v) (f.refined.seen w) ||
  (!k.strong && f.goals.fairness.idle k (f.refined.seen v)) ||
  (p.rules[j]?.getD .done).fine (condsOf c k.strong) (arc c f p k j v w)

def checksBy (next : V → List V) (c : FairContext) (f : FairRefined) (p : Ranks) (v : V) : Bool :=
  let goals := f.goals.fairness
  p.rules.length == goals.clauses.length &&
  (p.numbers.find v).any (·.length == goals.clauses.length) &&
  f.refined.sees v && goals.answered (f.refined.seen v) &&
  goals.clauses.zipIdx.all fun (k, j) =>
    (v :: next v).all (allows c f p k j v)

abbrev checks (c : FairContext) := checksBy (legal.steps c.program) c

/-- Only the relation of the run varies. The fairness marks always use raw action results. -/
theorem keepsAlong {c : FairContext} {next : V → List V} {f p} {σ τ : Nat → V}
    (each : ∀ n, checksBy next c f p (σ n) = true)
    (move : ∀ n, σ (n + 1) ∈ σ n :: next (σ n)) (fair : c.model.fairness.Fair σ)
    (follows : f.refined.Follows σ τ) : f.goals.fairness.Fair τ := by
  intro k hk
  obtain ⟨j, clause⟩ := List.getElem?_of_mem hk
  simp only [checksBy, Bool.and_eq_true, List.all_eq_true] at each
  have image : ∀ n, τ n = f.refined.seen (σ n) := fun n =>
    SourceSem.Res.ok.inj ((follows n).symm.trans (Refined.seen_of (each n).1.1.2))
  refine Classical.byContradiction fun no => ?_
  obtain ⟨⟨N, bad⟩, on⟩ := Fairness.not_keeps no
  let e := fun n => arc c f p k j (σ n) (σ (n + 1))
  refine Empty.fine_sound (e := e) (cs := condsOf c k.strong) (p := p.rules[j]?.getD .done)
    (fun _ => rfl) ?_ N fun m le => ?_
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact fair_met (n := 0) fair (fun _ _ hy => List.mem_append_left _ hy) x hx
    · split at hx
      · rename_i strong
        cases List.mem_singleton.mp hx
        intro a
        obtain ⟨m, le, enabled⟩ := on strong a
        rw [image] at enabled
        refine ⟨m, le, Arc.has_of (List.mem_append_right _ ?_)⟩
        simp [Fairness.idle_iff, enabled]
      · cases hx
  · have yes := (each m).2 (k, j) (List.mk_mem_zipIdx_iff_getElem?.mpr clause) _ (move m)
    obtain ⟨never, off⟩ := bad m le
    rw [image, image] at never
    rw [image] at off
    simp only [allows, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Fairness.took_iff,
      Fairness.idle_iff] at yes
    rcases yes with ((took | ⟨weak, idle⟩) | fine)
    · exact absurd took never
    · exact absurd idle (off weak)
    · exact fine

structure Evidence where
  ways : Map Way
  ranks : List Ranks

def Evidence.checksAt (p : Evidence) (next : V → List V) (c : FairContext) (v : V) : Bool :=
  c.judged.zipIdx.all fun (f, i) => p.ranks[i]?.any fun r => checksBy next c f r v

theorem Evidence.checked {c : FairContext} {p : Evidence} {next} {I : V → Prop}
    (count : p.ranks.length = c.judged.length)
    (each : ∀ v, I v → p.checksAt next c v = true) {f} (hf : f ∈ c.judged) :
    ∃ rank, ∀ v, I v → checksBy next c f rank v = true := by
  obtain ⟨i, place⟩ := List.getElem?_of_mem hf
  have at_ := fun v h => List.all_eq_true.mp (each v h) (f, i) (List.mk_mem_zipIdx_iff_getElem?.mpr place)
  cases found : p.ranks[i]? with
  | none =>
    have lt := (List.getElem?_eq_some_iff.mp place).1
    rw [← count] at lt
    simp [lt] at found
  | some rank =>
    exact ⟨rank, fun v h => by simpa [found] using at_ v h⟩

def accepts (c : FairContext) (p : Evidence) (all : Tree) (v : V) : Bool :=
  good c.program all v && c.base.steps.heldAt v && goodR c.whole all v &&
  c.model.fairness.answered v && c.temporal.goesOn p.ways v &&
  p.checksAt (legal.steps c.program) c v

theorem every_of_mem {q : V → Bool} : ∀ {t : Tree}, (∀ v, t.Mem v → q v = true) → t.every q = true
  | .leaf, _ => rfl
  | .node _ _ _, h => EachState.node (every_of_mem fun v m => h v (.inl m))
      (h _ (.inr (.inl rfl))) (every_of_mem fun v m => h v (.inr (.inr m)))

/-- A closed set with safety, a fair continuation and a checked ranking for every
judged request yields exactly the existing fair refinement verdict. -/
theorem sound {g m scope c all p} (bound : BoundF g m scope c) (free : c.base.steps.context.constraints = [])
    (count : p.ranks.length = c.judged.length)
    (starts : c.program.starts.all all.has = true) (first : opensAll c.whole = true)
    (each : EachState (accepts c p all) all) :
    SafeF g m scope (c.judged.map (·.refined.at_)) := by
  have h : ∀ v, all.Mem v → accepts c p all v = true := fun _ h => Tree.every_mem each h
  simp only [accepts, Bool.and_eq_true] at h
  have body : Clean c.program all all := every_of_mem fun v m => (h v m).1.1.1.1.1
  have steps : Held c.base.steps all := every_of_mem fun v m => (h v m).1.1.1.1.2
  have maps : Refines c.whole all all := every_of_mem fun v m => (h v m).1.1.1.2
  have safe := Tree.safeS (boundS_of_boundR (boundR_of_boundF bound)) free starts body steps
  obtain ⟨older, safety⟩ := safety_all bound safe (inside starts body) first maps
  obtain ⟨d, b, safe, _⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  have hit := fun v r => h v (reached_mem starts body v r)
  have on : ∀ v, Reached c.program v → c.temporal.goesOn p.ways v = true := fun v r => (hit v r).1.2
  refine ⟨c, bound, safe, fun k hk => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hk
  obtain ⟨rank, check⟩ := Evidence.checked (I := Reached c.program) (next := legal.steps c.program)
    count (fun v r => (hit v r).2) hf
  refine ⟨f, hf, rfl, safety f hf, fun v r => Fairness.answered_iff.mp (hit v r).1.1.2,
    fun v r => ?_, fun v r => ?_, fun _ b fair _ follows => ?_⟩
  · have := check v r
    simp only [checksBy, Bool.and_eq_true] at this
    exact ⟨_, Refined.seen_of this.1.1.2, Fairness.answered_iff.mp this.1.2⟩
  · have here := on v r
    cases look : p.ways.find v with
    | none => simp [TemporalContext.goesOn, TemporalContext.goesOnWith, look] at here
    | some y => exact goes_on_sound on _ v y r look (Nat.le_refl _)
  · refine keepsAlong (fun n => check _ (behaves_reached b n)) (fun n => ?_) fair follows
    rcases b.2 n with stays | goes
    · exact stays ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_steps_iff.mpr goes)

end F0.V11.FairRank
