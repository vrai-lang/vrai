import QRegion

namespace F0.V11.QInd
open Sym

def Stage.test (s : Stage) (b : Box) (f : Fairness)
    (j : JudgedTwo) (y : Nat) (k : Clause) (c : Cube) : Sx Bool :=
  (s.atState c b.shape).bind fun n =>
    if n == 0 then atom j y c b.shape else
    match (sinterp f.table c budget).rn [b.shape] (.call k.act [.var 0]) with
    | .done (w :: ws) false => every (fun u =>
      (s.atState c u).bind fun m => .ok (Nat.blt m n)) (w :: ws)
    | .need why => .need why
    | _ => .ok false

def Stage.advance (s : Stage) (b : Box) (f : Fairness) (r : Restriction)
    (j : JudgedTwo) (y : Nat) (k : Clause) : Bool :=
  b.forall fun c => unlessImpossible r.pairs c (s.test b f j y k c)

variable {b : Box} {f : Fairness} {r : Restriction} {j : JudgedTwo} {s : Stage}

theorem advance_sound {k y v} (ok : s.advance b f r j y k = true) (inside : b.region r v) :
    (s.rank v = 0 → TrueAt j y v) ∧ (s.rank v ≠ 0 →
      Progress.Enabled f k v ∧ ∀ w, f.Takes k v w → s.rank w < s.rank v) := by
  obtain ⟨ρ,sat,free,rfl⟩ := inside
  obtain ⟨c,sc,h⟩ := verified sat ok
  have pass := possible_ok sc free h
  unfold Stage.test at pass
  cases a : s.atState c b.shape <;> rw [a] at pass <;> try cases pass
  rename_i n
  rw [stage_sound sc a]
  simp only [Sx.bind, beq_iff_eq] at pass
  split at pass
  · rename_i e
    exact ⟨fun _ => atom_sound sc pass, fun ne => False.elim (ne e)⟩
  rename_i ne
  refine ⟨fun eq => False.elim (ne eq),fun _ => ?_⟩
  split at pass <;> try cases pass
  rename_i w ws act
  apply achieves (Q:=fun v => s.rank v < n) sc act (by simp [stage_sound sc a])
  intro u m
  have fall := every_mem pass u m
  cases z : s.atState c u <;> rw [z] at fall <;> try cases fall
  rw [stage_sound sc z]
  exact Nat.blt_eq.mp (Sx.ok.inj fall)

def Box.staged (b : Box) (f : Fairness) (r : Restriction) (j : JudgedTwo) : Bool :=
  j.form.conjuncts.all fun
    | .leadsTo (.atom _) (.atom y) => r.stages.any fun s =>
      (nth f.clauses s.clause).any (s.advance b f r j y)
    | _ => false

theorem stage_holds {t : TemporalContext} {a : MatchPlan}
    (basic : b.basic t.base j = true)
    (start : t.base.starts.all (b.initial r) = true)
    (tables : common t.base.prog t.fairness.table = common t.fairness.table t.base.prog)
    (ok : (b.next t.base).zipIdx.all (b.runAt r t.base t.fairness a) = true)
    (links : Aligned (b.next t.base) a.fuel (b.grouped t.fairness) a.links)
    (test : b.staged t.fairness r j = true) :
    (TwoContext.mk t [j]).Holds j := by
  obtain ⟨valid,edge⟩ := region_closed basic start tables ok links
  apply from_parts basic valid
  intro σ beh fair _ part m
  have pass := List.all_eq_true.mp test _ m
  split at pass <;> try contradiction
  rename_i x y
  obtain ⟨s,ms,h⟩ := List.any_eq_true.mp pass
  cases e : nth t.fairness.clauses s.clause <;> rw [e] at h <;> try contradiction
  rename_i k
  change s.advance b t.fairness r j y k = true at h
  have prog : Progress.Ranked t.base t.fairness k (b.region r) (fun v => s.rank v = 0) s.rank :=
    ⟨nth_mem e, fun _ i nz => ((advance_sound h i).2 nz).1,
      fun v i nz w hw => .inr ⟨valid.step v i w hw,edge v i w hw s ms nz⟩,
      fun _ i nz w _ takes => .inr (((advance_sound h i).2 nz).2 w takes)⟩
  intro n _ _
  obtain ⟨m,le,goal⟩ := prog.eventually beh.2 fair (valid.reached (Progress.behaves_reached beh n))
  exact ⟨m,le,(advance_sound h (valid.reached (Progress.behaves_reached beh m))).1 goal _⟩

/-- Each slice can have its own invariant. Only the set of starts changes.
The checked family must cover every original start. -/
def slice (t : TemporalContext) (b : Box) : TemporalContext :=
  {t with refined.steps.context.base.starts := t.base.starts.filter fun v => b.accepts blank (.val v)}

theorem by_cases_of_start {t : TemporalContext} {bs : List Box}
    (cover : t.base.starts.all (fun v => bs.any fun b => b.accepts blank (.val v)) = true)
    (each : ∀ b ∈ bs, (TwoContext.mk (slice t b) [j]).Holds j) :
    (TwoContext.mk t [j]).Holds j := by
  have reach : ∀ v, Reached t.base v → ∃ b ∈ bs, Reached (slice t b).base v := by
    intro v h
    induction h with
    | start m =>
      obtain ⟨b,mb,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover _ m)
      exact ⟨b,mb,.start (List.mem_filter.mpr ⟨m,ok⟩)⟩
    | step _ edge ih =>
      obtain ⟨b,mb,r⟩ := ih
      exact ⟨b,mb,.step r edge⟩
  constructor
  · intro v h
    obtain ⟨b,mb,r⟩ := reach v h
    have a := (each b mb).answers v r
    exact ⟨a.atoms,a.actions⟩
  · intro v h
    obtain ⟨b,mb,r⟩ := reach v h
    exact (each b mb).closed v r
  · intro σ beh fair
    obtain ⟨b,mb,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover _ beh.1)
    exact (each b mb).sat σ ⟨List.mem_filter.mpr ⟨beh.1,ok⟩,beh.2⟩ fair

end F0.V11.QInd
