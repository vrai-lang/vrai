import QGrouped

namespace F0.V11.QInd
open Sym

def Box.initial (b : Box) (r : Restriction) (v : V) : Bool :=
  (r.pairs.all (exclude blank (extract blank sameDepth b.shape (.val v)) []))

def Box.covered (b : Box) (j : JudgedTwo) : Bool :=
  j.form.conjuncts.all fun
  | .leadsTo (.atom x) (.atom y) =>
    b.forall fun c => (atom j x c b.shape).bind fun a => if a then .ok true else atom j y c b.shape
  | _ => false

variable {b : Box} {p : Program} {f : Fairness} {j : JudgedTwo} {r : Restriction} {a : MatchPlan}

theorem covered_sound {v x y} (h : b.covered j = true) (inside : b.Inside v)
    (m : Form.leadsTo (.atom x) (.atom y) ∈ j.form.conjuncts) :
    TrueAt j x v ∨ TrueAt j y v := by
  obtain ⟨ρ,sat,rfl⟩ := inside
  have pass := List.all_eq_true.mp h _ m
  simp only at pass
  obtain ⟨c,sc,eq⟩ := verified sat pass
  cases e : atom j x c b.shape with
  | ok u =>
    rw [e,Sx.bind] at eq
    cases u
    · exact .inr (atom_sound sc eq)
    · exact .inl (atom_sound sc e)
  | _ => rw [e] at eq; cases eq

theorem region_closed (basic : b.basic p j = true)
    (start : p.starts.all (b.initial r) = true)
    (tables : common p.prog f.table = common f.table p.prog)
    (ok : (b.next p).zipIdx.all (b.runAt r p f a) = true)
    (links : Aligned (b.next p) a.fuel (b.grouped f) a.links) :
    Closed b p f (b.region r) ∧
    (∀ v, b.region r v → ∀ w ∈ p.edges v, Stable r.stages v w) := by
  simp only [Box.basic, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.all_eq_true] at basic
  obtain ⟨⟨⟨⟨⟨bound,term⟩,_⟩,init⟩,slots⟩,_⟩ := basic
  have edges : ∀ ρ, b.dom.Sat ρ → Free r.pairs ρ → ∃ ws,
      runs (Job.exec p.prog ρ) (b.next p) = .done ws false ∧ (∀ w ∈ ws, b.arrives r (b.shape.inst ρ) w) ∧
      p.edges (b.shape.inst ρ) = dedup ws := by
    intro ρ sat free
    obtain ⟨ws,ran,each⟩ := checked_next sat free ok
    refine ⟨ws,ran,each,?_⟩
    rw [Box.next,jobs_eq] at ran
    exact edges_eq ran (slots_defined sat bound slots) term
  have landing : ∀ v, b.region r v → ∀ w ∈ p.edges v, b.arrives r v w := by
    rintro _ ⟨ρ,sat,free,rfl⟩ w m
    obtain ⟨_,_,each,eq⟩ := edges ρ sat free
    rw [eq] at m
    exact each _ (mem_dedup.mp m)
  refine ⟨?_,fun v hv w hw => (landing v hv w hw).2⟩
  constructor
  · rintro _ ⟨ρ,sat,_,rfl⟩
    exact ⟨ρ,sat,rfl⟩
  · intro v m
    have sat := blank_sat (fun _ => v)
    obtain ⟨seat,fit⟩ := Bool.and_eq_true_iff.mp (init _ m)
    refine ⟨_, seats_sound sat seat, ?_, fits_sound sat fit⟩
    have empty : Free [] (fun _ => v) := by intro _ h; cases h
    exact fun x mx => exclude_sound sat empty (List.all_eq_true.mp (List.all_eq_true.mp start v m) x mx)
  · exact fun v hv w hw => (landing v hv w hw).1
  · rintro _ ⟨ρ,sat,free,rfl⟩ k m
    obtain ⟨ws,ran,_,eq⟩ := edges ρ sat free
    obtain ⟨us,action,each⟩ := checked_fair sat free tables ok links ran m
    rw [Box.fair,jobs_eq] at action
    unfold Fairness.changes
    rw [action, Run.whole, eq]
    exact ⟨_,rfl,fun w hw => mem_dedup.mpr (each w (List.mem_filter.mp hw).1)⟩

theorem region_holds {t : TemporalContext}
    (pre : b.setup t.base t.fairness j = true)
    (covered : b.covered j = true)
    (start : t.base.starts.all (b.initial r) = true)
    (tables : common t.base.prog t.fairness.table = common t.fairness.table t.base.prog)
    (ok : (b.next t.base).zipIdx.all (b.runAt r t.base t.fairness a) = true)
    (links : Aligned (b.next t.base) a.fuel (b.grouped t.fairness) a.links) :
    (TwoContext.mk t [j]).Holds j := by
  obtain ⟨valid,_⟩ := region_closed (Bool.and_eq_true_iff.mp pre).1 start tables ok links
  apply respond pre valid
  intro x y m v i _ _ w edge
  exact covered_sound covered (valid.inside (valid.step v i w edge)) m

end F0.V11.QInd
