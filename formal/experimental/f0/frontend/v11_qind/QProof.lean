import QCheck
import ProgressSchedule

namespace F0.V11.QInd
open Sym

theorem every_mem {α} {f : α → Sx Bool} :
    ∀ {xs}, every f xs = .ok true → ∀ x ∈ xs, f x = .ok true
  | [], _, _, m => by cases m
  | a :: xs, h, x, m => by
    rw [every] at h
    cases e : f a with
    | ok b =>
      cases b <;> simp only [e, Sx.bind, Bool.false_eq_true, ite_false, ite_true] at h
      · cases h
      · rcases List.mem_cons.mp m with rfl | m
        · exact e
        · exact every_mem h x m
    | _ => rw [e] at h; cases h

theorem after_sound {p j c post ρ} {Q : V → Prop} (sat : Cube.Sat c ρ)
    (h : after p j c post = .ok true)
    (post_ok : ∀ w, post w = .ok true → Q (w.inst ρ)) : Good (j.exec p ρ) Q := by
  unfold after at h
  split at h <;> try contradiction
  rename_i ws run_
  refine ⟨_, Job.exactly sat run_, ?_⟩
  rw [insts_map]
  intro v m
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp m
  exact post_ok _ (every_mem h w hw)

theorem member_of_runs {α} {f : α → Run} {x us v} (found : f x = .done us false) (mem : v ∈ us) :
    ∀ {xs ws}, runs f xs = .done ws false → x ∈ xs → v ∈ ws
  | [], _, _, h => by cases h
  | a :: xs, _, h, m => by
    rw [runs] at h
    cases ea : f a <;> cases eb : runs f xs <;> simp only [ea, eb, Run.join] at h <;> try contradiction
    rename_i as fa bs fb
    cases fa <;> cases fb <;> cases h
    rcases List.mem_cons.mp m with rfl | m
    · cases found.symm.trans ea
      exact List.mem_append_left _ mem
    · exact List.mem_append_right _ (member_of_runs found mem eb m)

theorem finds_sound {p js c ρ w ws} (sat : Cube.Sat c ρ)
    (ran : runs (Job.exec p ρ) js = .done ws false) (h : finds p js c w = true) : w.inst ρ ∈ ws := by
  obtain ⟨j, m, ok⟩ := List.any_eq_true.mp h
  split at ok <;> try contradiction
  rename_i us some_
  obtain ⟨u, inside, eq⟩ := List.any_eq_true.mp ok
  apply member_of_runs (Job.exactly sat some_) _ ran m
  rw [insts_map, ← equal_sound sat eq]
  exact List.mem_map_of_mem inside

theorem bool_result {p c n env e ρ b} (sat : Cube.Sat c ρ)
    (h : (sev p c n env e).bind (Sv.truth c) = .ok b) :
    eval p n (env.map (Sv.inst ρ)) e = .ok (.bool b) := by
  cases a : sev p c n env e <;> rw [a] at h <;> try cases h
  rename_i s
  rw [sev_ok sat a, truth_sound (s := s) sat h]

theorem defined_some {x} (h : defined x = .ok true) : ∃ b, x = .ok b := by
  cases x with
  | ok b => exact ⟨_, rfl⟩
  | _ => cases h

theorem atom_sound {j i c v ρ b} (sat : Cube.Sat c ρ) (h : atom j i c v = .ok b) (w : V) :
    j.truth i (.list [v.inst ρ, w]) = .ok b := by
  unfold atom at h
  split at h <;> try contradiction
  rename_i e args at_
  have val := bool_result sat h
  simp [Function.comp_def, Sv.inst] at val
  simp only [JudgedTwo.truth, at_, AtomTwo.truth, AtomTwo.value, List.cons_append, List.nil_append, val]

section
variable {b : Box} {p : Program} {f : Fairness} {j : JudgedTwo}

theorem slots_defined {ρ} (sat : b.dom.Sat ρ) (bound : p.bounded = false)
    (ok : ∀ i ∈ p.invariants, b.slot p i = true) :
    (p.slots (b.shape.inst ρ)).find? SourceSem.isGap = none := by
  apply List.find?_eq_none.mpr
  intro a m
  simp only [Program.slots, bound, Bool.false_eq_true, ite_false, List.nil_append, List.mem_map] at m
  obtain ⟨i, mi, rfl⟩ := m
  obtain ⟨c, sat', pass⟩ := verified sat (ok i mi)
  have result : ∃ v, eval p.prog budget [b.shape.inst ρ] (.call i [.var 0]) = .ok (.bool v) := by
    dsimp only at pass
    split at pass
    · rename_i typed
      exact Typed.bool_gives (Typed.sound sat' typed)
    · obtain ⟨v, test⟩ := defined_some pass
      exact ⟨v,bool_result sat' test⟩
  obtain ⟨v, val⟩ := result
  have same : eval p.prog budget [] (.call i [.lit (b.shape.inst ρ)]) =
      eval p.prog budget [b.shape.inst ρ] (.call i [.var 0]) := by
    rw [show budget = budget - 2 + 2 from rfl]
    rfl
  rw [same, val]
  cases v <;> simp [predOf, SourceSem.isGap]

theorem edges_eq {v ws} (step : p.transition v = .done ws false)
    (slots : (p.slots v).find? SourceSem.isGap = none) (term : p.terminal = none) :
    p.edges v = dedup ws := by
  unfold Program.edges Program.look
  simp only [step, slots, Bool.false_eq_true, ite_false, term]
  cases SourceSem.firstIndex (· == .verdict .faults) 0 (p.slots v) <;> try rfl
  cases SourceSem.firstIndex (· == .verdict .fails) 0 (p.slots v) <;> rfl

structure Valid (b : Box) (p : Program) (f : Fairness) : Prop where
  starts : ∀ v ∈ p.starts, b.Inside v
  edges : ∀ ρ, b.dom.Sat ρ → ∃ ws, runs (Job.exec p.prog ρ) (b.next p) = .done ws false ∧
      (∀ w ∈ ws, b.Inside w) ∧ p.edges (b.shape.inst ρ) = dedup ws
  acts : ∀ v, b.Inside v → ∀ k ∈ f.clauses, ∃ ws, f.changes k v = .ok ws ∧ ∀ w ∈ ws, w ∈ p.edges v

/-- A checked landing for each real outcome of each branch. -/
def Completed (b : Box) (p : Program) (j : JudgedTwo) (e : Extra) (table : Prog) : Prop :=
  ∀ ρ, b.dom.Sat ρ → ∀ t ∈ b.next p, Good (t.exec table ρ) fun v =>
    ∃ c w, Cube.Sat c ρ ∧ b.landing j e c w = .ok true ∧ w.inst ρ = v

theorem completed {e : Extra} (ok : ∀ t ∈ b.next p, b.kept p j e t = true) :
    Completed b p j e p.prog := by
  intro ρ sat t mem
  obtain ⟨c, sc, pass⟩ := verified sat (ok _ mem)
  exact after_sound sc pass fun w h => ⟨c,w,sc,h,rfl⟩

def Legal (b : Box) (p : Program) (f : Fairness) (t : Job) : Prop :=
  ∀ ρ, b.dom.Sat ρ → ∀ ws, runs (Job.exec p.prog ρ) (b.next p) = .done ws false →
    Good (t.exec f.table ρ) (fun w => b.shape.inst ρ = w ∨ w ∈ ws)

theorem legal_of_check {e x} (h : b.legal p f e x = true) : Legal b p f x.2 := by
  intro ρ sat ws ran
  obtain ⟨c, sc, pass⟩ := verified sat h
  apply after_sound sc pass
  intro w ok
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Sx.ok.inj ok)).1 with same | found
  · exact .inl (equal_sound sc same)
  · exact .inr (finds_sound sc ran found)

theorem valid_of_jobs {e : Extra} (ok : b.basic p j = true)
    (done_ : Completed b p j e p.prog) (legal : ∀ t ∈ b.fairJobs f, Legal b p f t.2) : Valid b p f := by
  simp only [Box.basic, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨bound, term⟩, _⟩, init⟩, slots⟩, _⟩ := ok
  have step : ∀ ρ, b.dom.Sat ρ → ∃ ws, runs (Job.exec p.prog ρ) (b.next p) = .done ws false ∧
      (∀ w ∈ ws, b.Inside w) ∧ p.edges (b.shape.inst ρ) = dedup ws := by
    intro ρ sat
    have good : Good (runs (Job.exec p.prog ρ) (b.next p)) b.Inside := by
      apply good_runs
      intro t mem
      apply (done_ ρ sat t mem).mono
      rintro _ ⟨c,w,sc,h,rfl⟩
      exact Box.accepts_sound sc (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Sx.ok.inj h)).1).1
    obtain ⟨ws, ran, each⟩ := good
    refine ⟨ws, ran, each, ?_⟩
    rw [Box.next, jobs_eq] at ran
    exact edges_eq ran (slots_defined sat bound slots) term
  constructor
  · intro v m
    exact Box.accepts_sound (w := .val v) (blank_sat (fun _ => v)) (init _ m)
  · exact step
  · rintro _ ⟨ρ, sat, rfl⟩ k m
    obtain ⟨ws, ran, _, eq⟩ := step ρ sat
    have good : Good (runs (Job.exec f.table ρ) (b.fair f k)) (fun w => b.shape.inst ρ = w ∨ w ∈ ws) := by
      apply good_runs
      intro t mem
      exact legal (k,t) (List.mem_flatMap.mpr ⟨k,m,List.mem_map_of_mem mem⟩) ρ sat ws ran
    obtain ⟨us, action, each⟩ := good
    rw [Box.fair, jobs_eq] at action
    unfold Fairness.changes
    rw [action, Run.whole, eq]
    refine ⟨_, rfl, ?_⟩
    intro w hw
    obtain ⟨mem, changed⟩ := List.mem_filter.mp hw
    apply mem_dedup.mpr
    exact (each _ mem).resolve_left fun same => by rw [same_iff.mpr same] at changed; cases changed

theorem ready_sound {e : Extra} (ok : b.basic p j = true)
    (post : (b.next p).all (b.kept p j e) = true)
    (actions : (b.fairJobs f).all (b.legal p f e) = true) : Valid b p f :=
  valid_of_jobs ok (completed (List.all_eq_true.mp post))
    fun t mem => legal_of_check (List.all_eq_true.mp actions t mem)

theorem Valid.step (h : Valid b p f) : ∀ v, b.Inside v → ∀ w ∈ p.edges v, b.Inside w := by
  rintro _ ⟨ρ, sat, rfl⟩ w m
  obtain ⟨_, _, each, eq⟩ := h.edges ρ sat
  rw [eq] at m
  exact each _ (mem_dedup.mp m)

/-- A proof may strengthen the state shape with additional invariants. The
strengthened region must still admit a fair continuation at every state. -/
structure Closed (b : Box) (p : Program) (f : Fairness) (I : V → Prop) : Prop where
  inside : ∀ {v}, I v → b.Inside v
  starts : ∀ v ∈ p.starts, I v
  step : ∀ v, I v → ∀ w ∈ p.edges v, I w
  acts : ∀ v, I v → ∀ k ∈ f.clauses, ∃ ws, f.changes k v = .ok ws ∧ ∀ w ∈ ws, w ∈ p.edges v

theorem Valid.closed (h : Valid b p f) : Closed b p f b.Inside :=
  ⟨id,h.starts,h.step,h.acts⟩

variable {I : V → Prop}

theorem Closed.reached (h : Closed b p f I) {v} (r : Reached p v) : I v := by
  induction r with
  | start m => exact h.starts _ m
  | step _ m ih => exact h.step _ ih _ m

theorem Valid.reached (h : Valid b p f) {v} (r : Reached p v) : b.Inside v :=
  h.closed.reached r

theorem Closed.continues (h : Closed b p f I) {v} (i : I v) : Progress.Continues p f v := by
  apply Progress.serves (I := I) _ _ h.step i
  · intro v inside k m
    obtain ⟨ws, ran, _⟩ := h.acts v inside k m
    exact ⟨_, ran⟩
  · rintro v inside k m w ⟨_, ran, mem⟩
    obtain ⟨_, eq, edge⟩ := h.acts v inside k m
    cases eq.symm.trans ran
    exact edge _ mem

/-- Source-state atoms alone occur in a response checked here. -/
def TrueAt (j : JudgedTwo) (i : Nat) (v : V) : Prop :=
  ∀ w, j.truth i (.list [v, w]) = .ok true

theorem framed_sound {c ρ i v w} (sat : Cube.Sat c ρ) (ok : framed j i c v w = true)
    (src : TrueAt j i (v.inst ρ)) : TrueAt j i (w.inst ρ) := by
  unfold framed at ok
  split at ok <;> try contradiction
  rename_i op es args at_
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i xs ys a b
  have eq : insts ρ xs = insts ρ ys := V.list.inj (equal_sound sat ok)
  have inputs := fun u => evals_agrees (es := es) fun e =>
    sev_agrees (p:=j.table) (n:=budget-1) (env:=u :: args.map Sv.val) (e:=e) sat
  have x := inputs v
  have y := inputs w
  rw [a] at x
  rw [b] at y
  have same : evals (eval j.table (budget-1) (v.inst ρ :: args)) es =
      evals (eval j.table (budget-1) (w.inst ρ :: args)) es := by
    simp [Function.comp_def,Sv.inst] at x y
    exact x.trans (congrArg SourceSem.Res.ok eq |>.trans y.symm)
  have value : eval j.table budget (v.inst ρ :: args) (.op op es) =
      eval j.table budget (w.inst ρ :: args) (.op op es) := by
    change (evals (eval j.table (budget-1) _) es).bind (apply op) =
      (evals (eval j.table (budget-1) _) es).bind (apply op)
    rw [same]
  intro u
  specialize src u
  simp only [JudgedTwo.truth,at_,AtomTwo.truth,AtomTwo.value,List.cons_append,List.nil_append,value] at src ⊢
  exact src

theorem pending {ρ r c test} (sat : Cube.Sat c ρ) (a : TrueAt j r.src (b.shape.inst ρ))
    (z : ¬ TrueAt j r.dst (b.shape.inst ρ)) (ok : whenPending b j r c test = .ok true) :
    test () = .ok true := by
  unfold whenPending at ok
  cases e : atom j r.src c b.shape with
  | ok x =>
    rw [e, Sx.bind] at ok
    have tr : x = true := by
      have eq := (atom_sound sat e default).symm.trans (a default)
      cases eq; rfl
    subst x
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at ok
    cases u : atom j r.dst c b.shape with
    | ok y =>
      rw [u, Sx.bind] at ok
      cases y
      · exact ok
      · exact False.elim (z (atom_sound sat u))
    | _ => rw [u] at ok; cases ok
  | _ => rw [e] at ok; cases ok

theorem achieves {c ρ w ws} {k : Clause} {Q : V → Prop} (sc : Cube.Sat c ρ)
    (act : (sinterp f.table c budget).rn [b.shape] (.call k.act [.var 0]) = .done (w :: ws) false)
    (z : ¬ Q (b.shape.inst ρ)) (goal : ∀ u ∈ w :: ws, Q (u.inst ρ)) :
    Progress.Enabled f k (b.shape.inst ρ) ∧ ∀ v, f.Takes k (b.shape.inst ρ) v → Q v := by
  have ran := (mirror (p := f.table) sc budget).rn [b.shape] (.call k.act [.var 0])
  rw [act] at ran
  have eq : run f.table budget [] (.call k.act [.lit (b.shape.inst ρ)]) = .done (insts ρ (w :: ws)) false := by
    change run f.table budget [b.shape.inst ρ] (.call k.act [.var 0]) = _ at ran
    rw [show budget = budget - 2 + 2 from rfl] at ran ⊢
    exact ran
  have changed : (b.shape.inst ρ).same (w.inst ρ) = false := by
    cases h : (b.shape.inst ρ).same (w.inst ρ) with
    | false => rfl
    | true => exact False.elim (z ((same_iff.mp h).symm ▸ goal w List.mem_cons_self))
  constructor
  · unfold Progress.Enabled Fairness.changes
    simp only [eq, Run.whole, insts, List.filter_cons, changed, Bool.not_false, ite_true]
    exact ⟨_, _, rfl⟩
  · rintro v ⟨vs, takes, m⟩
    unfold Fairness.changes at takes
    rw [eq, Run.whole] at takes
    cases takes
    have mem := (List.mem_filter.mp m).1
    rw [insts_map] at mem
    obtain ⟨_, hu, rfl⟩ := List.mem_map.mp mem
    exact goal _ hu

theorem finish_sound {r : Response} {k v}
    (ok : b.finish f j r k = true) (inside : b.Inside v)
    (a : TrueAt j r.src v) (z : ¬ TrueAt j r.dst v) :
    Progress.Enabled f k v ∧ ∀ w, f.Takes k v w → TrueAt j r.dst w := by
  obtain ⟨ρ, sat, rfl⟩ := inside
  obtain ⟨c, sc, pass⟩ := verified sat ok
  have done_ := pending sc a z pass
  split at done_ <;> try contradiction
  case h_3 => cases done_
  rename_i w ws act
  exact achieves sc act z fun u m => atom_sound sc (every_mem done_ u m)

theorem preserve_sound {e : Extra} {r : Response} {v} (valid : Valid b p f)
    (part : Form.leadsTo (.atom r.src) (.atom r.dst) ∈ j.form.conjuncts)
    (ok : Completed b p j e p.prog)
    (inside : b.Inside v) (a : TrueAt j r.src v) (z : ¬ TrueAt j r.dst v) :
    ∀ w ∈ p.edges v, TrueAt j r.src w ∨ TrueAt j r.dst w := by
  obtain ⟨ρ, sat, rfl⟩ := inside
  obtain ⟨_, ran, _, eq⟩ := valid.edges ρ sat
  have all : Good (runs (Job.exec p.prog ρ) (b.next p)) (fun w => TrueAt j r.src w ∨ TrueAt j r.dst w) := by
    apply good_runs
    intro t m
    apply (ok ρ sat t m).mono
    rintro _ ⟨c,w,sc,edge,rfl⟩
    have all := (Bool.and_eq_true_iff.mp (Sx.ok.inj edge)).2
    have post : b.preserve j c w r = true := List.all_eq_true.mp all _ part
    rcases Bool.or_eq_true_iff.mp post with frame | checked
    · exact .inl (framed_sound sc frame a)
    obtain ⟨d, sd, yes⟩ := verified sc checked
    have h := pending sd a z yes
    cases e : atom j r.src d w with
    | ok x =>
      rw [e, Sx.bind] at h
      cases x
      · exact .inr (atom_sound sd h)
      · exact .inl (atom_sound sd e)
    | _ => rw [e] at h; cases h
  obtain ⟨ws, e, each⟩ := all
  cases e.symm.trans ran
  rw [eq]
  exact fun w m => each w (mem_dedup.mp m)

theorem response_sound {r : Response} (valid : Closed b p f I)
    (keep : ∀ {v}, I v → TrueAt j r.src v → ¬ TrueAt j r.dst v →
      ∀ w ∈ p.edges v, TrueAt j r.src w ∨ TrueAt j r.dst w)
    (some_ : f.clauses.any (b.finish f j r) = true)
    {σ} (beh : p.Behaves σ) (fair : f.Fair σ) {n} (a : TrueAt j r.src (σ n)) :
    ∃ m, n ≤ m ∧ TrueAt j r.dst (σ m) := by
  obtain ⟨k, mem, finish⟩ := List.any_eq_true.mp some_
  have progress : Progress.Ranked p f k (fun v => I v ∧ TrueAt j r.src v)
      (TrueAt j r.dst) (fun _ => 0) := by
    refine ⟨mem, fun v i z => (finish_sound finish (valid.inside i.1) i.2 z).1, ?_, ?_⟩
    · intro v i z w step
      rcases keep i.1 i.2 z w step with keep | done_
      · exact .inr ⟨⟨valid.step v i.1 w step, keep⟩, Nat.le_refl _⟩
      · exact .inl done_
    · exact fun v i z w _ takes => .inl ((finish_sound finish (valid.inside i.1) i.2 z).2 w takes)
  exact progress.eventually beh.2 fair ⟨valid.reached (Progress.behaves_reached beh n), a⟩

theorem mem_atom {x y : Nat} : ∀ {q : Form Nat},
    Form.leadsTo (.atom x) (.atom y) ∈ q.conjuncts → x ∈ q.atoms
  | .and p q, h => by
    rw [Form.conjuncts] at h
    rw [Form.atoms, List.mem_append]
    exact (List.mem_append.mp h).imp mem_atom mem_atom
  | .atom _, h | .not _, h | .or _ _, h | .implies _ _, h | .always _, h | .eventually _, h =>
    by simp [Form.conjuncts] at h
  | .leadsTo _ _, h => by
    change _ ∈ [_] at h
    cases List.mem_singleton.mp h
    simp [Form.atoms]

theorem from_parts {t : TemporalContext} (head : b.basic t.base j = true)
    (valid : Closed b t.base t.fairness I)
    (sat : ∀ σ, t.base.Behaves σ → t.fairness.Fair σ →
      (∀ v, Reached t.base v → ∀ i ∈ j.form.atoms, ∃ x, ∀ w, j.truth i (.list [v,w]) = .ok x) →
      ∀ part ∈ j.form.conjuncts, part.Sat (fun i h => j.truth i h = .ok true) (history σ) 0) :
    (TwoContext.mk t [j]).Holds j := by
  obtain ⟨_, atoms⟩ := Bool.and_eq_true_iff.mp head
  have answers : ∀ v, Reached t.base v → ∀ i ∈ j.form.atoms, ∃ x, ∀ w, j.truth i (.list [v,w]) = .ok x := by
    intro v reach i mi
    obtain ⟨ρ, sat, rfl⟩ := valid.inside (valid.reached reach)
    obtain ⟨_, sc, pass⟩ := verified sat (List.all_eq_true.mp atoms _ mi)
    obtain ⟨x, hx⟩ := defined_some pass
    exact ⟨x, atom_sound sc hx⟩
  constructor
  · intro v reach
    constructor
    · intro w _ i mi
      obtain ⟨x, hx⟩ := answers v reach i mi
      exact ⟨_, hx w⟩
    · intro k m
      obtain ⟨_, eq, _⟩ := valid.acts v (valid.reached reach) k m
      exact ⟨_, eq⟩
  · exact fun _ reach => valid.continues (valid.reached reach)
  · intro σ beh fair
    apply Form.sat_conjuncts.mpr
    intro part mem
    exact sat σ beh fair answers part mem

theorem respond {t : TemporalContext} (pre : b.setup t.base t.fairness j = true)
    (valid : Closed b t.base t.fairness I)
    (keep : ∀ {x y}, Form.leadsTo (.atom x) (.atom y) ∈ j.form.conjuncts →
      ∀ {v}, I v → TrueAt j x v → ¬ TrueAt j y v →
      ∀ w ∈ t.base.edges v, TrueAt j x w ∨ TrueAt j y w) :
    (TwoContext.mk t [j]).Holds j := by
  obtain ⟨head, forms⟩ := Bool.and_eq_true_iff.mp pre
  apply from_parts head valid
  intro σ beh fair answers part mem
  have pass := List.all_eq_true.mp forms part mem
  split at pass <;> try contradiction
  rename_i x y
  intro n _ a
  have mx := mem_atom (x := x) (y := y) mem
  obtain ⟨_, value⟩ := answers _ (Progress.behaves_reached beh n) x mx
  have same := (value (σ (n+1))).symm.trans a
  cases same
  obtain ⟨m, le, goal⟩ := response_sound (r := ⟨x,y⟩) valid (keep mem) pass beh fair (n := n) value
  exact ⟨m, le, goal _⟩

theorem holds_of_jobs {t : TemporalContext} (pre : b.setup t.base t.fairness j = true)
    (all : Completed b t.base j direct t.base.prog)
    (legal : ∀ x ∈ b.fairJobs t.fairness, Legal b t.base t.fairness x.2) :
    (TwoContext.mk t [j]).Holds j := by
  have head := (Bool.and_eq_true_iff.mp pre).1
  have valid := valid_of_jobs head all legal
  apply respond pre valid.closed
  intro x y m v i a z
  exact preserve_sound (r := ⟨x,y⟩) valid m all i a z

theorem holds {t : TemporalContext} (ok : b.check t.base t.fairness j = true) : (TwoContext.mk t [j]).Holds j := by
  obtain ⟨left, legal⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨pre, all⟩ := Bool.and_eq_true_iff.mp left
  exact holds_of_jobs pre (completed (List.all_eq_true.mp all))
    fun x mem => legal_of_check (List.all_eq_true.mp legal x mem)

end
end F0.V11.QInd

namespace F0.V11.QInd

/-- Check jobs in separate declarations so the kernel can free its reduction
cache. The last index must exhaust the list. -/
theorem check_cons {α : Type} {xs : List α} {test : α → Bool} {n : Nat}
    (hd : ((xs.drop n).head?.map test).getD false = true)
    (tl : (xs.drop (n+1)).all test = true) : (xs.drop n).all test = true := by
  rw [← List.drop_drop] at tl
  generalize xs.drop n = remaining at *
  cases remaining with
  | nil => rfl
  | cons x ys => exact Bool.and_eq_true_iff.mpr ⟨hd, tl⟩

end F0.V11.QInd
