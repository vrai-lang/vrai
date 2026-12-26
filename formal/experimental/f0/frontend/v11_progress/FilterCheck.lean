import FilterTasks

namespace F0.V11.Progress.Filter
open F0.V11.Sym

variable {c : Context} {h : Hint} {f : Fairness} {l : Clause} {j : JudgedT}
variable {vs : List V}

structure Covered (c : Context) (vs : List V) (h : Hint) : Prop where
  inv : ∀ v, (Loads.startAt c vs).Within v → Inside c h v
  clean : ∀ v, (Loads.startAt c vs).Within v → ∃ ws, c.base.look v = .ok (ws, none)

theorem Covered.valid (cov : Covered c vs h) (prog : Prog) {v}
    (w : (Loads.startAt c vs).Within v) :
    ∃ ρ, h.shape.inst ρ = v ∧ (source c (bare h)).Valid (views c.base.prog (bare h) prog) ρ := by
  obtain ⟨⟨_, sat, rfl⟩, _⟩ := cov.inv v w
  have ok : c.lets none _ = .ok true := lets_starts.symm.trans (within_lets w)
  let a := { bare h with steps := prog }
  obtain ⟨ρ, sat, e⟩ := room_sat (h := a) sat
  have keep : c.lets none (a.shape.inst ρ) = .ok true := e.symm ▸ (show c.lets none _ = .ok true from ok)
  exact ⟨ρ, e, source_valid (h := a) sat keep (fun _ mem => by cases mem)⟩

theorem Covered.edges (cov : Covered c vs h) {v ws} (w : (Loads.startAt c vs).Within v)
    (ran : run c.base.prog budget [v] (.call c.base.next [.var 0]) = .done ws false) :
    (Loads.startAt c vs).base.edges v = dedup ws := by
  obtain ⟨us, look⟩ := cov.clean v w
  cases (transition_var.trans ran).symm.trans (look_clean look)
  exact edges_of look

def Runs (c : Context) (vs : List V) (f : Fairness) (l : Clause) : Prop :=
  ∀ v, (Loads.startAt c vs).Within v → ∃ ws, run f.table budget [v] (.call l.act [.var 0]) = .done ws false

theorem serviceWith (cov : Covered c vs h) (only : f.clauses = [l]) (states : c.steps = [])
    {a : Hint} (hintedAt : hinted (raw c) a = true)
    (inside : ∀ v, (Loads.startAt c vs).Within v → Inside (raw c) a v)
    {t u} (member : Done (serveTask (raw c) (bare h) f l) t)
    (admit : Done (permitTask c a f l) u) :
    Service (Loads.startAt c vs) f l ∧ Runs c vs f l := by
  have all : ∀ v, (Loads.startAt c vs).Within v → ∃ ws,
      run f.table budget [v] (.call l.act [.var 0]) = .done ws false ∧
      ∀ w ∈ ws, v ≠ w → (Loads.startAt c vs).Goes v w := by
    intro v reach
    have inv : Inside (raw c) (bare h) v := ⟨(cov.inv v reach).1, fun _ m => by cases m⟩
    have hint : hinted (raw c) (bare h) = true := rfl
    obtain ⟨ws, ran, all⟩ := pair_sound hint inv
      (P := fun v w => v = w ∨ Gives (run c.base.prog budget [v] (.call c.base.next [.var 0])) (· = w))
      (served_sound (c := raw c)) member
    obtain ⟨us, ran', allowed⟩ := pair_sound hintedAt (inside v reach)
      (P := fun v w => v = w ∨ c.lets (some v) w = .ok true)
      (admitted_sound rfl states) admit
    cases ran.symm.trans ran'
    refine ⟨_, ran, fun w mem ne => ⟨?_, lets_starts.trans ((allowed w mem).resolve_left ne)⟩⟩
    obtain ⟨xs, look⟩ := cov.clean v reach
    have next : run c.base.prog budget [v] (.call c.base.next [.var 0]) = .done xs false :=
      transition_var.symm.trans (look_clean look)
    obtain ⟨_, m, rfl⟩ := (all w mem).resolve_left ne xs false next
    rw [cov.edges reach next]
    exact mem_dedup.mpr m
  refine ⟨⟨only, ?_, ?_⟩, ?_⟩
  · intro v w
    obtain ⟨_, ran, _⟩ := all v w
    exact ⟨_, changes_of ran⟩
  · intro v w u take
    obtain ⟨_, ran, kept⟩ := all v w
    obtain ⟨m, ne⟩ := (takes_of ran).mp take
    exact ⟨kept u m ne, ne⟩
  · intro v w
    obtain ⟨_, ran, _⟩ := all v w
    exact ⟨_, ran⟩

theorem service (cov : Covered c vs h) (only : f.clauses = [l]) (states : c.steps = [])
    {t u} (member : Done (serveTask (raw c) (bare h) f l) t)
    (admit : Done (permitTask c (bare h) f l) u) :
    Service (Loads.startAt c vs) f l ∧ Runs c vs f l :=
  serviceWith (a := bare h) cov only states rfl
    (fun v w => ⟨(cov.inv v w).1, fun _ m => by cases m⟩) member admit

def Proved (c : Context) (h : Hint) (f : Fairness) (l : Clause) (j : JudgedT) : Prop :=
  ∃ r t u w, request j.form = some r ∧ Done (answerTask c (bare h) j) t ∧
    Done (firstTask c (bare h) f l j r) u ∧ Done (changeTask c (bare h) j r) w

theorem checked (cov : Covered c vs h) (serve : Service (Loads.startAt c vs) f l)
    (runs : Runs c vs f l) (proof : Proved c h f l j) :
    (∀ v, (Loads.startAt c vs).Within v → ∀ i ∈ j.form.atoms, ∃ b, j.truth i v = .ok b) ∧
    ∀ σ, (Loads.startAt c vs).Behavior σ → f.Fair σ → j.Sat σ := by
  obtain ⟨r, t, u, w, req, atoms, start, step⟩ := proof
  have ready : ∀ v, (Loads.startAt c vs).Within v → Ready f l j r v := by
    intro v reach
    obtain ⟨ρ, rfl, valid⟩ := cov.valid j.table reach
    obtain ⟨us, ran, all⟩ := done_sound start
      (oneGoal_sound (P := Ready f l j r) (first_sound rfl)) valid
    have one : run c.base.prog budget [h.shape.inst ρ] (.ret (.var 0)) = .done [h.shape.inst ρ] false := rfl
    cases one.symm.trans ran
    exact all _ List.mem_cons_self
  have keep : ∀ v, (Loads.startAt c vs).Within v → ∀ y, (Loads.startAt c vs).Goes v y → Keeps j r v y := by
    intro v reach y edge
    obtain ⟨ρ, rfl, valid⟩ := cov.valid j.table reach
    obtain ⟨us, ran, all⟩ := done_sound step
      (pairGoal_sound (P := Keeps j r) (change_sound rfl)) valid
    obtain ⟨ws, alone, rfl⟩ := paired_back (p := c.base.prog) ran
    have m := edge.1
    rw [cov.edges reach alone, mem_dedup] at m
    obtain ⟨_, a, b, e, k⟩ := all _ (List.mem_map_of_mem m)
    cases e
    exact k
  constructor
  · intro v reach
    obtain ⟨ρ, rfl, valid⟩ := cov.valid j.table reach
    obtain ⟨us, ran, all⟩ := done_sound atoms
      (oneGoal_sound (P := fun x => ∀ i ∈ j.form.atoms, ∃ b, j.truth i x = .ok b) (answered_sound rfl)) valid
    have one : run c.base.prog budget [h.shape.inst ρ] (.ret (.var 0)) = .done [h.shape.inst ρ] false := rfl
    cases one.symm.trans ran
    exact all _ List.mem_cons_self
  intro σ b fair
  have reaches (yes : r.reply = true) (n : Nat) (p : r.pending j (σ n)) :
      ∃ m, n ≤ m ∧ At j r.goal (σ m) := by
    refine responds (p := r.pending j) serve ?_ ?_ b fair n p
    · intro v reach given missed off
      obtain ⟨ws, ran⟩ := runs v reach
      obtain ⟨a, mem, ne⟩ := ((ready v reach given).resolve_left missed).2 ws false ran
      obtain ⟨_, took, m⟩ := (takes_of (f := f) (l := l) ran (w := a)).mpr ⟨mem, ne⟩
      cases took.symm.trans off
      cases m
    · intro v reach given missed a edge ne
      have k := (keep v reach a edge given ne).resolve_left fun h => missed h.2
      simpa only [Request.target, yes, ↓reduceIte] using k
  unfold request at req
  unfold JudgedT.Sat
  split at req <;> try contradiction
  all_goals split at req <;> try contradiction
  all_goals cases req; rename_i form still; rw [form]
  · intro n _ p
    obtain ⟨m, le, g⟩ := reaches rfl n (by rintro _ ⟨⟩; exact (at_run (Bool.and_eq_true_iff.mp still).1).mpr p)
    exact ⟨m, le, (at_run (Bool.and_eq_true_iff.mp still).2).mp g⟩
  · obtain ⟨m, le, g⟩ := reaches rfl 0 (by rintro _ ⟨⟩)
    exact ⟨m, le, (at_run still).mp g⟩
  · rename_i p q
    intro n _ given m le
    have st := Bool.and_eq_true_iff.mp still
    have all : ∀ i, n ≤ i → At j p (σ i) := by
      intro i hi
      induction hi with
      | refl => exact (at_run st.1).mpr given
      | @step i hi ih =>
        by_cases e : σ i = σ (i+1)
        · rw [← e]; exact ih
        · have edge := (b.step i).resolve_left (Ne.symm e)
          exact (keep _ (b.within i) _ edge (by rintro _ ⟨⟩; exact ih) e).resolve_left (by rintro ⟨⟨⟩, _⟩)
    exact (at_run st.2).mp ((ready _ (b.within m) (by rintro _ ⟨⟩; exact all m le)).resolve_right (by rintro ⟨⟨⟩, _⟩))

theorem proved {g m scope i} {frames cert pick subs t} {js : List JudgedT}
    (around : Loads.AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true)
    (asked : read g m = some (f, js)) (only : f.clauses = [l]) (states : c.steps = [])
    {u w} (member : Done (serveTask (raw c) (bare h) f l) u)
    (admit : Done (permitTask c (bare h) f l) w) (each : ∀ j ∈ js, Proved c h f l j) :
    Claim g m scope := by
  obtain ⟨vs, ran, _, bound, safe, inv⟩ := Sym.covers h around same starts body
  obtain ⟨_, ran', _, _, v, mem, ok⟩ := init_sound starts
  cases ran.symm.trans ran'
  have cov : Covered c vs h := ⟨inv, fun v reach => by
    obtain ⟨_, look, _⟩ := step_sound body (lets_starts.symm.trans (within_lets reach)) (inv v reach)
    exact ⟨_, look⟩⟩
  obtain ⟨s, runs⟩ := service cov only states member admit
  refine ⟨_, _, _, bound, safe, asked, ⟨v, ?_, lets_starts.trans ok⟩, ?_, ?_⟩
  · exact mem_compact.mpr mem
  · intro v w
    refine ⟨s.continues w, ?_, fun j m => (checked cov s runs (each j m)).1 v w⟩
    rw [only]
    exact fun k m => (List.mem_singleton.mp m).symm ▸ s.runs v w
  · exact fun σ b fair j m => (checked cov s runs (each j m)).2 σ b fair

end F0.V11.Progress.Filter
