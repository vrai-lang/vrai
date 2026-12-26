import SuffixRead
import FilterCheck

namespace F0.V11.Progress.Suffix
open F0.V11.Sym

/-- Keep the constraints on the source even when the action table changes.
The hint table here is exactly the program defining the constraints. -/
def constrained (c : Context) (h : Hint) : Hint :=
  { Filter.bare h with q := c.base.prog, preds := c.filters.map fun k => (.hint, k.pred) }

theorem constrained_hint (c : Context) (h : Hint) :
    hinted (Filter.raw c) (constrained c h) = true := by
  simp [hinted, Filter.raw, constrained, List.all_eq_true, Table.same]

theorem constrained_inside {c h vs} (cov : Filter.Covered c vs h) (v)
    (reach : (Loads.startAt c vs).Within v) : Inside (Filter.raw c) (constrained c h) v := by
  refine ⟨(cov.inv v reach).1, fun a mem => ?_⟩
  obtain ⟨k, m, rfl⟩ := List.mem_map.mp mem
  have ok : c.lets none v = .ok true := lets_starts.symm.trans (within_lets reach)
  exact tests_of_admits (T := tables c.base.prog h) rfl (Context.lets_none.symm.trans ok) k m

/-- Run the two actions independently at the *same* symbolic state.
The singleton arm puts both calls at exactly `budget`. -/
def cross (a b : Clause) : Act :=
  .bind (.arms [.call a.act [.var 0]])
    (.bind (.call b.act [.var 1]) (.ret (.con 0 [.var 1, .var 0])))

private theorem product {f : V → Run} {ys : List V}
    (row : ∀ x, f x = .done (ys.map fun y => .con 0 [x, y]) false) :
    ∀ xs, runs f xs = .done (xs.flatMap fun x => ys.map fun y => .con 0 [x, y]) false
  | [] => rfl
  | x :: xs => by rw [runs, row, product row, List.flatMap_cons]; rfl

theorem cross_run {p : Prog} {v xs ys} {a b : Clause}
    (left : run p budget [v] (.call a.act [.var 0]) = .done xs false)
    (right : run p budget [v] (.call b.act [.var 0]) = .done ys false) :
    run p (budget + 2) [v] (cross a b) =
      .done (xs.flatMap fun x => ys.map fun y => .con 0 [x, y]) false := by
  let act := Act.bind (.call b.act [.var 1]) (.ret (.con 0 [.var 1, .var 0]))
  have row : ∀ x, run p (budget + 1) [x, v] act = .done (ys.map fun y => .con 0 [x, y]) false := by
    intro x
    have r : run p budget [x, v] (.call b.act [.var 1]) = .done ys false := right
    have one : ∀ y, run p budget [y, x, v] (.ret (.con 0 [.var 1, .var 0])) = .done [.con 0 [x, y]] false :=
      fun _ => rfl
    change rnBind (run p budget) [x, v] _ (run p budget [x, v] (.call b.act [.var 1])) = _
    rw [r]
    simp only [rnBind, runs_pairs one, Run.join, List.nil_append, Bool.or_false]
  have arm : run p (budget + 1) [v] (.arms [.call a.act [.var 0]]) = .done xs false := by
    change (run p budget [v] (.call a.act [.var 0])).join (.done [] false) = _
    rw [left, Run.join, List.append_nil, Bool.or_false]
  change rnBind (run p (budget + 1)) [v] act (run p (budget + 1) [v] (.arms [.call a.act [.var 0]])) = _
  rw [arm]
  simp only [rnBind, product (f := fun w => run p (budget + 1) [w, v] act) row, Run.join, List.nil_append, Bool.or_false]

def apart (a b : Sv) (x : Ctx) (_ : Unit) : Bool := differ x.cube a b

def separateTask (c : Context) (h : Hint) (r : Fairness) (a b : Clause) : Task Unit :=
  let T := views r.table h r.table
  ⟨T, source (Filter.raw c) h, budget + 2, [h.shape], cross a b, pairGoal T apart⟩

/-- Even unused conjuncts need fault-free actions. -/
def definedTask (c : Context) (h : Hint) (r : Fairness) (k : Clause) : Task Unit :=
  let T := views r.table h r.table
  ⟨T, source (Filter.raw c) h, budget + 1, [h.shape], paired k.act, pairGoal T (fun _ _ _ _ => true)⟩

def canMove (T : Tables) (f : Fairness) (i : Nat) (s : Sv) (x : Ctx) (t : Filter.First) : Bool :=
  f.clauses.any fun k => Filter.first T f k ⟨none, .atom i, true⟩ s x t

/-- Keep the proved state predicates whose program is unchanged when we
switch to the property's atom table. -/
def retained (h : Hint) : Hint :=
  { Filter.bare h with preds := h.preds.filter (·.1.same .hint) }

private theorem retained_valid {c h vs v} (cov : Filter.Covered c vs h) (prog : Prog)
    (w : (Loads.startAt c vs).Within v) :
    ∃ ρ, h.shape.inst ρ = v ∧ (source c (retained h)).Valid (views c.base.prog (retained h) prog) ρ := by
  obtain ⟨⟨_, sat, rfl⟩, preds⟩ := cov.inv v w
  have ok : c.lets none _ = .ok true := lets_starts.symm.trans (within_lets w)
  let a := { retained h with steps := prog }
  obtain ⟨ρ, sat, e⟩ := room_sat (h := a) sat
  have keep : c.lets none (a.shape.inst ρ) = .ok true := e.symm ▸ (show c.lets none _ = .ok true from ok)
  refine ⟨ρ, e, source_valid (h := a) sat keep ?_⟩
  rintro ⟨tb, n⟩ m
  obtain ⟨mem, same⟩ := List.mem_filter.mp m
  have hint := table_same same
  dsimp only at hint
  subst hint
  rw [e]
  simpa only [Tests, tables, a, retained, Filter.bare] using preds (.hint, n) mem

def readyTask (c : Context) (h : Hint) (f : Fairness) (j : JudgedT) (i : Nat) : Task Filter.First :=
  let T := views c.base.prog h j.table
  ⟨T, source c h, budget, [h.shape], .ret (.var 0), oneGoal T (canMove T f i)⟩

variable {c : Context} {h : Hint} {vs : List V} {f r : Fairness} {j : JudgedT} {i : Nat}

theorem defined (cov : Filter.Covered c vs h) {k : Clause} {t}
    (ok : Done (definedTask c (Filter.bare h) r k) t) : Filter.Runs c vs r k := by
  intro v reach
  have inv : Inside (Filter.raw c) (Filter.bare h) v := ⟨(cov.inv _ reach).1, fun _ m => by cases m⟩
  obtain ⟨ws, ran, _⟩ := pair_sound (c := Filter.raw c) (h := Filter.bare h) rfl inv
    (P := fun _ _ => True) (fun _ _ => trivial) ok
  exact ⟨ws, ran⟩

theorem separate (cov : Filter.Covered c vs h)
    (runs : ∀ k ∈ r.clauses, Filter.Runs c vs r k)
    {a b : Clause} (ma : a ∈ r.clauses) (mb : b ∈ r.clauses) {t}
    (ok : Done (separateTask c (Filter.bare h) r a b) t) :
    Separate (Loads.startAt c vs) r := by
  refine ⟨a, ma, b, mb, fun v reach w _ left right => ?_⟩
  have inv : Inside (Filter.raw c) (Filter.bare h) v := ⟨(cov.inv _ reach).1, fun _ m => by cases m⟩
  obtain ⟨ρ, rfl, valid⟩ := inside_valid (c := Filter.raw c) (h := Filter.bare h)
    (m := r.table) (s := r.table) rfl inv
  obtain ⟨xs, rx⟩ := runs a ma _ reach
  obtain ⟨ys, ry⟩ := runs b mb _ reach
  obtain ⟨us, ran, clean⟩ := done_sound ok
    (pairGoal_sound (P := fun x y => x ≠ y) (fun v k => differ_sound v.sat k)) valid
  cases ran.symm.trans (cross_run (a := a) (b := b) rx ry)
  obtain ⟨_, _, _, eq, ne⟩ := clean (.con 0 [w, w])
    (List.mem_flatMap.mpr ⟨w, ((takes_of rx).mp left).1,
      List.mem_map.mpr ⟨w, ((takes_of ry).mp right).1, rfl⟩⟩)
  cases eq
  exact ne rfl

theorem ready (cov : Filter.Covered c vs h)
    (runs : ∀ k ∈ f.clauses, Filter.Runs c vs f k) {t}
    (ok : Done (readyTask c (retained h) f j i) t) :
    Covered (Loads.startAt c vs) f (At j (.atom i)) := by
  intro v reach
  obtain ⟨ρ, rfl, valid⟩ := retained_valid cov j.table reach
  let p := fun v => ∃ k ∈ f.clauses, Filter.Ready f k j ⟨none, .atom i, true⟩ v
  have sound : ∀ {s x t ρ}, x.Valid (views c.base.prog (retained h) j.table) ρ →
      canMove (views c.base.prog (retained h) j.table) f i s x t = true → p (s.inst ρ) := by
    intro s x t ρ v e
    obtain ⟨k, m, checked⟩ := List.any_eq_true.mp e
    exact ⟨k, m, Filter.first_sound rfl v checked⟩
  obtain ⟨us, ran, all⟩ := done_sound ok (oneGoal_sound (P := p) sound) valid
  have one : run c.base.prog budget [h.shape.inst ρ] (.ret (.var 0)) = .done [h.shape.inst ρ] false := rfl
  cases one.symm.trans ran
  obtain ⟨k, m, yes⟩ := all _ List.mem_cons_self
  rcases yes (by rintro _ ⟨⟩) with done | ⟨_, path⟩
  · exact .inl done
  refine .inr ⟨k, m, ?_⟩
  obtain ⟨ws, ran⟩ := runs k m _ reach
  obtain ⟨w, mem, ne⟩ := path ws false ran
  obtain ⟨us, took, elem⟩ := (takes_of (f := f) (l := k) ran (w := w)).mpr ⟨mem, ne⟩
  cases us with
  | nil => cases elem
  | cons => exact ⟨_, _, took⟩

end F0.V11.Progress.Suffix
