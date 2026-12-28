import FamilySeen

/-!
# Availability tests on worker views

Removing workers can only remove members of a union of their local sets.
Taking the complement inside a fixed set reverses that direction. Intersecting
with a local set preserves it. A successful subset test against a growing
set therefore stays true. A failed test only needs to keep one owner.
-/

namespace F0.V11.Family
open SourceSem (Res)

variable [Elems]

/-- The union reads every row of one covered table. The record is bound
outside the collection, and the key is exactly the collection variable. -/
def coveredRead (Γ : List Sh) : Core → Bool
  | .op .get [.op (.proj j) [.var (i+1)], .var 0] =>
    match nth Γ i with
    | some (.data [row]) => match nth row j with
      | some (.covered _) => true
      | _ => false
    | _ => false
  | _ => false

/-- Does restriction preserve membership (`up`) or absence (`!up`)?
The other direction can need a witness. -/
def moves (fs : List Core) (s : Sh) : Nat → List Sh → Bool → Core → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, up, e => match e with
    | rowUnion b => (!up || (Nat.ble 6 n && coveredRead Γ b)) &&
        (Nat.ble 3 n && chk fs (n - 3) (.atom :: Γ) b (.set s))
    | .op .diff [a, b] => chk fs n Γ a (.set s) && moves fs s n Γ (!up) b
    | .op .inter [a, b] => moves fs s n Γ up a && chk fs n Γ b (.set s)
    | .call f es => match infs (inf n Γ) es, nth fs f with
      | some ss, some b => moves fs s n ss.reverse up b
      | _, _ => false
    | _ => false

namespace Availability

abbrev EvalView := List Nat → List V → Res V

variable {N : Nat} {Γ : List Sh} {env : List V} {a b : Res V} {f g : EvalView} {s : Sh} {up : Bool}

/-- With a successful collection, every view sees the indicated side of
membership. Keeping at most one owner makes either answer exact. -/
private inductive Change (N : Nat) (Γ : List Sh) (env : List V) (up : Bool) (a : Res V) (f : EvalView) : Prop
  | ok (xs : List V) (eq : a = .ok (.list xs))
      (all : ∀ is vs, Win N is → RelAll N is Γ env vs →
        ∃ ys, f is vs = .ok (.list ys) ∧ ∀ x, mem x xs = up → mem x ys = up)
      (one : ∀ x, Seen N Γ env (some 1) fun is vs =>
        ∃ ys, f is vs = .ok (.list ys) ∧ mem x ys = mem x xs)
  | failed (err : ∀ v, a ≠ .ok v)
      (one : Seen N Γ env (some 1) fun is vs => SameR (fun _ _ => False) a (f is vs))
  | impossible (no : ∀ is vs, Win N is → RelAll N is Γ env vs → False)

private def Local (N : Nat) (Γ : List Sh) (env : List V) (a : Res V) (f : EvalView) : Prop :=
  ∀ is vs, Win N is → RelAll N is Γ env vs → SameR (fun x y =>
    ∃ xs ys, x = .list xs ∧ y = .list ys ∧ ∀ v, mem v ys = mem v xs) a (f is vs)

private theorem local_of {k n e fs} {P : Nat → Prog} (T : Text P fs) (whole : s.whole = true)
    (h : chk fs n Γ e (.set s) = true) (le : n ≤ k) :
    Local N Γ env (eval (P N) k env (fill N e)) (fun is vs => eval (P is.length) k vs (fill is.length e)) := by
  intro is vs W R
  refine (chk_rel W (T.funcs _) (T.funcs _) h k le env vs R).mono ?_
  rintro _ _ ⟨xs, ys, rfl, rfl, a, b, r⟩
  exact ⟨xs, ys, rfl, rfl, fun v => (mem_same (fixed_mem W whole a.2 b.2 r v)).symm⟩

private theorem local_cases (h : Local N Γ env a f) :
    (∃ xs, a = .ok (.list xs) ∧ ∀ is vs, Win N is → RelAll N is Γ env vs →
      ∃ ys, f is vs = .ok (.list ys) ∧ ∀ x, mem x ys = mem x xs) ∨
    ((∀ v, a ≠ .ok v) ∧ ∀ is vs, Win N is → RelAll N is Γ env vs → SameR (fun _ _ => False) a (f is vs)) ∨
    (∀ is vs, Win N is → RelAll N is Γ env vs → False) := by
  cases a with
  | ok v =>
    by_cases yes : ∃ xs, v = .list xs
    · obtain ⟨xs, rfl⟩ := yes
      refine .inl ⟨xs, rfl, fun is vs W R => ?_⟩
      have h := h is vs W R
      cases eq : f is vs <;> rw [eq] at h <;> try exact h.elim
      obtain ⟨_, ys, e, rfl, all⟩ := h
      cases e
      exact ⟨_, rfl, all⟩
    · refine .inr (.inr fun is vs W R => ?_)
      have h := h is vs W R
      cases eq : f is vs <;> rw [eq] at h <;> try exact h.elim
      obtain ⟨_, _, e, _⟩ := h
      exact yes ⟨_, e⟩
  | fault | gap =>
    refine .inr (.inl ⟨by simp, fun is vs W R => ?_⟩)
    have h := h is vs W R
    cases eq : f is vs <;> rw [eq] at h <;> first | trivial | exact h.elim

private theorem eval_row {p : Prog} {i t fields j m k} {f : Nat → V}
    (e : nth env i = some (.con t fields)) (a : nth fields j = some (.list (tab N f)))
    (h : m < N) (le : 3 ≤ k) :
    eval p k (atomV m :: env) (fill N (.op .get [.op (.proj j) [.var (i+1)], .var 0])) = .ok (f m) := by
  obtain ⟨k, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  have var : ∀ n j, eval p (n + 1) (atomV m :: env) (.var j) = evLocal (atomV m :: env) j :=
    fun _ _ => rfl
  have proj : eval p (k + 2) (atomV m :: env) (.op (.proj j) [.var (i+1)]) = .ok (.list (tab N f)) := by
    change (evals (eval p (k+1) (atomV m :: env)) [.var (i+1)]).bind (apply (.proj j)) = _
    simp only [evals, var, evLocal, nth, e, Res.bind, apply, opProj, a]
  change (evals (eval p (k+2) (atomV m :: env)) [.op (.proj j) [.var (i+1)], .var 0]).bind (apply .get) = _
  simp only [evals, proj, var, evLocal, nth, Res.bind, apply, opListWith, tab_from,
    find_tab (Nat.zero_le m) (by omega : m < 0 + N)]
  rfl

private theorem kept_owner {p : Prog} {is vs k b} (W : Win N is) (R : RelAll N is Γ env vs)
    (cov : coveredRead Γ b = true) (le : 3 ≤ k) :
    let F := fun v => eval p k (v :: env) (fill N b)
    ∀ i, i < N → ∀ x, Owns F i x → ∃ j ∈ is, Owns F j x := by
  unfold coveredRead at cov
  split at cov <;> try cases cov
  split at cov <;> try cases cov
  rename_i row dataEq
  split at cov <;> try cases cov
  rename_i _ a
  obtain ⟨_, _, e, _, t, fields, _, rfl, rfl, r⟩ := relAll_nth R dataEq
  obtain ⟨_, _, a, _, cover, f, g, rfl, rfl, _⟩ := relAll_nth (relAt_one r) a
  dsimp only
  rintro i hi x ⟨xs, eq, m⟩
  have ex := (eval_row (p := p) e a hi le).symm.trans eq
  obtain ⟨j, hj, ys, eq', m'⟩ := cover f rfl i hi xs (by injection ex) x m
  exact ⟨j, hj, ys, (eval_row e a (W.small _ hj) le).trans (congrArg Res.ok eq'), m'⟩

private theorem change_rows {F : V → Res V} {G : List Nat → List V → V → Res V} (o : s.whole = true)
    (agree : ∀ is vs, Win N is → RelAll N is Γ env vs → RowsRel N is s F (G is vs))
    (keep : up = true → ∀ is vs, Win N is → RelAll N is Γ env vs →
      ∀ i, i < N → ∀ x, Owns F i x → ∃ j ∈ is, Owns F j x) :
    Change N Γ env up (rowSets N F) (fun is vs => rowSets is.length (G is vs)) := by
  rcases rows_cases (N := N) (f := F) with ⟨xs, all⟩ | ⟨bad, i, hi, _, stop⟩
  · have sub : ∀ is vs, Win N is → RelAll N is Γ env vs →
        ∃ ys, rowSets is.length (G is vs) = .ok (.list ys) ∧ ∀ x, mem x xs = false → mem x ys = false := by
      intro is vs W R
      obtain ⟨ys, e, own⟩ := all.view W o (agree _ _ W R)
      refine ⟨ys, e, fun x => ?_⟩
      simp only [← Bool.not_eq_true, mem_iff]
      intro no m
      obtain ⟨i, h, hx⟩ := (own x).mp m
      exact no ((all.mem x).mpr ⟨_, W.small i h, hx⟩)
    refine .ok xs all.eval ?_ fun x => ?_
    · cases up with
      | false => exact sub
      | true =>
        intro is vs W R
        obtain ⟨ys, e, own⟩ := all.view W o (agree _ _ W R)
        refine ⟨ys, e, fun x m => ?_⟩
        obtain ⟨i, hi, h⟩ := (all.mem x).mp (mem_iff.mp m)
        exact mem_iff.mpr ((own x).mpr (keep rfl is vs W R i hi x h))
    cases hx : mem x xs with
    | false =>
      refine .always fun is vs W R => ?_
      obtain ⟨ys, e, h⟩ := sub is vs W R
      exact ⟨ys, e, h x hx⟩
    | true =>
      obtain ⟨i, hi, hx⟩ := (all.mem x).mp (mem_iff.mp hx)
      refine ⟨1, [i], rfl, by simp [hi], fun is W kept vs R => ?_⟩
      obtain ⟨ys, e, own⟩ := all.view W o (agree _ _ W R)
      exact ⟨ys, e, mem_iff.mpr ((own x).mpr ⟨_, kept i List.mem_cons_self, hx⟩)⟩
  · exact .failed (fun _ e => bad ⟨_, e⟩)
      ⟨1, [i], rfl, by simp [hi], fun is W sub vs R => stop W (sub i List.mem_cons_self) (agree _ _ W R)⟩

private def binary (o : Op) (a b : Res V) : Res V :=
  a.bind fun x => b.bind fun y => apply o [x, y]

private theorem eval_binary (o : Op) (p : Prog) (M k : Nat) (vs : List V) (a b : Core) :
    eval p (k + 1) vs (fill M (.op o [a, b])) =
      binary o (eval p k vs (fill M a)) (eval p k vs (fill M b)) := by
  change (evals (eval p k vs) [fill M a, fill M b]).bind (apply o) = _
  rw [evals_cons, evals_cons]
  cases eval p k vs (fill M a) <;> cases eval p k vs (fill M b) <;> rfl

omit [Elems] in
private theorem kept (x : V) (xs : List V) (p : V → Bool) :
    mem x (xs.filter p) = (mem x xs && p x) := by
  rw [Bool.eq_iff_iff]
  simp only [mem_iff, List.mem_filter, Bool.and_eq_true]

private theorem fail_first {o} (e : ∀ v, a ≠ .ok v)
    (r : Seen N Γ env (some 1) fun is vs => SameR (fun _ _ => False) a (f is vs)) :
    Change N Γ env up (binary o a b) (fun is vs => binary o (f is vs) (g is vs)) := by
  refine .failed ?_ (r.mono (.refl _) fun is vs _ _ h => h.bind fun _ _ h => h.elim)
  cases a <;> first | exact (e _ rfl).elim | exact e

private theorem diff_change (l : Local N Γ env a f) (r : Change N Γ env (!up) b g) :
    Change N Γ env up (binary .diff a b) (fun is vs => binary .diff (f is vs) (g is vs)) := by
  rcases local_cases l with ⟨xs, rfl, localView⟩ | ⟨e, error⟩ | no
  · cases r with
    | impossible no => exact .impossible no
    | failed e h =>
      refine .failed ?_ (h.mono (.refl _) fun is vs W R law => ?_)
      · cases b <;> first | exact (e _ rfl).elim | exact e
      · obtain ⟨_, eq, _⟩ := localView is vs W R
        rw [eq]
        exact law.bind fun _ _ h => h.elim
    | ok ys eq all one =>
      subst b
      refine .ok (xs.filter fun v => !mem v ys) rfl ?_ fun x => ?_
      · intro is vs W R
        obtain ⟨xs', eqx, hx⟩ := localView is vs W R
        obtain ⟨ys', eqy, hy⟩ := all is vs W R
        rw [eqx, eqy]
        refine ⟨xs'.filter fun v => !mem v ys', rfl, fun x => ?_⟩
        rw [kept, kept, hx]
        cases mem x xs with
        | false => exact fun h => h
        | true =>
          simp only [Bool.true_and]
          intro h
          have e : mem x ys = !up := by rw [← h, Bool.not_not]
          rw [hy x e, Bool.not_not]
      · refine (one x).mono (.refl _) fun is vs W R obs => ?_
        obtain ⟨xs', eqx, hx⟩ := localView is vs W R
        obtain ⟨ys', eqy, hy⟩ := obs
        rw [eqx, eqy]
        exact ⟨xs'.filter fun v => !mem v ys', rfl, by rw [kept, kept, hx, hy]⟩
  · exact fail_first e (.always error)
  · exact .impossible no

private theorem inter_change (l : Change N Γ env up a f) (r : Local N Γ env b g) :
    Change N Γ env up (binary .inter a b) (fun is vs => binary .inter (f is vs) (g is vs)) := by
  cases l with
  | impossible no => exact .impossible no
  | failed e h => exact fail_first e h
  | ok xs eq all one =>
    subst a
    rcases local_cases r with ⟨ys, rfl, localView⟩ | ⟨e, error⟩ | no
    · refine .ok (xs.filter (mem · ys)) rfl ?_ fun x => ?_
      · intro is vs W R
        obtain ⟨xs', eqx, hx⟩ := all is vs W R
        obtain ⟨ys', eqy, hy⟩ := localView is vs W R
        rw [eqx, eqy]
        refine ⟨xs'.filter (mem · ys'), rfl, fun x => ?_⟩
        rw [kept, kept, hy]
        cases mem x ys with
        | false => simp
        | true => simpa using hx x
      · refine (one x).mono (.refl _) fun is vs W R obs => ?_
        obtain ⟨xs', eqx, hx⟩ := obs
        obtain ⟨ys', eqy, hy⟩ := localView is vs W R
        rw [eqx, eqy]
        exact ⟨xs'.filter (mem · ys'), rfl, by rw [kept, kept, hx, hy]⟩
    · refine .failed ?_ (.always fun is vs W R => ?_)
      · cases b <;> first | exact (e _ rfl).elim | exact e
      · obtain ⟨_, eq, _⟩ := all is vs W R
        rw [eq]
        exact (error is vs W R).bind fun _ _ h => h.elim
    · exact .impossible no

private theorem lift_seen {Δ vs} {p q : List Nat → List V → Prop}
    (h : Seen N Δ vs (some 1) p)
    (pull : ∀ is us, Win N is → RelAll N is Γ env us →
      ∃ ws, RelAll N is Δ vs ws ∧ (p is ws → q is us)) : Seen N Γ env (some 1) q := by
  obtain ⟨_, S, lim, len, showIt⟩ := h
  refine ⟨_, S, lim, len, fun is W sub us R => ?_⟩
  obtain ⟨ws, rel, eq⟩ := pull is us W R
  exact eq (showIt is W sub ws rel)

private theorem Change.lift {Δ vs} (h : Change N Δ vs up a f)
    (pull : ∀ is us, Win N is → RelAll N is Γ env us →
      ∃ ws, RelAll N is Δ vs ws ∧ g is us = f is ws) : Change N Γ env up a g := by
  cases h with
  | impossible no =>
    refine .impossible fun is us W R => ?_
    obtain ⟨ws, r, _⟩ := pull is us W R
    exact no is ws W r
  | failed bad obs =>
    refine .failed bad (lift_seen obs fun is us W R => ?_)
    obtain ⟨ws, r, eq⟩ := pull is us W R
    exact ⟨ws, r, by rw [eq]; exact id⟩
  | ok xs e all one =>
    refine .ok xs e ?_ fun x => lift_seen (one x) ?_
    · intro is us W R
      obtain ⟨ws, r, eq⟩ := pull is us W R
      rw [eq]
      exact all is ws W r
    · intro is us W R
      obtain ⟨ws, r, eq⟩ := pull is us W R
      exact ⟨ws, r, by rw [eq]; exact id⟩

variable {P : Nat → Prog} {fs : List Core}

private theorem moves_change (T : Text P fs) (whole : s.whole = true) :
    ∀ {n Γ up e}, moves fs s n Γ up e = true → ∀ k, n ≤ k → ∀ env,
      Change N Γ env up (eval (P N) k env (fill N e))
        (fun is vs => eval (P is.length) k vs (fill is.length e))
  | 0, _, _, _, h => by cases h
  | n + 1, Γ, up, e, h => by
    intro k le env
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have le : n ≤ k := by omega
    unfold moves at h
    split at h
    · rename_i b
      simp only [Bool.and_eq_true] at h
      obtain ⟨dir, deep, chk⟩ := h
      have := Nat.le_of_ble_eq_true deep
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      simp only [eval_rows]
      refine change_rows whole (fun is vs W R j i at_ =>
        chk_rel W (T.funcs _) (T.funcs _) chk k (by omega) _ _ ⟨_, _, _, _, rfl, rfl, ⟨j, i, at_, rfl, rfl⟩, R⟩) ?_
      rintro rfl is vs W R
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at dir
      have := Nat.le_of_ble_eq_true dir.1
      exact kept_owner W R dir.2 (by omega)
    · have h := Bool.and_eq_true_iff.mp h
      simp only [eval_binary]
      exact diff_change (local_of (P := P) T whole h.1 le) (moves_change T whole h.2 k le env)
    · have h := Bool.and_eq_true_iff.mp h
      simp only [eval_binary]
      exact inter_change (moves_change T whole h.1 k le env) (local_of (P := P) T whole h.2 le)
    · rename_i f es
      split at h <;> try cases h
      rename_i ss b e1 e2
      have step : ∀ M vs, eval (P M) (k + 1) vs (fill M (.call f es)) =
          (evals (eval (P M) k vs) (fills M es)).bind fun us => eval (P M) k us.reverse (fill M b) := fun M vs => by
        simp only [fill, evalAt, evalStep, evCall, T.funcs, nth_fills (by first | exact e1 | exact e2)]
        congr 1
        funext us
        rw [frame_eq, List.append_nil]
        rfl
      simp only [step]
      have args : ∀ is vs, Win N is → RelAll N is Γ env vs → _ := fun is vs W R =>
        infs_rel (p := P N) (q := P is.length) W le R (by first | exact e1 | exact e2)
      generalize evals (eval (P N) k env) (fills N es) = r at args ⊢
      cases r with
      | ok us =>
        refine (moves_change T whole h k le us.reverse).lift fun is vs W R => ?_
        have arg := args is vs W R
        generalize evals (eval (P is.length) k vs) (fills is.length es) = r' at arg ⊢
        cases r' <;> try exact arg.elim
        exact ⟨_, relAll_reverse arg, rfl⟩
      | gap | fault =>
        refine .failed (by simp [Res.bind]) (.always fun is vs W R => ?_)
        have arg := args is vs W R
        generalize evals (eval (P is.length) k vs) (fills is.length es) = r' at arg ⊢
        cases r' <;> first | exact arg.elim | trivial
    · cases h

private theorem vacuous {Q} {cost : Nat} (no : ∀ is vs, Win N is → RelAll N is Γ env vs → False) (v : Res V) :
    Seen N Γ env (Wd.lim ⟨some 0, some cost, 1⟩ v) Q := by
  cases v with
  | ok v =>
    cases v <;> first | exact .always fun is vs W R => (no is vs W R).elim | skip
    rename_i c
    cases c <;> exact .always fun is vs W R => (no is vs W R).elim
  | _ => exact .always fun is vs W R => (no is vs W R).elim

private theorem test_seen {full : Bool} (l : Local N Γ env a f) (r : Change N Γ env true b g)
    (back : full = true → Change N Γ env false b g) :
    Seen N Γ env (Wd.lim ⟨some 0, some (if full then 0 else 1), 1⟩ (binary .subset a b)) fun is vs =>
      SameR (Rel N is .bool) (binary .subset a b) (binary .subset (f is vs) (g is vs)) := by
  rcases local_cases l with ⟨xs, rfl, localView⟩ | ⟨bad, err⟩ | no
  · cases r with
    | impossible no => exact vacuous no _
    | failed bad obs =>
      have lim : Wd.lim ⟨some 0, some (if full then 0 else 1), 1⟩ (binary .subset (.ok (.list xs)) b) = some 1 := by
        cases b <;> first | rfl | exact (bad _ rfl).elim
      rw [lim]
      refine obs.mono (.refl _) fun is vs W R law => ?_
      obtain ⟨_, e, _⟩ := localView is vs W R
      rw [e]
      exact law.bind fun _ _ h => h.elim
    | ok ys eq all one =>
      subst b
      change Seen N Γ env (Wd.lim ⟨some 0, some (if full then 0 else 1), 1⟩ (.ok (.bool (xs.all (mem · ys))))) fun is vs =>
        SameR (Rel N is .bool) (.ok (.bool (xs.all (mem · ys)))) (binary .subset (f is vs) (g is vs))
      cases answer : xs.all (mem · ys) with
      | true =>
        refine Seen.always (k := 0) fun is vs W R => ?_
        obtain ⟨xs', eqx, hx⟩ := localView is vs W R
        obtain ⟨ys', eqy, hy⟩ := all is vs W R
        rw [eqx, eqy]
        have ok : xs'.all (mem · ys') = true := by
          refine List.all_eq_true.mpr fun x m => hy x (List.all_eq_true.mp answer x ?_)
          exact mem_iff.mp ((hx x).symm.trans (mem_iff.mpr m))
        exact ⟨true, rfl, congrArg V.bool ok⟩
      | false =>
        have bad : ¬∀ x ∈ xs, mem x ys = true := by
          intro h
          cases answer.symm.trans (List.all_eq_true.mpr h)
        obtain ⟨x, h⟩ := Classical.not_forall.mp bad
        obtain ⟨m, no⟩ := Classical.not_imp.mp h
        have retain : Seen N Γ env (some (if full then 0 else 1)) fun is vs =>
            ∃ zs, g is vs = .ok (.list zs) ∧ mem x zs = mem x ys := by
          cases full with
          | false => exact one x
          | true =>
            refine .always fun is vs W R => ?_
            cases back rfl with
            | failed e _ => exact (e _ rfl).elim
            | impossible e => exact (e is vs W R).elim
            | ok zs e absence _ =>
              cases e
              obtain ⟨ws, eq, miss⟩ := absence is vs W R
              have h := Bool.eq_false_iff.mpr no
              exact ⟨ws, eq, (miss x h).trans h.symm⟩
        refine retain.mono (.refl _) fun is vs W R obs => ?_
        obtain ⟨xs', eqx, hx⟩ := localView is vs W R
        obtain ⟨ys', eqy, hy⟩ := obs
        rw [eqx, eqy]
        have fail : xs'.all (mem · ys') = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          have m' := mem_iff.mp ((hx x).trans (mem_iff.mpr m))
          exact no (hy.symm.trans (List.all_eq_true.mp h x m'))
        exact ⟨false, rfl, congrArg V.bool fail⟩
  · have lim : Wd.lim ⟨some 0, some (if full then 0 else 1), 1⟩ (binary .subset a b) = some 1 := by
      cases a <;> first | rfl | exact (bad _ rfl).elim
    rw [lim]
    exact .always fun is vs W R => (err is vs W R).bind fun _ _ h => h.elim
  · exact vacuous no _

theorem subset_seen (T : Text P fs) {n Γ a b} (whole : s.whole = true)
    (left : chk fs n Γ a (.set s) = true) (right : moves fs s n Γ true b = true) {k} (le : n ≤ k) (env) :
    Seen N Γ env (Wd.lim ⟨some 0, some (if moves fs s n Γ false b then 0 else 1), 1⟩ (eval (P N) (k + 1) env (fill N (.op .subset [a, b]))))
      fun is vs => SameR (Rel N is .bool)
        (eval (P N) (k + 1) env (fill N (.op .subset [a, b])))
        (eval (P is.length) (k + 1) vs (fill is.length (.op .subset [a, b]))) := by
  simp only [eval_binary]
  exact test_seen (local_of (P := P) T whole left le) (moves_change T whole right k le env)
    fun h => moves_change T whole h k le env

/-- Equality of worker sets survives restriction. For inequality,
keep a worker whose membership differs. The evaluator compares lists,
so both directions use the canonical order guaranteed for atom sets. -/
private theorem difference {xs ys : List V} (vx : ValidSet N .atom xs) (vy : ValidSet N .atom ys)
    (ne : xs ≠ ys) : ∃ i, i < N ∧ ¬(atomV i ∈ xs ↔ atomV i ∈ ys) := by
  apply Classical.byContradiction
  intro no
  apply ne
  obtain ⟨sx, dx⟩ := vx.1 rfl
  obtain ⟨sy, dy⟩ := vy.1 rfl
  refine ascending_ext sx sy fun v => ?_
  by_cases inside : v ∈ atoms N
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp inside
    exact Classical.byContradiction fun h => no ⟨i, List.mem_range.mp hi, h⟩
  exact iff_of_false (fun h => inside (dx _ h)) (fun h => inside (dy _ h))

private theorem same_view {xs ys zs : List V} {is : List Nat}
    (left : Rel N is (.set .atom) (.list xs) (.list ys))
    (right : Rel N is (.set .atom) (.list xs) (.list zs)) : ys = zs := by
  obtain ⟨_, _, ex, ey, _, vy, l⟩ := left
  obtain ⟨_, _, ex', ez, _, vz, r⟩ := right
  cases ex; cases ey; cases ex'; cases ez
  refine ascending_ext (vy.1 rfl).1 (vz.1 rfl).1 fun v => ?_
  by_cases inside : v ∈ atoms is.length
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp inside
    have lt := List.mem_range.mp hj
    have h : Rel N is .atom (atomV is[j]) (atomV j) := ⟨j, _, List.getElem?_eq_getElem lt, rfl, rfl⟩
    exact (l _ _ h).symm.trans (r _ _ h)
  exact iff_of_false (fun h => inside ((vy.1 rfl).2 _ h)) (fun h => inside ((vz.1 rfl).2 _ h))

omit [Elems] in
private theorem with_value {r t : Res V} {P Q : V → V → Prop} {f g : V → Res V}
    (h : SameR P r t) (k : ∀ x y, r = .ok x → P x y → SameR Q (f x) (g y)) :
    SameR Q (r.bind f) (t.bind g) := by
  cases r <;> cases t <;> first | exact h.elim | exact trivial | exact k _ _ rfl h

def eqWidth (positive : Bool) : Wd :=
  if positive then ⟨some 0, some 1, 0⟩ else ⟨some 1, some 0, 0⟩

private theorem eq_test (positive : Bool)
    (l : ∀ is vs, Win N is → RelAll N is Γ env vs → SameR (Rel N is (.set .atom)) a (f is vs))
    (r : ∀ is vs, Win N is → RelAll N is Γ env vs → SameR (Rel N is (.set .atom)) b (g is vs)) :
    Seen N Γ env ((eqWidth positive).lim (binary (if positive then .eq else .ne) a b)) fun is vs =>
      SameR (Rel N is .bool) (binary (if positive then .eq else .ne) a b)
        (binary (if positive then .eq else .ne) (f is vs) (g is vs)) := by
  have any : ∃ k, (eqWidth positive).lim (binary (if positive then .eq else .ne) a b) = some k := by
    generalize binary _ a b = v
    cases positive <;> cases v with
    | ok v => cases v <;> first | exact ⟨_, rfl⟩ | (rename_i b; cases b <;> exact ⟨_, rfl⟩)
    | _ => exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := any
  rw [hk]
  by_cases both : ∃ xs ys, a = .ok (.list xs) ∧ b = .ok (.list ys) ∧
      ValidSet N .atom xs ∧ ValidSet N .atom ys ∧ xs ≠ ys
  · obtain ⟨xs, ys, rfl, rfl, vx, vy, ne⟩ := both
    obtain ⟨i, hi, miss⟩ := difference vx vy ne
    have no : (V.list xs).same (.list ys) = false := Bool.eq_false_iff.mpr fun h => ne (V.list.inj (same_iff.mp h))
    have one : k = 1 := by
      cases positive
      · change Wd.lim ⟨some 1, some 0, 0⟩ (.ok (.bool (!(V.list xs).same (.list ys)))) = some k at hk
        rw [no] at hk
        exact (Option.some.inj hk).symm
      · change Wd.lim ⟨some 0, some 1, 0⟩ (.ok (.bool ((V.list xs).same (.list ys)))) = some k at hk
        rw [no] at hk
        exact (Option.some.inj hk).symm
    refine ⟨1, [i], by rw [one], by simp [hi], fun is W sub vs R => ?_⟩
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp (sub i List.mem_cons_self)
    have atom : Rel N is .atom (atomV i) (atomV j) := ⟨j, i, at_, rfl, rfl⟩
    unfold binary
    refine with_value (l _ _ W R) fun x x' ax left => with_value (r _ _ W R) fun y y' by' right => ?_
    cases ax; cases by'
    obtain ⟨_, xs', ex, rfl, _, _, mx⟩ := left
    obtain ⟨_, ys', ey, rfl, _, _, my⟩ := right
    cases ex; cases ey
    have h : (V.list xs').same (.list ys') = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      cases V.list.inj (same_iff.mp h)
      exact miss ((mx _ _ atom).trans (my _ _ atom).symm)
    cases positive
    · exact ⟨true, by rw [no]; rfl, by rw [h]; rfl⟩
    · exact ⟨false, by rw [no], by rw [h]⟩
  · refine .always fun is vs W R => ?_
    unfold binary
    refine with_value (l _ _ W R) fun x x' ax left => with_value (r _ _ W R) fun y y' by' right => ?_
    obtain ⟨xs, xs', rfl, rfl, vx, vx', mx⟩ := left
    obtain ⟨ys, ys', rfl, rfl, vy, vy', my⟩ := right
    have eq : xs = ys := Classical.byContradiction fun h => both ⟨_, _, ax, by', vx, vy, h⟩
    subst ys
    have view : xs' = ys' := same_view (is := is) (xs := xs) ⟨_, _, rfl, rfl, vx, vx', mx⟩ ⟨_, _, rfl, rfl, vy, vy', my⟩
    subst ys'
    have yes := same_iff.mpr (show V.list xs = V.list xs from rfl)
    have yes' := same_iff.mpr (show V.list xs' = V.list xs' from rfl)
    cases positive
    · exact ⟨false, by rw [yes]; rfl, by rw [yes']; rfl⟩
    · exact ⟨true, by rw [yes], by rw [yes']⟩

theorem equality_seen (T : Text P fs) {n Γ a b} (positive : Bool) (left : chk fs n Γ a (.set .atom) = true)
    (right : chk fs n Γ b (.set .atom) = true) {k} (le : n ≤ k) (env) :
    Seen N Γ env ((eqWidth positive).lim (eval (P N) (k + 1) env (fill N (.op (if positive then .eq else .ne) [a, b]))))
      fun is vs => SameR (Rel N is .bool)
        (eval (P N) (k + 1) env (fill N (.op (if positive then .eq else .ne) [a, b])))
        (eval (P is.length) (k + 1) vs (fill is.length (.op (if positive then .eq else .ne) [a, b]))) := by
  simp only [eval_binary]
  exact eq_test positive (fun _ _ W R => chk_rel W (T.funcs _) (T.funcs _) left k le _ _ R) fun _ _ W R => chk_rel W (T.funcs _) (T.funcs _) right k le _ _ R

end Availability
end F0.V11.Family
