import FamilyReturns

/-!
# Steps on a view

`widA` bounds how many atoms it takes to see what an action gives: one for each worker chosen by `any` and
those that decide its guards. A choice among fixed values needs no extra worker. The step of a view that keeps them gives the same (`widA_seen`), or it has a gap, which the check of the
small states refuses.
-/

namespace F0.V11.Family
open SourceSem (Gap Res)

-- Not every lemma mentions an element.
set_option linter.unusedSectionVars false
variable [Elems]

mutual
def fillA (N : Nat) : Act → Act
  | .ret e => .ret (fill N e)
  | .require c a => .require (fill N c) (fillA N a)
  | .let_ e a => .let_ (fill N e) (fillA N a)
  | .ite c a b => .ite (fill N c) (fillA N a) (fillA N b)
  | .any d a => .any (fill N d) (fillA N a)
  | .arms ts => .arms (fillAs N ts)
  | .call f es => .call f (fills N es)
  | a => a
def fillAs (N : Nat) : List Act → List Act
  | [] => []
  | a :: ts => fillA N a :: fillAs N ts
end

theorem nth_fillAs {N f b} : ∀ {ts : List Act}, nth ts f = some b → nth (fillAs N ts) f = some (fillA N b)
  | [], h => by cases h
  | a :: ts, h => by
    cases f with
    | zero => cases h; rfl
    | succ f => exact nth_fillAs (ts := ts) h

theorem mem_fillAs {N a} : ∀ {ts : List Act}, a ∈ fillAs N ts → ∃ b ∈ ts, a = fillA N b
  | [], h => by cases h
  | b :: ts, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨b, by simp, rfl⟩
    · obtain ⟨c, m, e⟩ := mem_fillAs h
      exact ⟨c, List.mem_cons_of_mem _ m, e⟩

theorem fillAs_mem {N a} : ∀ {ts : List Act}, a ∈ ts → fillA N a ∈ fillAs N ts
  | b :: ts, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fillAs_mem h)

/-! ## What a step gives -/

inductive Ev where
  | gap
  | fault
  | to (v : V)

def Has : Run → Ev → Prop
  | .gap _, .gap => True
  | .done _ f, .fault => f = true
  | .done vs _, .to v => v ∈ vs
  | _, _ => False

/-- The same on the view, or a gap. -/
def Shown (N : Nat) (is : List Nat) (s : Sh) (r : Run) : Ev → Prop
  | .gap => Has r .gap
  | .fault => Has r .gap ∨ Has r .fault
  | .to v => Has r .gap ∨ ∃ w, Rel N is s v w ∧ Has r (.to w)

theorem shown_gap {N is s r e} (h : Has r .gap) : Shown N is s r e := by
  cases e <;> first | exact h | exact .inl h

theorem has_join {a b : Run} {e} (h : Has (a.join b) e) : Has a e ∨ Has b e := by
  cases a <;> cases b <;> cases e <;> simp_all [Run.join, Has]

theorem has_runs {α} {f : α → Run} {e} : ∀ {xs}, Has (runs f xs) e → ∃ x ∈ xs, Has (f x) e
  | [], h => by cases e <;> simp [runs, Has] at h
  | x :: xs, h => by
    rcases has_join h with h | h
    · exact ⟨x, by simp, h⟩
    · obtain ⟨y, m, h⟩ := has_runs h
      exact ⟨y, List.mem_cons_of_mem _ m, h⟩

theorem shown_left {N is s} {a b : Run} {e} (h : Shown N is s a e) : Shown N is s (a.join b) e := by
  cases a <;> cases b
  case done.done =>
    cases e with
    | gap => exact h
    | fault =>
      rcases h with h | h
      · cases h
      · exact .inr (by simp only [Has] at h; simp [Run.join, Has, h])
    | to v =>
      rcases h with h | ⟨w, r, h⟩
      · cases h
      · exact .inr ⟨w, r, List.mem_append_left _ h⟩
  all_goals exact shown_gap trivial

theorem shown_right {N is s} {a b : Run} {e} (h : Shown N is s b e) : Shown N is s (a.join b) e := by
  cases a <;> cases b
  case done.done =>
    cases e with
    | gap => exact h
    | fault =>
      rcases h with h | h
      · cases h
      · exact .inr (by simp only [Has] at h; simp [Run.join, Has, h])
    | to v =>
      rcases h with h | ⟨w, r, h⟩
      · cases h
      · exact .inr ⟨w, r, List.mem_append_right _ h⟩
  all_goals exact shown_gap trivial

theorem shown_runs {N is s} {α} {f : α → Run} {e x} : ∀ {xs}, x ∈ xs → Shown N is s (f x) e → Shown N is s (runs f xs) e
  | y :: ys, m, h => by
    rcases List.mem_cons.mp m with rfl | m
    · exact shown_left h
    · exact shown_right (shown_runs m h)

/-! ## Numbers of atoms -/

/-- How many atoms it takes to see a next state, and to see a fault or a gap. -/
structure Wa where
  to : Nat
  x : Nat

def Wa.lim (w : Wa) : Ev → Nat
  | .to _ => w.to
  | _ => w.x

/-- A branch or an operand can suggest a shape when the result is
ambiguous. The whole expression must check at that shape. -/
def bindingShape (fs : List Core) (n : Nat) (Γ : List Sh) (e : Core) : Option Sh :=
  let hint := match e with
    | .ite _ a b => inf n Γ a <|> inf n Γ b
    | .op _ es => inf n Γ e <|> es.findSome? (inf n Γ)
    | _ => inf n Γ e
  hint.filter (chk fs n Γ e)

theorem bindingShape_rel {N} {is : List Nat} {p q : Prog} {n Γ e s} {fs} (hp : p.funcs = fills N fs) (hq : q.funcs = fills is.length fs) (W : Win N is) (h : bindingShape fs n Γ e = some s) :
    Agree N is p q Γ n e s :=
  chk_rel W hp hq (Option.filter_eq_some_iff.mp h).2

def widArms (f : Act → Option Wa) : List Act → Option Wa
  | [] => some ⟨0, 0⟩
  | a :: ts => match f a, widArms f ts with
    | some u, some w => some ⟨max u.to w.to, max u.x w.x⟩
    | _, _ => none

/-- A choice may range over all workers or a local set of workers. -/
def workerDomain (fs : List Core) (n : Nat) (Γ : List Sh) : Core → Bool
  | everyAtom => true
  | d => chk fs n Γ d (.set .atom)

/-- Run membership, unlike a short-circuiting fold, needs no order on a set. -/
private def Members (N : Nat) (is : List Nat) (xs ys : List V) : Prop :=
  (∀ x ∈ xs, x ∈ atoms N) ∧ (∀ y ∈ ys, y ∈ atoms is.length) ∧
  ∀ i j, is[j]? = some i → (atomV i ∈ xs ↔ atomV j ∈ ys)

private theorem workerDomain_rel {N} {is : List Nat} {n Γ d env env' k} {p q : Prog}
    {fs} (hp : p.funcs = fills N fs) (hq : q.funcs = fills is.length fs) (h : workerDomain fs n Γ d = true) (le : n ≤ k + 1)
    (W : Win N is) (R : RelAll N is Γ env env') :
    SameR (Members N is) (elements (eval p (k+1) env (fill N d)))
      (elements (eval q (k+1) env' (fill is.length d))) := by
  unfold workerDomain at h
  split at h
  · change Members N is (atoms N) (atoms is.length)
    refine ⟨fun _ m => m, fun _ m => m, fun i j at_ => ?_⟩
    exact iff_of_true (List.mem_map.mpr ⟨i, List.mem_range.mpr (W.small i (List.mem_of_getElem? at_)), rfl⟩)
      (List.mem_map.mpr ⟨j, List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1, rfl⟩)
  · have r := chk_rel (p := p) (q := q) W hp hq h (k+1) le env env' R
    generalize eval p (k+1) env (fill N d) = x at r ⊢
    generalize eval q (k+1) env' (fill is.length d) = y at r ⊢
    cases x <;> cases y <;> first | exact r.elim | trivial | skip
    obtain ⟨xs, ys, rfl, rfl, vx, vy, m⟩ := r
    exact ⟨(vx.1 rfl).2, (vy.1 rfl).2, fun i j at_ => m _ _ ⟨j, i, at_, rfl, rfl⟩⟩

/-- Try the inferred shape first. If the argument does not determine its
shape (e.g. a constructor), try local shapes, checking the whole call at
each candidate. Never assume that a constructor tag identifies its type. -/
def withArgs {α} (fs : List Core) (n : Nat) (Γ : List Sh) : List Core → (List Sh → Option α) → Option α
  | [], check => check []
  | e :: es, check =>
    let choices := match inf n Γ e with
      | some s => [s]
      | none => .bool :: localShapes Γ
    choices.findSome? fun s =>
      if chk fs n Γ e s then withArgs fs n Γ es (fun ss => check (s :: ss)) else none

private theorem withArgs_spec {α fs n Γ} {v : α} : ∀ {es check},
    withArgs fs n Γ es check = some v → ∃ ss, chks (chk fs n Γ) es ss = true ∧ check ss = some v
  | [], _, h => ⟨[], rfl, h⟩
  | e :: es, check, h => by
    rw [withArgs] at h
    obtain ⟨s, _, hs⟩ := List.exists_of_findSome?_eq_some h
    split at hs <;> try cases hs
    obtain ⟨ss, ok, found⟩ := withArgs_spec (es := es) hs
    exact ⟨s :: ss, Bool.and_eq_true_iff.mpr ⟨by assumption, ok⟩, found⟩

private theorem args_rel {N} {is : List Nat} {p q : Prog} {fs} (hp : p.funcs = fills N fs) (hq : q.funcs = fills is.length fs) (W : Win N is) {n Γ k env env' es ss}
    (le : n ≤ k) (R : RelAll N is Γ env env') (h : chks (chk fs n Γ) es ss = true) :
    SameR (RelAll N is ss) (evals (eval p k env) (fills N es))
      (evals (eval q k env') (fills is.length es)) := by
  rw [evals_fills, evals_fills]
  exact evals_rel (fun _ _ _ ok => chk_rel W hp hq ok k le env env' R) h

/-- `fs` and `ts` are the functions and the actions of the program, and `S` is the shape of its states. -/
def widA (fs : List Core) (ts : List Act) (S : Sh) : Nat → List Sh → Act → Option Wa
  | 0, _, _ => none
  | n + 1, Γ, a => match a with
    | .ret e => if retChk fs n Γ e S then some ⟨0, if chk fs n Γ e S then 0 else 1⟩ else none
    | .require c a => match wid fs n Γ c, widA fs ts S n Γ a with
      | some c, some a => some ⟨c.t.getD 0 + a.to, max c.x (c.t.getD 0 + a.x)⟩
      | _, _ => none
    | .let_ e a => match bindingShape fs n Γ e with
      | some s => widA fs ts S n (s :: Γ) a
      | none => none
    | .ite c a b => match wid fs n Γ c, widA fs ts S n Γ a, widA fs ts S n Γ b with
      | some c, some a, some b => some ⟨max (c.t.getD 0 + a.to) (c.f.getD 0 + b.to),
          max c.x (max (c.t.getD 0 + a.x) (c.f.getD 0 + b.x))⟩
      | _, _, _ => none
    | .any (.lit (.list vs)) a => withFixed Γ vs fun s => widA fs ts S n (s :: Γ) a
    | .any d a => if workerDomain fs n Γ d then
        (widA fs ts S n (.atom :: Γ) a).map fun w => ⟨w.to + 1, w.x + 1⟩
      else match fixedDomain n Γ d with
        | some s => widA fs ts S n (s :: Γ) a
        | none => none
    | .arms bs => widArms (widA fs ts S n Γ) bs
    | .call f es => match nth ts f with
      | some b => withArgs fs n Γ es fun ss => widA fs ts S n ss.reverse b
      | none => none
    | _ => none

theorem widArms_mem {f : Act → Option Wa} {a} : ∀ {ts w}, widArms f ts = some w → a ∈ ts →
    ∃ u, f a = some u ∧ ∀ e, u.lim e ≤ w.lim e
  | b :: ts, w, h, m => by
    unfold widArms at h
    split at h <;> cases h
    rename_i u w e1 e2
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨u, by assumption, fun e => by cases e <;> simp only [Wa.lim] <;> omega⟩
    · obtain ⟨u', h, l⟩ := widArms_mem (by assumption) m
      exact ⟨u', h, fun e => by have := l e; cases e <;> simp only [Wa.lim] at this ⊢ <;> omega⟩

/-! ## It is sound -/

section
variable {P : Nat → Prog} {fs : List Core} {ts : List Act} {S : Sh} {N : Nat}

theorem runAt {p : Prog} {n env a} : run p (n + 1) env a = runStep p (interp p n) env a := rfl

def ShowsA (P : Nat → Prog) (N : Nat) (S : Sh) (Γ : List Sh) (n : Nat) (a : Act) (w : Wa) : Prop :=
  ∀ k, n ≤ k → ∀ env e, Has (run (P N) k env (fillA N a)) e → Seen N Γ env (some (w.lim e)) fun is env' =>
    Shown N is S (run (P is.length) k env' (fillA is.length a)) e

/-- A branch on a condition: enter the side it takes. -/
theorem branch_seen {n Γ c wc} (hc : Shows P N Γ n c wc) {k env e} (le : n ≤ k) {f g : Unit → Run}
    {f' g' : List Nat → List V → Unit → Run} {l : Nat} {gap}
    (h : Has (onBool (eval (P N) k env (fill N c)) f g (.done [] true) gap) e) (hgap : ∀ x, gap x = .gap x)
    (yes : Has (f ()) e → ∃ m, Seen N Γ env (some m) (fun is env' => Shown N is S (f' is env' ()) e) ∧ wc.t.getD 0 + m ≤ l)
    (no : Has (g ()) e → ∃ m, Seen N Γ env (some m) (fun is env' => Shown N is S (g' is env' ()) e) ∧ wc.f.getD 0 + m ≤ l)
    (other : (∀ v, e ≠ .to v) → wc.x ≤ l) :
    Seen N Γ env (some l) fun is env' =>
      Shown N is S (onBool (eval (P is.length) k env' (fill is.length c)) (f' is env') (g' is env') (.done [] true) gap) e := by
  have hc := hc k le env
  have most : ∀ {o : Option Nat} {m}, o.getD 0 + m ≤ l → Most (lplus o (some m)) (some l) := by
    intro o m le j e
    cases o <;> cases e
    exact ⟨l, rfl, le⟩
  rcases three (eval (P N) k env (fill N c)) with t | t | ⟨x, y⟩
  · rw [t] at hc h
    obtain ⟨m, s, le⟩ := yes h
    refine (hc.both s fun is env' W R s s' => ?_).mono (most le) fun _ _ _ _ h => h
    simp only [same_bool s, onBool]
    exact s'
  · rw [t] at hc h
    obtain ⟨m, s, le⟩ := no h
    refine (hc.both s fun is env' W R s s' => ?_).mono (most le) fun _ _ _ _ h => h
    simp only [same_bool s, onBool]
    exact s'
  · rw [x] at hc
    have odd : ∀ v, e ≠ .to v := by
      rintro v rfl
      generalize eval (P N) k env (fill N c) = r at x h
      cases r with
      | ok u => cases u with
        | bool b => cases b <;> (have := x ⟨none, none, 0⟩; cases this)
        | _ => simp [onBool, hgap, Has] at h
      | fault => simp [onBool, Has] at h
      | gap => simp [onBool, hgap, Has] at h
    refine hc.mono (.nat (other odd)) fun is env' W R s => ?_
    rcases y s with ⟨a, b⟩ | ⟨g1, g2, a, b⟩
    · rw [a] at h
      rw [b]
      cases e with
      | gap => cases h
      | fault => exact .inr rfl
      | to v => exact absurd rfl (odd v)
    · rw [b]
      simp only [onBool, hgap]
      exact shown_gap trivial

private theorem ret_width {r : Res V} {e : Ev}
    (h : Has (Run.after r fun v => .done [v] false) e) : failureCost r ≤ Wa.lim ⟨0, 1⟩ e := by
  cases r <;> cases e <;> first | exact Nat.le_refl _ | exact Nat.zero_le _ | cases h

theorem widA_seen (T : Text P fs) (TA : ∀ N, (P N).acts = fillAs N ts) : ∀ {n Γ a w}, widA fs ts S n Γ a = some w →
    ShowsA P N S Γ n a w
  | 0, _, _, _, h => by cases h
  | n + 1, Γ, a, w, h => by
    intro k le env e H
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have le : n ≤ k := by omega
    unfold widA at h
    split at h
    · rename_i c
      split at h <;> cases h
      rename_i ok
      change Has (Run.after (eval (P N) k env (fill N c)) fun v => .done [v] false) e at H
      have seen : Seen N Γ env (some (Wa.lim ⟨0, if chk fs n Γ c S then 0 else 1⟩ e)) fun is env' =>
          SameR (Rel N is S) (eval (P N) k env (fill N c)) (eval (P is.length) k env' (fill is.length c)) := by
        split
        · exact .always fun is env' W R => chk_rel W (T.funcs N) (T.funcs _) (by assumption) k le env env' R
        · exact (ret_seen (N := N) T ok k le env).mono (.nat (ret_width H)) fun _ _ _ _ r => r
      refine seen.mono (.refl _) fun is env' W R r => ?_
      change Shown N is S (Run.after (eval (P is.length) k env' (fill is.length c)) fun v => .done [v] false) e
      generalize eval (P N) k env (fill N c) = x at H r
      generalize eval (P is.length) k env' (fill is.length c) = y at r ⊢
      cases x <;> cases y <;> try exact r.elim
      · cases e with
        | gap => cases H
        | fault => cases H
        | to v =>
          cases List.mem_singleton.mp H
          exact .inr ⟨_, r, by simp [Run.after, Has]⟩
      · cases e with
        | gap => cases H
        | fault => exact .inr rfl
        | to v => cases H
      · exact shown_gap trivial
    · rename_i c a
      split at h <;> cases h
      have ih := widA_seen T TA (by assumption) k le env e
      change Has (onBool (eval (P N) k env (fill N c)) (fun _ => run (P N) k env (fillA N a)) (fun _ => .done [] false)
        (.done [] true) .gap) e at H
      refine branch_seen (S := S) (wid_seen T (by assumption)) le (f' := fun is env' _ => run (P is.length) k env' (fillA is.length a))
        (g' := fun _ _ _ => .done [] false) H (fun _ => rfl) (fun h => ⟨_, ih h, ?_⟩) (fun h => ?_) (fun h => ?_)
      · cases e <;> simp only [Wa.lim] <;> omega
      · cases e <;> cases h
      · cases e with
        | to v => exact absurd rfl (h v)
        | _ => simp only [Wa.lim]; omega
    · rename_i c a
      split at h <;> try cases h
      rename_i s i
      have rel : ∀ is env', Win N is → RelAll N is Γ env env' → _ := fun is env' W R =>
        bindingShape_rel (p := P N) (q := P is.length) (T.funcs _) (T.funcs _) W i k le env env' R
      change Has (Run.after (eval (P N) k env (fill N c)) fun v => run (P N) k (v :: env) (fillA N a)) e at H
      change Seen _ _ _ _ fun is env' => Shown N is S
        (Run.after (eval (P is.length) k env' (fill is.length c)) fun v => run (P is.length) k (v :: env') (fillA is.length a)) e
      generalize eval (P N) k env (fill N c) = x at H rel
      cases x with
      | ok v =>
        obtain ⟨m, W', l, len, s⟩ := widA_seen T TA h k le (v :: env) e H
        refine ⟨m, W', l, len, fun is W sub env' R => ?_⟩
        have r := rel is env' W R
        dsimp only
        generalize eval (P is.length) k env' (fill is.length c) = y at r ⊢
        cases y <;> try exact r.elim
        exact s is W sub _ ⟨_, _, _, _, rfl, rfl, r, R⟩
      | fault =>
        refine .always fun is env' W R => ?_
        have r := rel is env' W R
        generalize eval (P is.length) k env' (fill is.length c) = y at r ⊢
        cases y <;> try exact r.elim
        cases e with
        | fault => exact .inr rfl
        | _ => cases H
      | gap =>
        refine .always fun is env' W R => ?_
        have r := rel is env' W R
        generalize eval (P is.length) k env' (fill is.length c) = y at r ⊢
        cases y <;> try exact r.elim
        exact shown_gap trivial
    · rename_i c a b
      split at h <;> cases h
      have iha := fun u (h : widA fs ts S n Γ a = some u) => widA_seen T TA h k le env e
      change Has (onBool (eval (P N) k env (fill N c)) (fun _ => run (P N) k env (fillA N a))
        (fun _ => run (P N) k env (fillA N b)) (.done [] true) .gap) e at H
      have ihb := fun u (h : widA fs ts S n Γ b = some u) => widA_seen T TA h k le env e
      refine branch_seen (S := S) (wid_seen T (by assumption)) le (f' := fun is env' _ => run (P is.length) k env' (fillA is.length a))
        (g' := fun is env' _ => run (P is.length) k env' (fillA is.length b)) H (fun _ => rfl)
        (fun h => ⟨_, iha _ (by assumption) h, ?_⟩) (fun h => ⟨_, ihb _ (by assumption) h, ?_⟩) (fun h => ?_)
      · cases e <;> simp only [Wa.lim] <;> omega
      · cases e <;> simp only [Wa.lim] <;> omega
      · cases e with
        | to v => exact absurd rfl (h v)
        | _ => simp only [Wa.lim]; omega
    · rename_i vs a
      obtain ⟨s, choice, h⟩ := withFixed_spec h
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by
        have : n ≠ 0 := by rintro rfl; cases h
        omega⟩
      change Has (runs (fun v => run (P N) (k + 1) (v :: env) (fillA N a)) vs) e at H
      obtain ⟨v, m, hv⟩ := has_runs H
      have seen := Seen.literal choice m (widA_seen T TA h (k + 1) le (v :: env) e hv)
      refine seen.mono (.refl _) fun is env' _ _ shown => ?_
      change Shown N is S (runs (fun v => run (P is.length) (k + 1) (v :: env') (fillA is.length a)) vs) e
      exact shown_runs m shown
    · rename_i d a _
      split at h
      · rename_i dom
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by
          have : n ≠ 0 := by rintro rfl; cases hu
          omega⟩
        have see := fun is env' (W : Win N is) (R : RelAll N is Γ env env') =>
          workerDomain_rel (p := P N) (q := P is.length) (T.funcs _) (T.funcs _) dom le W R
        change Has (Run.after (elements (eval (P N) (k+1) env (fill N d)))
          (runs fun v => run (P N) (k+1) (v :: env) (fillA N a))) e at H
        change Seen _ _ _ _ fun is env' => Shown N is S (Run.after
          (elements (eval (P is.length) (k+1) env' (fill is.length d)))
          (runs fun v => run (P is.length) (k+1) (v :: env') (fillA is.length a))) e
        generalize elements (eval (P N) (k+1) env (fill N d)) = r at see H
        cases r with
        | ok xs =>
          have members : ∀ is env', Win N is → RelAll N is Γ env env' → ∃ ys,
              elements (eval (P is.length) (k+1) env' (fill is.length d)) = .ok ys ∧ Members N is xs ys := by
            intro is env' W R
            have t := see is env' W R
            generalize elements (eval (P is.length) (k+1) env' (fill is.length d)) = z at t ⊢
            cases z <;> first | exact t.elim | exact ⟨_, rfl, t⟩
          obtain ⟨x, m, H⟩ := has_runs (f := fun v => run (P N) (k+1) (v :: env) (fillA N a)) (xs := xs) H
          by_cases ok : x ∈ atoms N
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ok
            have s := widA_seen T TA hu (k+1) le (atomV i :: env) e H
            have lim : Wa.lim ⟨u.to + 1, u.x + 1⟩ e = u.lim e + 1 := by cases e <;> rfl
            rw [lim]
            refine s.keep (List.mem_range.mp hi) fun is env' j W R at_ s => ?_
            obtain ⟨ys, eq, r⟩ := members is env' W R
            rw [eq]
            exact shown_runs ((r.2.2 i j at_).mp m) s
          · refine .always fun is env' W R => ?_
            obtain ⟨ys, _, r⟩ := members is env' W R
            exact absurd (r.1 _ m) ok
        | fault =>
          refine .always fun is env' W R => ?_
          have t := see is env' W R
          generalize elements (eval (P is.length) (k+1) env' (fill is.length d)) = z at t ⊢
          cases z <;> try exact t.elim
          cases e with
          | fault => exact .inr rfl
          | _ => cases H
        | gap g =>
          refine .always fun is env' W R => ?_
          have t := see is env' W R
          generalize elements (eval (P is.length) (k+1) env' (fill is.length d)) = z at t ⊢
          cases z <;> try exact t.elim
          exact shown_gap trivial
      · split at h <;> try cases h
        rename_i s dom
        have see := fun is env' (W : Win N is) (R : RelAll N is Γ env env') =>
          fixedDomain_rel (p := P N) (q := P is.length) dom le W R
        change Has (Run.after (elements (eval (P N) k env (fill N d)))
          (runs fun v => run (P N) k (v :: env) (fillA N a))) e at H
        change Seen _ _ _ _ fun is env' => Shown N is S (Run.after
          (elements (eval (P is.length) k env' (fill is.length d)))
          (runs fun v => run (P is.length) k (v :: env') (fillA is.length a))) e
        generalize elements (eval (P N) k env (fill N d)) = r at see H
        cases r with
        | ok xs =>
          obtain ⟨v, m, H⟩ := has_runs (f := fun v => run (P N) k (v :: env) (fillA N a)) (xs := xs) H
          obtain ⟨u, ids, l, len, body⟩ := widA_seen T TA h k le (v :: env) e H
          refine ⟨u, ids, l, len, fun is W sub env' R => ?_⟩
          have t := see is env' W R
          dsimp only
          generalize elements (eval (P is.length) k env' (fill is.length d)) = z at t ⊢
          cases z <;> try exact t.elim
          rename_i ys
          change FixedChoices N is s xs ys at t
          obtain ⟨rfl, keep⟩ := t
          have rel := keep v m
          exact shown_runs (f := fun v => run (P is.length) k (v :: env') (fillA is.length a)) m
            (body is W sub _ ⟨_, _, _, _, rfl, rfl, rel, R⟩)
        | fault =>
          refine .always fun is env' W R => ?_
          have t := see is env' W R
          generalize elements (eval (P is.length) k env' (fill is.length d)) = z at t ⊢
          cases z <;> try exact t.elim
          cases e with
          | fault => exact .inr rfl
          | _ => cases H
        | gap =>
          refine .always fun is env' W R => ?_
          have t := see is env' W R
          generalize elements (eval (P is.length) k env' (fill is.length d)) = z at t ⊢
          cases z <;> try exact t.elim
          exact shown_gap trivial
    · rename_i bs
      change Has (runs (run (P N) k env) (fillAs N bs)) e at H
      obtain ⟨x, m, H⟩ := has_runs H
      obtain ⟨b, mb, rfl⟩ := mem_fillAs m
      obtain ⟨u, hu, l⟩ := widArms_mem h mb
      refine (widA_seen T TA hu k le env e H).mono (.nat (l e)) fun is env' W R s => ?_
      exact shown_runs (f := run (P is.length) k env') (fillAs_mem mb) s
    · rename_i f es
      split at h <;> try cases h
      rename_i b e2
      obtain ⟨ss, e1, call⟩ := withArgs_spec h
      have step : ∀ M e, run (P M) (k + 1) e (fillA M (.call f es)) =
          Run.after (evals (eval (P M) k e) (fills M es)) fun vs => run (P M) k vs.reverse (fillA M b) := fun M e => by
        simp only [fillA, runAt, runStep, rnCall, TA, nth_fillAs e2]
        congr 1
        funext vs
        rw [frame_eq, List.append_nil]
        rfl
      simp only [step] at H ⊢
      have args : ∀ is env', Win N is → RelAll N is Γ env env' → _ := fun is env' W R =>
        args_rel (p := P N) (q := P is.length) (T.funcs _) (T.funcs _) W le R e1
      generalize evals (eval (P N) k env) (fills N es) = r at args H
      cases r with
      | ok vs =>
        obtain ⟨m, W', l, len, s⟩ := widA_seen T TA call k le vs.reverse e H
        refine ⟨m, W', l, len, fun is W sub env' R => ?_⟩
        have args := args is env' W R
        dsimp only
        generalize evals (eval (P is.length) k env') (fills is.length es) = r' at args ⊢
        cases r' <;> try exact args.elim
        exact s is W sub _ (relAll_reverse args)
      | fault =>
        refine .always fun is env' W R => ?_
        have args := args is env' W R
        generalize evals (eval (P is.length) k env') (fills is.length es) = r' at args ⊢
        cases r' <;> try exact args.elim
        cases e with
        | fault => exact .inr rfl
        | _ => cases H
      | gap g =>
        refine .always fun is env' W R => ?_
        have args := args is env' W R
        generalize evals (eval (P is.length) k env') (fills is.length es) = r' at args ⊢
        cases r' <;> try exact args.elim
        exact shown_gap trivial
    · cases h
end

/-! ## No step -/

/-- An action that gives nothing. If a model checks deadlock, a state where `next` is idle is a failure. -/
def Idle (r : Run) : Prop := Has r .gap ∨ r = .done [] false

def widAll {α} (f : α → Option (Option Nat)) : List α → Option (Option Nat)
  | [] => some (some 0)
  | a :: ts => match f a, widAll f ts with
    | some u, some w => some (lplus u w)
    | _, _ => none

/-- Even a body that is never idle leaves no transition on an empty domain. -/
def idleWidth : Option (Option Nat) → Option (Option Nat)
  | none | some (some (_ + 1)) => none
  | _ => some (some 0)

private theorem idleWidth_ok {x w} (h : idleWidth x = some w) :
    ∃ u, x = some u ∧ (∀ m, u ≠ some (m + 1)) ∧ w = some 0 := by
  match x, h with
  | some none, h => cases h; exact ⟨_, rfl, by simp, rfl⟩
  | some (some 0), h => cases h; exact ⟨_, rfl, by simp, rfl⟩

private theorem idle_body {N Γ env u is env'} {Q : List Nat → List V → Prop}
    (more : ∀ m, u ≠ some (m + 1)) (rest : Seen N Γ env u Q)
    (W : Win N is) (R : RelAll N is Γ env env') : Q is env' := by
  obtain ⟨m, ids, l, len, s⟩ := rest
  have : m = 0 := by
    cases m with
    | zero => rfl
    | succ m => exact absurd l (more m)
  have : ids = [] := List.length_eq_zero_iff.mp (by have := len.1; omega)
  subst ids
  exact s is W (fun _ h => by cases h) _ R

/-- How many atoms it takes to see that an action is idle, or `some none` if it never is. An action under `any` is idle for
every atom, so it must take none there. -/
def widB (fs : List Core) (ts : List Act) : Nat → List Sh → Act → Option (Option Nat)
  | 0, _, _ => none
  | n + 1, Γ, a => match a with
    | .ret _ => some none
    | .require c a => match wid fs n Γ c, widB fs ts n Γ a with
      | some c, some a => some (lmax (lplus c.t a) (lplus c.f (some 0)))
      | _, _ => none
    | .let_ e a => match bindingShape fs n Γ e with
      | some s => widB fs ts n (s :: Γ) a
      | none => none
    | .ite c a b => match wid fs n Γ c, widB fs ts n Γ a, widB fs ts n Γ b with
      | some c, some a, some b => some (lmax (lplus c.t a) (lplus c.f b))
      | _, _, _ => none
    | .any (.lit (.list vs)) a => withFixed Γ vs fun s =>
      if n = 0 then none else widAll (fun _ => widB fs ts n (s :: Γ) a) vs
    | .any d a => if workerDomain fs n Γ d then
        match widB fs ts n (.atom :: Γ) a with
        | none | some (some (_ + 1)) => none
        | _ => some (some 0)
      else match fixedDomain n Γ d with
        | some s => idleWidth (widB fs ts n (s :: Γ) a)
        | none => none
    | .arms bs => widAll (widB fs ts n Γ) bs
    | .call f es => match nth ts f with
      | some b => withArgs fs n Γ es fun ss => widB fs ts n ss.reverse b
      | none => none
    | _ => none

theorem join_idle {a b : Run} (h : a.join b = .done [] false) : a = .done [] false ∧ b = .done [] false := by
  cases a <;> cases b <;> simp_all [Run.join]

theorem runs_idle {α} {f : α → Run} : ∀ {xs}, runs f xs = .done [] false → ∀ x ∈ xs, f x = .done [] false
  | x :: xs, h, y, m => by
    have h := join_idle h
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact runs_idle h.2 y m

theorem idle_runs {α} {f : α → Run} : ∀ {xs}, (∀ x ∈ xs, Idle (f x)) → Idle (runs f xs)
  | [], _ => .inr rfl
  | x :: xs, h => by
    have a := h x (by simp)
    have b := idle_runs fun y m => h y (List.mem_cons_of_mem _ m)
    unfold runs
    generalize f x = r at a ⊢
    generalize runs f xs = r' at b ⊢
    rcases a with a | rfl
    · cases r with
      | gap => exact .inl trivial
      | done => exact a.elim
    · rcases b with b | rfl
      · cases r' with
        | gap => exact .inl trivial
        | done => exact b.elim
      · exact .inr rfl

section
variable {P : Nat → Prog} {fs : List Core} {ts : List Act} {N : Nat}

def Rests (P : Nat → Prog) (N : Nat) (Γ : List Sh) (k : Nat) (env : List V) (a : Act) (l : Option Nat) : Prop :=
  run (P N) k env (fillA N a) = .done [] false →
    Seen N Γ env l fun is env' => Idle (run (P is.length) k env' (fillA is.length a))

theorem branch_idle {n Γ c wc} (hc : Shows P N Γ n c wc) {k env} (le : n ≤ k) {f g : Unit → Run}
    {f' g' : List Nat → List V → Unit → Run} {l m : Option Nat}
    (h : onBool (eval (P N) k env (fill N c)) f g (.done [] true) .gap = .done [] false)
    (yes : f () = .done [] false → Seen N Γ env l fun is env' => Idle (f' is env' ()))
    (no : g () = .done [] false → Seen N Γ env m fun is env' => Idle (g' is env' ())) :
    Seen N Γ env (lmax (lplus wc.t l) (lplus wc.f m)) fun is env' =>
      Idle (onBool (eval (P is.length) k env' (fill is.length c)) (f' is env') (g' is env') (.done [] true) .gap) := by
  have hc := hc k le env
  rcases three (eval (P N) k env (fill N c)) with t | t | ⟨x, _⟩
  · rw [t] at hc h
    refine (hc.both (yes h) fun is env' W R s s' => ?_).mono .left fun _ _ _ _ h => h
    simp only [same_bool s, onBool]
    exact s'
  · rw [t] at hc h
    refine (hc.both (no h) fun is env' W R s s' => ?_).mono .right fun _ _ _ _ h => h
    simp only [same_bool s, onBool]
    exact s'
  · generalize eval (P N) k env (fill N c) = r at x h
    cases r with
    | ok u => cases u with
      | bool b => cases b <;> (have := x ⟨none, none, 0⟩; cases this)
      | _ => simp [onBool] at h
    | fault => simp [onBool] at h
    | gap => simp [onBool] at h

theorem all_idle {α Γ env} {f : α → Option (Option Nat)} {Q : α → List Nat → List V → Prop} :
    ∀ {bs w}, widAll f bs = some w → (∀ b ∈ bs, ∀ u, f b = some u → Seen N Γ env u (Q b)) →
      Seen N Γ env w fun is env' => ∀ b ∈ bs, Q b is env'
  | [], _, e, _ => by
    cases e
    exact .always fun _ _ _ _ _ h => by cases h
  | b :: bs, _, e, h => by
    unfold widAll at e
    split at e <;> cases e
    refine (h b (by simp) _ (by assumption)).both
      (all_idle (bs := bs) (f := f) (Q := Q) (by assumption) fun b m => h b (List.mem_cons_of_mem _ m))
      fun _ _ _ _ x y c m => ?_
    rcases List.mem_cons.mp m with rfl | m
    · exact x
    · exact y c m

theorem widB_seen (T : Text P fs) (TA : ∀ N, (P N).acts = fillAs N ts) : ∀ {n Γ a w}, widB fs ts n Γ a = some w →
    ∀ k, n ≤ k → ∀ env, Rests P N Γ k env a w
  | 0, _, _, _, h => by cases h
  | n + 1, Γ, a, w, h => by
    intro k le env H
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have le : n ≤ k := by omega
    unfold widB at h
    split at h
    · rename_i c
      change Run.after (eval (P N) k env (fill N c)) (fun v => .done [v] false) = _ at H
      generalize eval (P N) k env (fill N c) = x at H
      cases x <;> cases H
    · rename_i c a
      split at h <;> cases h
      have ih := widB_seen T TA (by assumption) k le env
      change onBool (eval (P N) k env (fill N c)) (fun _ => run (P N) k env (fillA N a)) (fun _ => .done [] false)
        (.done [] true) .gap = _ at H
      exact branch_idle (wid_seen T (by assumption)) le (f' := fun is env' _ => run (P is.length) k env' (fillA is.length a))
        (g' := fun _ _ _ => .done [] false) H ih fun _ => .always fun _ _ _ _ => .inr rfl
    · rename_i c a
      split at h <;> try cases h
      rename_i s i
      have rel : ∀ is env', Win N is → RelAll N is Γ env env' → _ := fun is env' W R =>
        bindingShape_rel (p := P N) (q := P is.length) (T.funcs _) (T.funcs _) W i k le env env' R
      change Run.after (eval (P N) k env (fill N c)) (fun v => run (P N) k (v :: env) (fillA N a)) = _ at H
      change Seen _ _ _ _ fun is env' => Idle
        (Run.after (eval (P is.length) k env' (fill is.length c)) fun v => run (P is.length) k (v :: env') (fillA is.length a))
      generalize eval (P N) k env (fill N c) = x at H rel
      cases x with
      | ok v =>
        obtain ⟨m, W', l, len, s⟩ := widB_seen T TA h k le (v :: env) H
        refine ⟨m, W', l, len, fun is W sub env' R => ?_⟩
        have r := rel is env' W R
        dsimp only
        generalize eval (P is.length) k env' (fill is.length c) = y at r ⊢
        cases y <;> try exact r.elim
        exact s is W sub _ ⟨_, _, _, _, rfl, rfl, r, R⟩
      | fault => cases H
      | gap => cases H
    · rename_i c a b
      split at h <;> cases h
      have iha := fun u (h : widB fs ts n Γ a = some u) => widB_seen T TA h k le env
      have ihb := fun u (h : widB fs ts n Γ b = some u) => widB_seen T TA h k le env
      change onBool (eval (P N) k env (fill N c)) (fun _ => run (P N) k env (fillA N a)) (fun _ => run (P N) k env (fillA N b))
        (.done [] true) .gap = _ at H
      exact branch_idle (wid_seen T (by assumption)) le (f' := fun is env' _ => run (P is.length) k env' (fillA is.length a))
        (g' := fun is env' _ => run (P is.length) k env' (fillA is.length b)) H (iha _ (by assumption)) (ihb _ (by assumption))
    · rename_i vs a
      obtain ⟨s, choice, h⟩ := withFixed_spec h
      split at h <;> try cases h
      rename_i enough
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      change runs (fun v => run (P N) (k + 1) (v :: env) (fillA N a)) vs = _ at H
      change Seen N Γ env w fun is env' =>
        Idle (runs (fun v => run (P is.length) (k + 1) (v :: env') (fillA is.length a)) vs)
      refine (all_idle (Q := fun v is env' =>
        Idle (run (P is.length) (k + 1) (v :: env') (fillA is.length a))) h ?_).mono (.refl _)
        fun _ _ _ _ seen => idle_runs seen
      exact fun v m _ huv => Seen.literal choice m (widB_seen T TA huv (k + 1) le (v :: env) (runs_idle H v m))
    · rename_i d a _
      split at h
      · rename_i dom
        obtain ⟨u, e, more, rfl⟩ : ∃ u, widB fs ts n (.atom :: Γ) a = some u ∧ (∀ m, u ≠ some (m + 1)) ∧ w = some 0 := by
          generalize widB fs ts n (.atom :: Γ) a = x at h
          match x, h with
          | some none, h => cases h; exact ⟨_, rfl, by simp, rfl⟩
          | some (some 0), h => cases h; exact ⟨_, rfl, by simp, rfl⟩
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by
          have : n ≠ 0 := by rintro rfl; cases e
          omega⟩
        have see := fun is env' (W : Win N is) (R : RelAll N is Γ env env') =>
          workerDomain_rel (p := P N) (q := P is.length) (T.funcs _) (T.funcs _) dom le W R
        change Run.after (elements (eval (P N) (k+1) env (fill N d)))
          (runs fun v => run (P N) (k+1) (v :: env) (fillA N a)) = _ at H
        generalize elements (eval (P N) (k+1) env (fill N d)) = x at see H
        cases x <;> try cases H
        rename_i xs
        refine .always fun is env' W R => ?_
        change Idle (Run.after (elements (eval (P is.length) (k+1) env' (fill is.length d)))
          (runs fun v => run (P is.length) (k+1) (v :: env') (fillA is.length a)))
        have t := see is env' W R
        generalize elements (eval (P is.length) (k+1) env' (fill is.length d)) = z at t ⊢
        cases z <;> try exact t.elim
        rename_i ys
        change Members N is xs ys at t
        change runs (fun v => run (P N) (k+1) (v :: env) (fillA N a)) xs = _ at H
        change Idle (runs (fun v => run (P is.length) (k+1) (v :: env') (fillA is.length a)) ys)
        refine idle_runs fun v m => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (t.2.1 v m)
        have hj := List.mem_range.mp hj
        have at_ := List.getElem?_eq_getElem (l := is) (i := j) hj
        have H := runs_idle H (atomV is[j]) ((t.2.2 _ _ at_).mpr m)
        obtain ⟨m, W', l, len, s⟩ := widB_seen T TA e (k + 1) le (atomV _ :: env) H
        have : m = 0 := by
          cases m with
          | zero => rfl
          | succ m => exact absurd l (more m)
        have : W' = [] := List.length_eq_zero_iff.mp (by have := len.1; omega)
        subst this
        exact s is W (fun _ h => by cases h) _ ⟨_, _, _, _, rfl, rfl, ⟨j, _, at_, rfl, rfl⟩, R⟩
      · split at h <;> try cases h
        rename_i s dom
        obtain ⟨u, e, more, rfl⟩ := idleWidth_ok h
        have see := fun is env' (W : Win N is) (R : RelAll N is Γ env env') =>
          fixedDomain_rel (p := P N) (q := P is.length) dom le W R
        change Run.after (elements (eval (P N) k env (fill N d)))
          (runs fun v => run (P N) k (v :: env) (fillA N a)) = _ at H
        generalize elements (eval (P N) k env (fill N d)) = x at see H
        cases x <;> try cases H
        rename_i xs
        refine .always fun is env' W R => ?_
        change Idle (Run.after (elements (eval (P is.length) k env' (fill is.length d)))
          (runs fun v => run (P is.length) k (v :: env') (fillA is.length a)))
        have t := see is env' W R
        generalize elements (eval (P is.length) k env' (fill is.length d)) = z at t ⊢
        cases z <;> try exact t.elim
        rename_i ys
        change FixedChoices N is s xs ys at t
        change runs (fun v => run (P N) k (v :: env) (fillA N a)) xs = _ at H
        change Idle (runs (fun v => run (P is.length) k (v :: env') (fillA is.length a)) ys)
        refine idle_runs fun v m => ?_
        obtain ⟨rfl, keep⟩ := t
        have rel := keep v m
        have rest := widB_seen T TA e k le (v :: env) (runs_idle H v m)
        exact idle_body more rest W ⟨_, _, _, _, rfl, rfl, rel, R⟩
    · rename_i bs
      change runs (run (P N) k env) (fillAs N bs) = _ at H
      have seen := all_idle (Q := fun b is env' =>
        Idle (run (P is.length) k env' (fillA is.length b))) h
        (fun b m _ hu => widB_seen T TA hu k le env (runs_idle H _ (fillAs_mem m)))
      refine seen.mono (.refl _) fun is env' W R s => ?_
      change Idle (runs (run (P is.length) k env') (fillAs is.length bs))
      refine idle_runs fun x m => ?_
      obtain ⟨b, mb, rfl⟩ := mem_fillAs m
      exact s b mb
    · rename_i f es
      split at h <;> try cases h
      rename_i b e2
      obtain ⟨ss, e1, call⟩ := withArgs_spec h
      have step : ∀ M e, run (P M) (k + 1) e (fillA M (.call f es)) =
          Run.after (evals (eval (P M) k e) (fills M es)) fun vs => run (P M) k vs.reverse (fillA M b) := fun M e => by
        simp only [fillA, runAt, runStep, rnCall, TA, nth_fillAs e2]
        congr 1
        funext vs
        rw [frame_eq, List.append_nil]
        rfl
      simp only [step] at H ⊢
      have args : ∀ is env', Win N is → RelAll N is Γ env env' → _ := fun is env' W R =>
        args_rel (p := P N) (q := P is.length) (T.funcs _) (T.funcs _) W le R e1
      generalize evals (eval (P N) k env) (fills N es) = r at args H
      cases r with
      | ok vs =>
        obtain ⟨m, W', l, len, s⟩ := widB_seen T TA call k le vs.reverse H
        refine ⟨m, W', l, len, fun is W sub env' R => ?_⟩
        have args := args is env' W R
        dsimp only
        generalize evals (eval (P is.length) k env') (fills is.length es) = r' at args ⊢
        cases r' <;> try exact args.elim
        exact s is W sub _ (relAll_reverse args)
      | fault => cases H
      | gap => cases H
    · cases h
end

end F0.V11.Family
