import FamilyWindow

/-!
# Steps on a view

`widA` bounds how many atoms it takes to see what an action gives: one for each `any` that it enters, and those that decide its
guards. The step of a view that keeps them gives the same (`widA_seen`), or it has a gap, which the check of the
small states refuses.
-/

namespace F0.V11.Family
open SourceSem (Gap Res)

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

def widArms (f : Act → Option Wa) : List Act → Option Wa
  | [] => some ⟨0, 0⟩
  | a :: ts => match f a, widArms f ts with
    | some u, some w => some ⟨max u.to w.to, max u.x w.x⟩
    | _, _ => none

/-- `fs` and `ts` are the functions and the actions of the program, and `S` is the shape of its states. -/
def widA (fs : List Core) (ts : List Act) (S : Sh) : Nat → List Sh → Act → Option Wa
  | 0, _, _ => none
  | n + 1, Γ, a => match a with
    | .ret e => if chk n Γ e S then some ⟨0, 0⟩ else none
    | .require c a => match wid fs n Γ c, widA fs ts S n Γ a with
      | some c, some a => some ⟨c.t.getD 0 + a.to, max c.x (c.t.getD 0 + a.x)⟩
      | _, _ => none
    | .let_ e a => match inf n Γ e with
      | some s => widA fs ts S n (s :: Γ) a
      | none => none
    | .ite c a b => match wid fs n Γ c, widA fs ts S n Γ a, widA fs ts S n Γ b with
      | some c, some a, some b => some ⟨max (c.t.getD 0 + a.to) (c.f.getD 0 + b.to),
          max c.x (max (c.t.getD 0 + a.x) (c.f.getD 0 + b.x))⟩
      | _, _, _ => none
    | .any everyAtom a => (widA fs ts S n (.atom :: Γ) a).map fun w => ⟨w.to + 1, w.x + 1⟩
    | .arms bs => widArms (widA fs ts S n Γ) bs
    | .call f es => match infs (inf n Γ) es, nth ts f with
      | some ss, some b => widA fs ts S n ss.reverse b
      | _, _ => none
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
      refine .always fun is env' W R => ?_
      have r := chk_rel (p := P N) (q := P is.length) W ok k le env env' R
      change Has (Run.after (eval (P N) k env (fill N c)) fun v => .done [v] false) e at H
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
        inf_rel (p := P N) (q := P is.length) W i k le env env' R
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
    · rename_i a
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by
        have : n ≠ 0 := by rintro rfl; cases hu
        omega⟩
      change Has (runs (fun v => run (P N) (k + 1) (v :: env) (fillA N a)) (atoms N)) e at H
      obtain ⟨v, m, H⟩ := has_runs H
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp m
      have hi := List.mem_range.mp hi
      have s := widA_seen T TA hu (k + 1) le (atomV i :: env) e H
      have lim : Wa.lim ⟨u.to + 1, u.x + 1⟩ e = u.lim e + 1 := by cases e <;> rfl
      rw [lim]
      refine s.keep hi fun is env' j W R at_ s => ?_
      have hj := (List.getElem?_eq_some_iff.mp at_).1
      change Shown N is S (runs (fun v => run (P is.length) (k + 1) (v :: env') (fillA is.length a)) (atoms is.length)) e
      exact shown_runs (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) s
    · rename_i bs
      change Has (runs (run (P N) k env) (fillAs N bs)) e at H
      obtain ⟨x, m, H⟩ := has_runs H
      obtain ⟨b, mb, rfl⟩ := mem_fillAs m
      obtain ⟨u, hu, l⟩ := widArms_mem h mb
      refine (widA_seen T TA hu k le env e H).mono (.nat (l e)) fun is env' W R s => ?_
      exact shown_runs (f := run (P is.length) k env') (fillAs_mem mb) s
    · rename_i f es
      split at h <;> try cases h
      rename_i ss b e1 e2
      have step : ∀ M e, run (P M) (k + 1) e (fillA M (.call f es)) =
          Run.after (evals (eval (P M) k e) (fills M es)) fun vs => run (P M) k vs.reverse (fillA M b) := fun M e => by
        simp only [fillA, runAt, runStep, rnCall, TA, nth_fillAs e2]
        congr 1
        funext vs
        rw [frame_eq, List.append_nil]
        rfl
      simp only [step] at H ⊢
      have args : ∀ is env', Win N is → RelAll N is Γ env env' → _ := fun is env' W R =>
        infs_rel (p := P N) (q := P is.length) W le R e1
      generalize evals (eval (P N) k env) (fills N es) = r at args H
      cases r with
      | ok vs =>
        obtain ⟨m, W', l, len, s⟩ := widA_seen T TA h k le vs.reverse e H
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

end F0.V11.Family
