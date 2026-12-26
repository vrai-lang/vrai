import FamilyForm
import FamilyAct

/-!
# Paths: what a step can do

A step of a state that is not known is a finite list of paths. A path has names, one for each `any` that it enters, the formulas that let
it pass, and the state that it gives (`Path`). `paths_sound` says that each next state comes from a path.

`fine` accepts an action that has no fault and no gap on any branch and gives states of the declared kind only (`fine_sound`).
`stuck` is the formula that no path lets the step pass (`stuck_sound`).
-/

namespace F0.V11.Family
open SourceSem (Gap Res)

-- Not every lemma mentions an element.
set_option linter.unusedSectionVars false
variable [Elems]

/-- A formula, and the names that stand for its first ones. -/
structure Hyp where
  names : List Nat
  form : Form

def look (σ : List Nat) (k : Nat) : Nat := (nth σ k).getD 0

def Hyp.holds (N : Nat) (v : V) (ν : Nat → Nat) (h : Hyp) : Prop :=
  Family.holds N v h.names.length (fun k => ν (look h.names k)) h.form

/-- The names 0, 1, ... as they are. -/
def own (d : Nat) : List Nat := List.range d

structure Path where
  names : Nat
  hyps : List Hyp
  post : Cl

def Path.given (h : Hyp) (q : Path) : Path := { q with hyps := h :: q.hyps }

section
variable (fs : List Core) (ts : List Act) (S : Kd)

def fineAll (f : Act → Bool) : List Act → Bool
  | [] => true
  | a :: bs => f a && fineAll f bs

def fine : Nat → List Kd → Act → Bool
  | 0, _, _ => false
  | n + 1, Γ, a => match a with
    | .ret e => match kd fs n Γ e with
      | some k => k.le S
      | none => false
    | .require c a => match kd fs n Γ c with
      | some .bool => fine n Γ a
      | _ => false
    | .let_ e a => match kd fs n Γ e with
      | some k => fine n (k :: Γ) a
      | none => false
    | .ite c a b => match kd fs n Γ c with
      | some .bool => fine n Γ a && fine n Γ b
      | _ => false
    | .any everyAtom a => fine n (.name :: Γ) a
    | .arms bs => fineAll (fine n Γ) bs
    | .call f es => match kds (kd fs n Γ) es, nth ts f with
      | some ks, some b => fine n ks.reverse b
      | _, _ => false
    | _ => false

def pathsAll (f : Act → Option (List Path)) : List Act → Option (List Path)
  | [] => some []
  | a :: bs => match f a, pathsAll f bs with
    | some ps, some qs => some (ps ++ qs)
    | _, _ => none

/-- The formula that a condition is `pos`, about the names so far only. -/
def guard (n d : Nat) (Γ : List Cl) (c : Core) (pos : Bool) : Option Form := match go fs S n d Γ c [] [1] pos with
  | some f => if f.under d then some f else none
  | none => none

def paths : Nat → Nat → List Cl → Act → Option (List Path)
  | 0, _, _, _ => none
  | n + 1, d, Γ, a => match a with
    | .ret e => some [⟨d, [], .clo Γ e S⟩]
    | .require c a => match guard fs S n d Γ c true, paths n d Γ a with
      | some f, some ps => some (ps.map (Path.given ⟨own d, f⟩))
      | _, _ => none
    | .let_ e a => match kd fs n (Γ.map (Cl.kd S)) e with
      | some k => paths n d (.clo Γ e k :: Γ) a
      | none => none
    | .ite c a b => match guard fs S n d Γ c true, guard fs S n d Γ c false, paths n d Γ a, paths n d Γ b with
      | some f, some g, some ps, some qs => some (ps.map (Path.given ⟨own d, f⟩) ++ qs.map (Path.given ⟨own d, g⟩))
      | _, _, _, _ => none
    | .any everyAtom a => paths n (d + 1) (.name d :: Γ) a
    | .arms bs => pathsAll (paths n d Γ) bs
    | .call f es => match closures (kd fs n (Γ.map (Cl.kd S))) Γ es, nth ts f with
      | some cs, some b => paths n d cs.reverse b
      | _, _ => none
    | _ => none

def stuckAll (f : Act → Option Form) : List Act → Option Form
  | [] => some .tt
  | a :: bs => both mkAnd (f a) (stuckAll f bs)

def stuck : Nat → Nat → List Cl → Act → Option Form
  | 0, _, _, _ => none
  | n + 1, d, Γ, a => match a with
    | .ret _ => some .ff
    | .require c a => both mkOr (go fs S n d Γ c [] [1] false) (stuck n d Γ a)
    | .let_ e a => match kd fs n (Γ.map (Cl.kd S)) e with
      | some k => stuck n d (.clo Γ e k :: Γ) a
      | none => none
    | .ite c a b => cond (go fs S n d Γ c [] [1] true) (go fs S n d Γ c [] [1] false) (stuck n d Γ a) (stuck n d Γ b)
    | .any everyAtom a => (stuck n (d + 1) (.name d :: Γ) a).map .all
    | .arms bs => stuckAll (stuck n d Γ) bs
    | .call f es => match closures (kd fs n (Γ.map (Cl.kd S))) Γ es, nth ts f with
      | some cs, some b => stuck n d cs.reverse b
      | _, _ => none
    | _ => none
end

theorem run_require {p : Prog} {N k env c a} : run p (k + 1) env (fillA N (.require c a)) =
    onBool (eval p k env (fill N c)) (fun _ => run p k env (fillA N a)) (fun _ => .done [] false) (.done [] true) .gap := rfl
theorem run_ite {p : Prog} {N k env c a b} : run p (k + 1) env (fillA N (.ite c a b)) =
    onBool (eval p k env (fill N c)) (fun _ => run p k env (fillA N a)) (fun _ => run p k env (fillA N b)) (.done [] true) .gap := rfl

/-! ## No fault and no gap -/

/-- Only states with the property. Only if `b` is false may there be a fault or a gap. -/
def Runs (b : Prop) (Q : V → Prop) : Run → Prop
  | .done ws f => (∀ w ∈ ws, Q w) ∧ (f = true → ¬b)
  | .gap _ => ¬b

theorem Runs.mono {b c : Prop} {Q : V → Prop} {r} (h : Runs b Q r) (le : c → b) : Runs c Q r := by
  cases r with
  | gap => exact fun x => h (le x)
  | done => exact ⟨h.1, fun e x => h.2 e (le x)⟩

theorem Runs.join {b : Prop} {Q : V → Prop} {r s} (h : Runs b Q r) (k : Runs b Q s) : Runs b Q (r.join s) := by
  cases r with
  | gap => exact h
  | done =>
    cases s with
    | gap => exact k
    | done =>
      refine ⟨fun w m => (List.mem_append.mp m).elim (h.1 w) (k.1 w), fun e => ?_⟩
      rcases Bool.or_eq_true_iff.mp e with e | e
      · exact h.2 e
      · exact k.2 e

theorem runs_runs {α} {b : Prop} {Q : V → Prop} {f : α → Run} : ∀ {xs}, (∀ x ∈ xs, Runs b Q (f x)) → Runs b Q (runs f xs)
  | [], _ => ⟨fun _ m => (by cases m), fun e => by cases e⟩
  | x :: _, h => (h x (by simp)).join (runs_runs fun y m => h y (List.mem_cons_of_mem _ m))

theorem Gives.after {α} {b : Prop} {Q : α → Prop} {R : V → Prop} {r : Res α} {f : α → Run} (h : Gives b Q r) (k : ∀ a, Q a → Runs b R (f a)) :
    Runs b R (Run.after r f) := by
  cases r with
  | ok a => exact k a h
  | fault => exact ⟨fun _ m => (by cases m), fun _ => h⟩
  | gap => exact h

theorem fineAll_mem {f : Act → Bool} {a} : ∀ {bs}, fineAll f bs = true → a ∈ bs → f a = true
  | b :: bs, h, m => by
    have h := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact fineAll_mem h.2 m

theorem run_ok {b : Prop} {N : Nat} {Q : V → Prop} {r : Res V} {yes no : Unit → Run} (h : Gives b (Is N .bool) r) (y : Runs b Q (yes ()))
    (n : Runs b Q (no ())) : Runs b Q (onBool r yes no (.done [] true) .gap) :=
  on_bool (Q := Runs b Q) h y n (fun c => ⟨fun _ m => (by cases m), fun _ => c⟩) fun c _ => c

variable {p : Prog} {fs : List Core} {ts : List Act} {S : Kd} {N : Nat}

theorem fine_sound (T : p.funcs = fills N fs) (A : p.acts = fillAs N ts) : ∀ n {Γ a}, fine fs ts S n Γ a = true → ∀ k env, IsAll N Γ env →
    Runs (4 * n ≤ k) (Is N S) (run p k env (fillA N a))
  | 0, _, _, h => by cases h
  | n + 1, Γ, a, h => by
    intro k env R
    cases k with
    | zero => exact fun c => by omega
    | succ k =>
    have see : ∀ {e K}, kd fs n Γ e = some K → Gives (4 * (n + 1) ≤ k + 1) (Is N K) (eval p k env (fill N e)) :=
      fun h => (kd_sound T n h k env R).mono (by omega) fun _ => id
    have ih : ∀ {Γ a env}, fine fs ts S n Γ a = true → IsAll N Γ env → Runs (4 * (n + 1) ≤ k + 1) (Is N S) (run p k env (fillA N a)) :=
      fun h R => (fine_sound T A n h k _ R).mono (by omega)
    unfold fine at h
    split at h
    · split at h <;> try cases h
      rename_i e1
      exact (see e1).after fun v i => ⟨fun w m => (by cases List.mem_singleton.mp m; exact is_le h i), fun e => by cases e⟩
    · split at h <;> try cases h
      rename_i e1
      exact run_ok (yes := fun _ => run p k env (fillA N _)) (no := fun _ => .done [] false) (see e1) (ih h R) ⟨fun _ m => (by cases m), fun e => by cases e⟩
    · split at h <;> try cases h
      rename_i e1
      exact (see e1).after fun v i => ih h ⟨v, env, rfl, i, R⟩
    · split at h <;> try cases h
      rename_i e1
      have h := Bool.and_eq_true_iff.mp h
      exact run_ok (yes := fun _ => run p k env (fillA N _)) (no := fun _ => run p k env (fillA N _)) (see e1) (ih h.1 R) (ih h.2 R)
    · have pos : 0 < n := by cases n with | zero => cases h | succ => omega
      cases k with
      | zero => exact fun c => by omega
      | succ k =>
      refine runs_runs fun x m => ?_
      obtain ⟨i, l, rfl⟩ := List.mem_map.mp m
      exact ih h ⟨_, _, rfl, ⟨i, List.mem_range.mp l, rfl⟩, R⟩
    · refine runs_runs fun x m => ?_
      obtain ⟨b, mb, rfl⟩ := mem_fillAs m
      exact ih (fineAll_mem h mb) R
    · split at h <;> try cases h
      rename_i e1 e2
      refine (kds_gives (f := eval p k env) (fun e K h => see h) e1).after fun vs i => ?_
      simp only [A, nth_fillAs e2, frame_eq, List.append_nil]
      exact ih h (isAll_reverse i)
    · cases h

/-! ## Each next state comes from a path -/

theorem mem_join {r s : Run} {ws f w} (h : r.join s = .done ws f) (m : w ∈ ws) :
    (∃ us g, r = .done us g ∧ w ∈ us) ∨ ∃ us g, s = .done us g ∧ w ∈ us := by
  cases r <;> cases s <;> cases h
  rcases List.mem_append.mp m with m | m
  · exact .inl ⟨_, _, rfl, m⟩
  · exact .inr ⟨_, _, rfl, m⟩

theorem mem_runs {α} {f : α → Run} {w} : ∀ {xs ws g}, runs f xs = .done ws g → w ∈ ws → ∃ x ∈ xs, ∃ us g, f x = .done us g ∧ w ∈ us
  | [], _, _, h, m => by cases h; cases m
  | x :: xs, _, _, h, m => by
    rcases mem_join h m with ⟨us, g, e, m⟩ | ⟨us, g, e, m⟩
    · exact ⟨x, by simp, us, g, e, m⟩
    · obtain ⟨y, my, r⟩ := mem_runs e m
      exact ⟨y, List.mem_cons_of_mem _ my, r⟩

theorem mem_after {α} {r : Res α} {f : α → Run} {ws g w} (h : Run.after r f = .done ws g) (m : w ∈ ws) : ∃ a, r = .ok a ∧ f a = .done ws g := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | fault => cases h; cases m
  | gap => cases h

theorem mem_bool {r : Res V} {yes no : Unit → Run} {ws g w} (h : onBool r yes no (.done [] true) .gap = .done ws g) (m : w ∈ ws) :
    ∃ b, r = .ok (.bool b) ∧ (if b then yes () else no ()) = .done ws g := by
  cases r with
  | ok v =>
    cases v with
    | bool b => cases b <;> exact ⟨_, rfl, h⟩
    | _ => cases h
  | fault => cases h; cases m
  | gap => cases h

theorem nth_range {n k : Nat} (l : k < n) : nth (List.range n) k = some k := by
  have : ∀ (xs : List Nat) i, nth xs i = xs[i]? := fun xs => by
    induction xs with
    | nil => intro i; rfl
    | cons x xs ih => intro i; cases i with
      | zero => rfl
      | succ i => exact ih i
  rw [this, List.getElem?_range l]

theorem own_holds {v ν d} {f : Form} (u : f.under d = true) (h : holds N v d ν f) : Hyp.holds N v ν ⟨own d, f⟩ := by
  unfold Hyp.holds
  simp only [own, List.length_range]
  exact (holds_agree u fun k l => by simp [look, nth_range l]).mp h

/-- The path fits the names `ν` and gives `w`. -/
def Path.Gives (p : Prog) (N : Nat) (v : V) (ν : Nat → Nat) (q : Path) (w : V) : Prop :=
  (∀ h ∈ q.hyps, h.holds N v ν) ∧ Den p N v q.names ν q.post w

theorem pathsAll_mem {f : Act → Option (List Path)} {a} : ∀ {bs ps}, pathsAll f bs = some ps → a ∈ bs → ∃ qs, f a = some qs ∧ ∀ q ∈ qs, q ∈ ps
  | b :: bs, _, h, m => by
    unfold pathsAll at h
    split at h <;> cases h
    rename_i e1 e2
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, e1, fun q m => List.mem_append_left _ m⟩
    · obtain ⟨qs, e, s⟩ := pathsAll_mem e2 m
      exact ⟨qs, e, fun q m => List.mem_append_right _ (s q m)⟩

variable {v : V}

theorem guard_holds (T : p.funcs = fills N fs) (s : Is N S v) {n d Γ c b f k env ν} (h : guard fs S n d Γ c b = some f) (B : ∀ k, ν k < N)
    (D : Dens p N v d ν Γ env) (E : eval p k env (fill N c) = .ok (.bool b)) : f.under d = true ∧ holds N v d ν f := by
  unfold guard at h
  split at h <;> try cases h
  rename_i e1
  split at h <;> cases h
  rename_i u
  refine ⟨u, ((go_sound T s n).says (st := []) B D E rfl f e1).mp ?_⟩
  cases b <;> rfl

theorem given_gives {ν ν' : Nat → Nat} {d f} {q : Path} {w} (u : f.under d = true) (h : holds N v d ν f) (a : ∀ k, k < d → ν k = ν' k)
    (g : q.Gives p N v ν' w) : (Path.given ⟨own d, f⟩ q).Gives p N v ν' w :=
  ⟨fun h' m => (List.mem_cons.mp m).elim (fun e => e ▸ own_holds u ((holds_agree u a).mp h)) (g.1 h'), g.2⟩

theorem closures_kinds {f : Core → Option Kd} {Γ : List Cl} : ∀ {es cs}, closures f Γ es = some cs → kds f es = some (cs.map (Cl.kd S))
  | [], _, h => by cases h; rfl
  | e :: es, _, h => by
    unfold closures at h
    split at h <;> cases h
    rename_i e1 e2
    simp only [kds, e1, closures_kinds e2, List.map_cons, Cl.kd]

theorem paths_sound (T : p.funcs = fills N fs) (A : p.acts = fillAs N ts) (s : Is N S v) : ∀ n {d Γ a ps},
    paths fs ts S n d Γ a = some ps → fine fs ts S n (Γ.map (Cl.kd S)) a = true → ∀ {ν k env ws g w}, (∀ k, ν k < N) → Dens p N v d ν Γ env →
    run p k env (fillA N a) = .done ws g → w ∈ ws → ∃ q ∈ ps, ∃ ν' : Nat → Nat, (∀ k, k < d → ν k = ν' k) ∧ (∀ k, ν' k < N) ∧ q.Gives p N v ν' w
  | 0, _, _, _, _, h, _ => by cases h
  | n + 1, d, Γ, a, ps, h, ok => by
    rename_i ν k env ws g w
    intro B D r m
    cases k with
    | zero => cases r
    | succ k =>
    have K := dens_kd s B D
    have ih := @paths_sound T A s n
    unfold paths at h
    unfold fine at ok
    split at h
    · cases h
      dsimp only at ok
      split at ok <;> try cases ok
      rename_i e1
      obtain ⟨x, E, e2⟩ := mem_after r m
      cases e2
      cases List.mem_singleton.mp m
      have i := kd_sound T n e1 k env K
      rw [show eval p k env (fill N _) = .ok w from E] at i
      exact ⟨_, List.mem_singleton.mpr rfl, ν, fun _ _ => rfl, B, fun _ m => (by cases m), k, env, D, E, is_le ok i⟩
    · split at h <;> cases h
      rename_i e1 e2
      dsimp only at ok
      split at ok <;> try cases ok
      rw [run_require] at r
      obtain ⟨b, E, e3⟩ := mem_bool r m
      cases b with
      | false => cases e3; cases m
      | true =>
      obtain ⟨u, hf⟩ := guard_holds T s e1 B D E
      obtain ⟨q, mq, ν', a, B', g⟩ := ih e2 ok B D e3 m
      exact ⟨_, List.mem_map.mpr ⟨q, mq, rfl⟩, ν', a, B', given_gives u hf a g⟩
    · split at h <;> try cases h
      rename_i e a _ K1 e1
      dsimp only at ok
      rw [e1] at ok
      obtain ⟨x, E, e3⟩ := mem_after r m
      have i := kd_sound T n e1 k env K
      rw [show eval p k env (fill N _) = .ok x from E] at i
      have D' : Dens p N v d ν (.clo Γ e K1 :: Γ) (x :: env) := ⟨x, env, rfl, ⟨k, env, D, E, i⟩, D⟩
      exact ih h ok B D' e3 m
    · split at h <;> cases h
      rename_i e1 e2 e3 e4
      dsimp only at ok
      split at ok <;> try cases ok
      have ok := Bool.and_eq_true_iff.mp ok
      rw [run_ite] at r
      obtain ⟨b, E, e5⟩ := mem_bool r m
      cases b with
      | true =>
        obtain ⟨u, hf⟩ := guard_holds T s e1 B D E
        obtain ⟨q, mq, ν', a, B', g⟩ := ih e3 ok.1 B D e5 m
        exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨q, mq, rfl⟩), ν', a, B', given_gives u hf a g⟩
      | false =>
        obtain ⟨u, hf⟩ := guard_holds T s e2 B D E
        obtain ⟨q, mq, ν', a, B', g⟩ := ih e4 ok.2 B D e5 m
        exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨q, mq, rfl⟩), ν', a, B', given_gives u hf a g⟩
    · cases k with
      | zero => cases r
      | succ k =>
      obtain ⟨x, mx, us, g', e3, m⟩ := mem_runs r m
      obtain ⟨i, l, rfl⟩ := List.mem_map.mp mx
      have l := List.mem_range.mp l
      have D' : Dens p N v (d + 1) (bind ν d i) (.name d :: Γ) (atomV i :: env) := ⟨_, _, rfl, ⟨Nat.lt_succ_self d, by simp [bind]⟩,
        dens_agree (fun k l => by simp [bind, Nat.ne_of_lt l]) (Nat.le_succ d) D⟩
      obtain ⟨q, mq, ν', a, B', g⟩ := ih h ok (fun k => by unfold bind; split; exact l; exact B k) D' e3 m
      exact ⟨q, mq, ν', fun k l => by rw [← a k (by omega)]; simp [bind, Nat.ne_of_lt l], B', g⟩
    · obtain ⟨x, mx, us, g', e3, m⟩ := mem_runs r m
      obtain ⟨b, mb, rfl⟩ := mem_fillAs mx
      obtain ⟨qs, e1, sub⟩ := pathsAll_mem h mb
      obtain ⟨q, mq, r⟩ := ih e1 (fineAll_mem ok mb) B D e3 m
      exact ⟨q, sub q mq, r⟩
    · split at h <;> try cases h
      rename_i e1 e2
      obtain ⟨vs, E, e3⟩ := mem_after r m
      simp only [A, nth_fillAs e2, frame_eq, List.append_nil] at e3
      have D' := dens_reverse (closures_sound T s B D e1 E)
      dsimp only at ok
      rw [closures_kinds (S := S) e1, e2] at ok
      dsimp only at ok
      rw [← List.map_reverse] at ok
      exact ih h ok B D' e3 m
    · cases h

/-! ## No path -/

theorem join_none {r s : Run} (h : r.join s = .done [] false) : r = .done [] false ∧ s = .done [] false := by
  cases r <;> cases s <;> simp_all [Run.join]

theorem runs_none {α} {f : α → Run} : ∀ {xs}, runs f xs = .done [] false → ∀ x ∈ xs, f x = .done [] false
  | x :: xs, h, y, m => by
    have h := join_none h
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact runs_none h.2 y m

theorem after_none {α} {r : Res α} {f : α → Run} (h : Run.after r f = .done [] false) : ∃ a, r = .ok a ∧ f a = .done [] false := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | _ => cases h

theorem bool_none {r : Res V} {yes no : Unit → Run} (h : onBool r yes no (.done [] true) .gap = .done [] false) :
    ∃ b, r = .ok (.bool b) ∧ (if b then yes () else no ()) = .done [] false := by
  cases r with
  | ok v =>
    cases v with
    | bool b => cases b <;> exact ⟨_, rfl, h⟩
    | _ => cases h
  | _ => cases h

theorem stuckAll_holds {f : Act → Option Form} {d ν} : ∀ {bs φ}, stuckAll f bs = some φ → (∀ a ∈ bs, ∀ ψ, f a = some ψ → holds N v d ν ψ) →
    holds N v d ν φ
  | [], _, h, _ => by cases h; trivial
  | a :: bs, _, h, k => by
    obtain ⟨x, y, e1, e2, rfl⟩ := both_some h
    exact mkAnd_iff.mpr ⟨k a (by simp) x e1, stuckAll_holds e2 fun b m => k b (List.mem_cons_of_mem _ m)⟩

theorem stuck_sound (T : p.funcs = fills N fs) (A : p.acts = fillAs N ts) (s : Is N S v) : ∀ n {d Γ a φ},
    stuck fs ts S n d Γ a = some φ → ∀ {ν k env}, (∀ k, ν k < N) → Dens p N v d ν Γ env →
    run p k env (fillA N a) = .done [] false → holds N v d ν φ
  | 0, _, _, _, _, h => by cases h
  | n + 1, d, Γ, a, φ, h => by
    rename_i ν k env
    intro B D r
    cases k with
    | zero => cases r
    | succ k =>
    have K := dens_kd s B D
    have ih := @stuck_sound T A s n
    have test : ∀ {c b f}, go fs S n d Γ c [] [1] b = some f → eval p k env (fill N c) = .ok (.bool b) → holds N v d ν f := fun {c b f} e E => by
      refine ((go_sound T s n).says (st := []) B D E rfl f e).mp ?_
      cases b <;> rfl
    unfold stuck at h
    split at h
    · obtain ⟨x, _, e⟩ := after_none r
      cases e
    · obtain ⟨x, y, e1, e2, rfl⟩ := both_some h
      rw [run_require] at r
      obtain ⟨b, E, e3⟩ := bool_none r
      cases b with
      | false => exact mkOr_iff.mpr (.inl (test e1 E))
      | true => exact mkOr_iff.mpr (.inr (ih e2 B D e3))
    · split at h <;> try cases h
      rename_i e a _ K1 e1
      obtain ⟨x, E, e3⟩ := after_none r
      have i := kd_sound T n e1 k env K
      rw [show eval p k env (fill N _) = .ok x from E] at i
      have D' : Dens p N v d ν (.clo Γ e K1 :: Γ) (x :: env) := ⟨x, env, rfl, ⟨k, env, D, E, i⟩, D⟩
      exact ih h B D' e3
    · obtain ⟨x, y, h1, h2, rfl⟩ := both_some h
      obtain ⟨c1, a1, e1, e2, rfl⟩ := both_some h1
      obtain ⟨c2, a2, e3, e4, rfl⟩ := both_some h2
      rw [run_ite] at r
      obtain ⟨b, E, e5⟩ := bool_none r
      cases b with
      | true => exact mkOr_iff.mpr (.inl (mkAnd_iff.mpr ⟨test e1 E, ih e2 B D e5⟩))
      | false => exact mkOr_iff.mpr (.inr (mkAnd_iff.mpr ⟨test e3 E, ih e4 B D e5⟩))
    · obtain ⟨f, h', rfl⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | zero => cases r
      | succ k =>
      intro i l
      have D' : Dens p N v (d + 1) (bind ν d i) (.name d :: Γ) (atomV i :: env) := ⟨_, _, rfl, ⟨Nat.lt_succ_self d, by simp [bind]⟩,
        dens_agree (fun k l => by simp [bind, Nat.ne_of_lt l]) (Nat.le_succ d) D⟩
      exact ih h' (fun k => by unfold bind; split; exact l; exact B k) D' (runs_none r _ (List.mem_map.mpr ⟨i, List.mem_range.mpr l, rfl⟩))
    · exact stuckAll_holds h fun b m ψ e => ih e B D (runs_none r _ (fillAs_mem m))
    · split at h <;> try cases h
      rename_i e1 e2
      obtain ⟨vs, E, e3⟩ := after_none r
      simp only [A, nth_fillAs e2, frame_eq, List.append_nil] at e3
      exact ih h B (dens_reverse (closures_sound T s B D e1 E)) e3
    · cases h

end F0.V11.Family
