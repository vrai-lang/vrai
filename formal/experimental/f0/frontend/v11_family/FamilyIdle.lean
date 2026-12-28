import FamilyAct

/-!
# Repeated guards in a deadlock check

If several alternatives return immediately after testing the same predicate on
the same state, their failure needs only one set of witnesses. Keep the depth
in the key too, so the evaluations have exactly the same remaining fuel.
Through a local guard and a call forwarding just the state, the environment
stays fixed. Everywhere else use the ordinary bound for that entire subtree.
-/

namespace F0.V11.Family.IdleCheck
open SourceSem (Res)
set_option linter.unusedSectionVars false
variable [Elems]

abbrev Key := Nat × Nat

structure Plan where
  extra : Nat
  guards : List Key

def combine (f : Act → Option Plan) : List Act → Option Plan
  | [] => some ⟨0, []⟩
  | a :: bs => match f a, combine f bs with
    | some p, some q => some ⟨p.extra + q.extra, p.guards ++ q.guards⟩
    | _, _ => none

def plain (fs : List Core) (ts : List Act) (S : Sh) (n : Nat) (a : Act) : Option Plan :=
  (widB fs ts n [S] a).map fun w => ⟨w.getD 0, []⟩

def plan (fs : List Core) (ts : List Act) (S : Sh) : Nat → Act → Option Plan
  | 0, _ | 1, _ => none
  | n + 2, a => match a with
    | .arms bs => combine (plan fs ts S (n + 1)) bs
    | .call f [.var 0] => (nth ts f).bind (plan fs ts S (n + 1))
    | .require (.call f [.var 0]) (.ret _) => some ⟨0, [(n + 1, f)]⟩
    | .require c b =>
      if chk fs (n + 1) [S] c .bool then plan fs ts S (n + 1) b
      else plain fs ts S (n + 2) a
    | _ => plain fs ts S (n + 2) a

def test (k : Key) : Core := .call k.2 [.var 0]

def cost (fs : List Core) (S : Sh) : List Key → Option Nat
  | [] => some 0
  | k :: ks => match wid fs k.1 [S] (test k), cost fs S ks with
    | some w, some c => some (w.f.getD 0 + c)
    | _, _ => none

variable {P : Nat → Prog} {N : Nat} {fs : List Core} {ts : List Act} {S : Sh} {v : V} {d : Nat}

/-- For each guard that returned false on the original state, its view also returns false. -/
def Observed (P : Nat → Prog) (N d : Nat) (v : V) (ks : List Key) (is : List Nat) (env : List V) : Prop :=
  ∀ k ∈ ks, eval (P N) (d + k.1) [v] (fill N (test k)) = .ok (.bool false) →
    eval (P is.length) (d + k.1) env (fill is.length (test k)) = .ok (.bool false)

theorem most_get (l : Option Nat) : Most l (some (l.getD 0)) := by
  rintro k rfl
  exact ⟨k, rfl, Nat.le_refl _⟩

theorem observed (T : Text P fs) : ∀ {ks c}, cost fs S ks = some c →
    Seen N [S] [v] (some c) (Observed P N d v ks)
  | [], _, h => by
    cases h
    exact .always fun _ _ _ _ _ m => by cases m
  | k :: ks, _, h => by
    unfold cost at h
    split at h <;> cases h
    rename_i w c hw hc
    have one : Seen N [S] [v] (some (w.f.getD 0)) (Observed P N d v [k]) := by
      by_cases bad : eval (P N) (d + k.1) [v] (fill N (test k)) = .ok (.bool false)
      · have view := wid_seen (N := N) T hw (d + k.1) (by omega) [v]
        rw [bad] at view
        refine view.mono (most_get w.f) ?_
        intro is env W R r i m _
        cases List.mem_singleton.mp m
        exact same_bool r
      · refine .always ?_
        intro is env W R i m e
        cases List.mem_singleton.mp m
        exact (bad e).elim
    refine one.both (observed T hc) ?_
    intro is env W R x y i m
    rcases List.mem_cons.mp m with rfl | m
    · exact x i (by simp)
    · exact y i m

def Blocks (P : Nat → Prog) (N : Nat) (S : Sh) (d n : Nat) (v : V) (a : Act) (p : Plan) : Prop :=
  run (P N) (d + n) [v] (fillA N a) = .done [] false →
    Seen N [S] [v] (some p.extra) fun is env => Observed P N d v p.guards is env →
      Idle (run (P is.length) (d + n) env (fillA is.length a))

theorem plain_blocks (T : Text P fs) (TA : ∀ N, (P N).acts = fillAs N ts)
    {n a p} (h : plain fs ts S n a = some p) : Blocks P N S d n v a p := by
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  intro r
  exact (widB_seen T TA hw (d + n) (by omega) [v] r).mono (most_get w) fun _ _ _ _ h _ => h

theorem combine_blocks {n} {f : Act → Option Plan}
    (ih : ∀ a p, f a = some p → Blocks P N S d n v a p) :
    ∀ {bs p}, combine f bs = some p → (∀ b ∈ bs, run (P N) (d + n) [v] (fillA N b) = .done [] false) →
      Seen N [S] [v] (some p.extra) fun is env => Observed P N d v p.guards is env →
        ∀ b ∈ bs, Idle (run (P is.length) (d + n) env (fillA is.length b))
  | [], _, h, _ => by
    cases h
    exact .always fun _ _ _ _ _ _ m => by cases m
  | a :: bs, _, h, r => by
    unfold combine at h
    split at h <;> cases h
    rename_i p q hp hq
    refine (ih a p hp (r a (by simp))).both
      (combine_blocks ih hq fun b m => r b (List.mem_cons_of_mem _ m)) ?_
    intro is env W R x y o b m
    rcases List.mem_cons.mp m with rfl | m
    · exact x fun k hk => o k (List.mem_append_left _ hk)
    · exact y (fun k hk => o k (List.mem_append_right _ hk)) b m

theorem idle_require {r : Res V} {a : Run}
    (h : onBool r (fun _ => a) (fun _ => .done [] false) (.done [] true) .gap = .done [] false) :
    r = .ok (.bool false) ∨ (r = .ok (.bool true) ∧ a = .done [] false) := by
  cases r with
  | ok u => cases u with
    | bool b => cases b <;> simp_all [onBool]
    | _ => cases h
  | _ => cases h

theorem plan_blocks (T : Text P fs) (TA : ∀ N, (P N).acts = fillAs N ts) :
    ∀ {n a p}, plan fs ts S n a = some p → Blocks P N S d n v a p
  | 0, _, _, h | 1, _, _, h => by cases h
  | n + 2, a, p, h => by
    unfold plan at h
    split at h
    · rename_i bs
      intro H
      change runs (run (P N) (d + (n + 1)) [v]) (fillAs N bs) = _ at H
      refine (combine_blocks (d := d) (v := v) (N := N) (fun _ _ h => plan_blocks T TA h) h
        fun b m => runs_idle H _ (fillAs_mem m)).mono (.refl _) ?_
      intro is env W R r o
      change Idle (runs (run (P is.length) (d + (n + 1)) env) (fillAs is.length bs))
      refine idle_runs fun x m => ?_
      obtain ⟨b, mb, rfl⟩ := mem_fillAs m
      exact r o b mb
    · rename_i f
      obtain ⟨b, hb, hp⟩ := Option.bind_eq_some_iff.mp h
      have call : ∀ M w, run (P M) (d + (n + 2)) [w] (fillA M (.call f [.var 0])) =
          run (P M) (d + (n + 1)) [w] (fillA M b) := fun M w => by
        change rnCall (P M) (interp (P M) (d + (n + 1))) [w] f [.var 0] = _
        simp only [rnCall, TA, nth_fillAs hb]
        rfl
      intro H
      rw [call] at H
      refine (plan_blocks T TA hp H).mono (.refl _) ?_
      intro is env W R r o
      obtain ⟨_, w, _, ws, _, rfl, _, _, e⟩ := R
      subst ws
      rw [call]
      exact r o
    · rename_i f e
      cases h
      intro H
      change onBool (eval (P N) (d + (n + 1)) [v] (fill N (test (n + 1, f))))
        (fun _ => run (P N) (d + (n + 1)) [v] (fillA N (.ret e))) (fun _ => .done [] false) (.done [] true) .gap = _ at H
      rcases idle_require H with off | ⟨_, ret⟩
      · refine .always ?_
        intro is env W R o
        have off := o (n + 1, f) (by simp) off
        change Idle (onBool (eval (P is.length) (d + (n + 1)) env (fill is.length (test (n + 1, f))))
          (fun _ => run (P is.length) (d + (n + 1)) env (fillA is.length (.ret e))) (fun _ => .done [] false) (.done [] true) .gap)
        rw [off]
        exact .inr rfl
      · change Run.after (eval (P N) (d + n) [v] (fill N e)) (fun v => .done [v] false) = _ at ret
        generalize eval (P N) (d + n) [v] (fill N e) = x at ret
        cases x <;> cases ret
    · split at h
      · rename_i check
        intro H
        rename_i c b _
        change onBool (eval (P N) (d + (n + 1)) [v] (fill N c)) (fun _ => run (P N) (d + (n + 1)) [v] (fillA N b))
          (fun _ => .done [] false) (.done [] true) .gap = _ at H
        change Seen _ _ _ _ fun is env => _ → Idle (onBool (eval (P is.length) (d + (n + 1)) env (fill is.length c))
          (fun _ => run (P is.length) (d + (n + 1)) env (fillA is.length b)) (fun _ => .done [] false) (.done [] true) .gap)
        have same : ∀ is env, Win N is → RelAll N is [S] [v] env → _ := fun is env W R =>
          chk_rel (p := P N) (q := P is.length) W (T.funcs _) (T.funcs _) check (d + (n + 1)) (by omega) _ _ R
        rcases idle_require H with off | ⟨on, r⟩
        · rw [off] at same
          refine .always ?_
          intro is env W R _
          rw [same_bool (same is env W R)]
          exact .inr rfl
        · rw [on] at same
          refine (plan_blocks T TA h r).mono (.refl _) ?_
          intro is env W R y o
          rw [same_bool (same is env W R)]
          exact y o
      · exact plain_blocks T TA h
    · exact plain_blocks T TA h

def width (fs : List Core) (ts : List Act) (S : Sh) (n : Nat) (a : Act) : Option Nat := do
  let p ← plan fs ts S n a
  return p.extra + (← cost fs S p.guards.eraseDups)

theorem width_seen (T : Text P fs) (TA : ∀ N, (P N).acts = fillAs N ts) {n a w}
    (h : width fs ts S n a = some w) : Rests P N [S] (d + n) [v] a (some w) := by
  simp only [width, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, hp, c, hc, rfl⟩ := h
  intro r
  refine (plan_blocks T TA hp r).both (observed (d := d) T hc) ?_
  intro is env W R x y
  exact x fun k m => y k (List.mem_eraseDups.mpr m)

/-- The ordinary idle bound remains available for every action. Try sharing
only when there are witnesses to save, and take the smaller proved bound. -/
def best (fs : List Core) (ts : List Act) (S : Sh) (n : Nat) (a : Act) : Option (Option Nat) :=
  match widB fs ts n [S] a with
  | some (some (k + 2)) =>
    match width fs ts S n a with
    | some w => some (some (min w (k + 2)))
    | none => some (some (k + 2))
  | x => x

theorem best_seen (T : Text P fs) (TA : ∀ N, (P N).acts = fillAs N ts) {n a w}
    (h : best fs ts S n a = some w) (k : Nat) (le : n ≤ k) : Rests P N [S] k [v] a w := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + n := ⟨k - n, by omega⟩
  unfold best at h
  split at h
  · rename_i k hw
    split at h <;> cases h
    · rename_i w he
      rcases Nat.le_total w (k + 2) with le | le
      · rw [Nat.min_eq_left le]
        exact width_seen T TA he
      · rw [Nat.min_eq_right le]
        exact widB_seen T TA hw _ (by omega) _
    · exact widB_seen T TA hw _ (by omega) _
  · exact widB_seen T TA (by assumption) _ (by omega) _

end F0.V11.Family.IdleCheck
