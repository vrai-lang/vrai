import FamilyAct
import SymSound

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

/-! ## Disabled guards sharing a test

If one disabled guard entails that a test is false, a second guard
ending in the negation of that test can only be disabled earlier.
When just one guard is disabled, its ordinary witness still suffices.
The actions need not have run both guards.
-/

/-- Conservative syntactic identity. An unrecognized comparison merely
leaves two separate witness budgets. -/
private def identical : Nat → Core → Core → Bool
  | 0, _, _ => false
  | n+1, a, b => match a, b with
    | everyAtom, everyAtom => true
    | .lit x, .lit y => x.same y
    | .var i, .var j | .con i [], .con j [] => i == j
    | .op (.proj i) [x], .op (.proj j) [y]
    | .call i [x], .call j [y] => i == j && identical n x y
    | .op .eq [a,b], .op .eq [x,y] | .op .ne [a,b], .op .ne [x,y]
    | .op .get [a,b], .op .get [x,y] | .op .mem [a,b], .op .mem [x,y]
    | .exists_ a b, .exists_ x y | .all a b, .all x y =>
      identical n a x && identical n b y
    | _, _ => false

private theorem identical_eq : ∀ {n a b}, identical n a b = true → a = b
  | 0, _, _, h => by cases h
  | n+1, _, _, h => by
    unfold identical at h
    split at h <;> try simp only [Bool.and_eq_true, beq_iff_eq] at h
    · rfl
    · rw [same_iff.mp h]
    · rw [h]
    · rw [h]
    · rw [h.1, identical_eq h.2]
    · rw [h.1, identical_eq h.2]
    all_goals first | rw [identical_eq h.1, identical_eq h.2] | cases h

/-- A failed disjunction also failed its final operand. -/
private def needsFalse : Nat → Core → Core → Bool
  | 0, _, _ => false
  | n+1, a, e => match a with
    | .ite _ (.lit (.bool true)) b => needsFalse n b e
    | _ => identical (n+1) a e

private theorem needsFalse_eval {p : Prog} {env : List V} {e : Core} :
    ∀ {n a k}, needsFalse n a e = true → eval p k env (fill N a) = .ok (.bool false) →
      ∃ l, eval p l env (fill N e) = .ok (.bool false)
  | 0, _, _, h, _ => by cases h
  | n+1, _, k, h, off => by
    unfold needsFalse at h
    split at h
    · rename_i c b
      cases k with
      | zero => cases off
      | succ k =>
        change onBool (eval p k env (fill N c)) (fun _ => eval p k env (.lit (.bool true)))
          (fun _ => eval p k env (fill N b)) .fault .gap = _ at off
        generalize eval p k env (fill N c) = r at off
        cases r <;> try cases off
        rename_i x
        cases x <;> try cases off
        rename_i t
        cases t
        · exact needsFalse_eval h off
        · cases k <;> cases off
    · rw [identical_eq h] at off
      exact ⟨k, off⟩

private theorem guard_call {k f b} (T : Text P fs) (body : nth fs f = some b) :
    eval (P N) (d+(k+2)) [v] (fill N (test (k+2,f))) = eval (P N) (d+(k+1)) [v] (fill N b) := by
  change evCall (P N) (eval (P N) (d+(k+1))) [v] f [.var 0] = _
  simp only [evCall, T.funcs, nth_fills body]
  rfl

private theorem earlier {p : Prog} {k l : Nat} {c e : Core}
    (off : eval p l [v] (fill N e) = .ok (.bool false))
    (deny : eval p (k+1) [v] (fill N (.ite c (.op .not [e]) (.lit (.bool false)))) = .ok (.bool false)) :
    eval p k [v] (fill N c) = .ok (.bool false) := by
  change onBool (eval p k [v] (fill N c)) (fun _ => eval p k [v] (fill N (.op .not [e])))
    (fun _ => eval p k [v] (.lit (.bool false))) .fault .gap = _ at deny
  generalize eval p k [v] (fill N c) = r at deny ⊢
  cases r <;> try cases deny
  rename_i x
  cases x <;> try cases deny
  rename_i b
  cases b
  · rfl
  cases k with
  | zero => cases deny
  | succ k =>
    change (evals (eval p k [v]) [fill N e]).bind (apply .not) = _ at deny
    rw [evals_cons] at deny
    generalize he : eval p k [v] (fill N e) = r at deny
    cases r <;> try cases deny
    rename_i x
    cases x <;> try cases deny
    rename_i b
    cases b
    · cases deny
    have x := Sym.eval_mono (Nat.le_max_left l k) off (by intro _ h; cases h)
    have y := Sym.eval_mono (Nat.le_max_right l k) he (by intro _ h; cases h)
    cases x.symm.trans y

/-- For two disabled guards, use either guard's own bound if only
that one returned false. If both did, retain the first and the failed
left operand of the second. -/
private def joint (fs : List Core) (S : Sh) : Key → Key → Option Nat
  | x@(n+2, i), y@(m+3, j) => match nth fs i, nth fs j with
    | some a, some (.ite c (.op .not [e]) (.lit (.bool false))) =>
      if needsFalse (n+1) a e then do
        let l ← cost fs S [x]
        let r ← cost fs S [y]
        let w ← wid fs (m+1) [S] c
        return max (l + w.f.getD 0) r
      else none
    | _, _ => none
  | _, _ => none

private theorem joint_seen (T : Text P fs) {x y z} (h : joint fs S x y = some z) :
    Seen N [S] [v] (some z) (Observed P N d v [x,y]) := by
  unfold joint at h
  split at h <;> try cases h
  rename_i n i m j
  split at h <;> try cases h
  rename_i a c e left right
  split at h <;> try cases h
  rename_i linked
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨l, hl, r, hr, w, wc, rfl⟩ := h
  by_cases first : eval (P N) (d+(n+2)) [v] (fill N (test (n+2,i))) = .ok (.bool false)
  · have off : Seen N [S] [v] (some (w.f.getD 0)) (Observed P N d v [(m+3,j)]) := by
      by_cases second : eval (P N) (d+(m+3)) [v] (fill N (test (m+3,j))) = .ok (.bool false)
      · rw [guard_call T left] at first
        rw [guard_call (k := m+1) (d := d) T right] at second
        obtain ⟨_, aoff⟩ := needsFalse_eval linked first
        have early := earlier (k := d+(m+1)) aoff second
        have see := wid_seen (N := N) T wc (d+(m+1)) (by omega) [v]
        rw [early] at see
        refine see.mono (most_get w.f) ?_
        intro is env W R result key mem _
        cases List.mem_singleton.mp mem
        obtain ⟨_, u, _, _, _, rfl, _, _, rfl⟩ := R
        change eval (P is.length) (d+(m+3)) [u] (fill is.length (test (m+3,j))) = _
        rw [guard_call (k := m+1) (d := d) T right]
        change onBool (eval (P is.length) (d+(m+1)) [u] (fill is.length c))
          (fun _ => eval (P is.length) (d+(m+1)) [u] (fill is.length (.op .not [e])))
          (fun _ => eval (P is.length) (d+(m+1)) [u] (.lit (.bool false))) .fault .gap = _
        rw [same_bool result]
        rfl
      · refine .always ?_
        intro is env W R key mem bad
        cases List.mem_singleton.mp mem
        exact (second bad).elim
    have both : Seen N [S] [v] (some (l + w.f.getD 0)) (Observed P N d v [(n+2,i),(m+3,j)]) := by
      refine (observed (d := d) T hl).both off ?_
      intro is env W R a b key mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact a _ (by simp)
      · exact b _ rest
    exact both.mono (.nat (Nat.le_max_left _ _)) fun _ _ _ _ s => s
  · refine (observed (d := d) T hr).mono (.nat (Nat.le_max_right _ _)) ?_
    intro is env W R a key mem bad
    rcases List.mem_cons.mp mem with rfl | rest
    · exact (first bad).elim
    · exact a _ rest bad

/-- Adjacent guards can share witnesses in either order. Keep the
independent cost when that is cheaper or when the test is unknown. -/
private def pairCost (fs : List Core) (S : Sh) (x y : Key) : Option Nat := do
  let old ← cost fs S [x,y]
  let shared := joint fs S x y <|> joint fs S y x
  return min old (shared.getD old)

private theorem pair_seen (T : Text P fs) {x y z} (h : pairCost fs S x y = some z) :
    Seen N [S] [v] (some z) (Observed P N d v [x,y]) := by
  unfold pairCost at h
  obtain ⟨old, ho, hz⟩ := Option.bind_eq_some_iff.mp h
  cases hz
  cases e : joint fs S x y with
  | some k =>
    change Seen _ _ _ (some (min old k)) _
    rcases Nat.le_total old k with le | le
    · rw [Nat.min_eq_left le]; exact observed T ho
    · rw [Nat.min_eq_right le]; exact joint_seen T e
  | none =>
    cases f : joint fs S y x with
    | none =>
      change Seen _ _ _ (some (min old old)) _
      rw [Nat.min_self]
      exact observed T ho
    | some k =>
      change Seen _ _ _ (some (min old k)) _
      rcases Nat.le_total old k with le | le
      · rw [Nat.min_eq_left le]; exact observed T ho
      rw [Nat.min_eq_right le]
      refine (joint_seen (d := d) T f).mono (.refl _) ?_
      intro is env W R seen key mem
      exact seen key (by simpa [or_comm] using mem)

private def grouped (fs : List Core) (S : Sh) : List Key → Option Nat
  | x :: y :: rest => do return (← pairCost fs S x y) + (← grouped fs S rest)
  | ks => cost fs S ks

private theorem grouped_seen (T : Text P fs) : ∀ {ks z}, grouped fs S ks = some z →
    Seen N [S] [v] (some z) (Observed P N d v ks)
  | [], _, h | [_], _, h => observed T h
  | _ :: _ :: _, _, h => by
    simp only [grouped, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, pair, _, tail, rfl⟩ := h
    refine (pair_seen (d := d) T pair).both (grouped_seen T tail) ?_
    intro is env W R a b key mem
    rw [List.mem_cons, List.mem_cons, ← or_assoc] at mem
    exact mem.elim (fun m => a _ (by simpa using m)) (b _)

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
  return p.extra + (← grouped fs S p.guards.eraseDups)

theorem width_seen (T : Text P fs) (TA : ∀ N, (P N).acts = fillAs N ts) {n a w}
    (h : width fs ts S n a = some w) : Rests P N [S] (d + n) [v] a (some w) := by
  simp only [width, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, hp, c, hc, rfl⟩ := h
  intro r
  refine (plan_blocks T TA hp r).both (grouped_seen (d := d) T hc) ?_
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
