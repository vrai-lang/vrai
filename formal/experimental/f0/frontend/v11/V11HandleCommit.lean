import V11Handle

/-!
# After an operation

An operation that has run may not be taken back. If what follows disabled the step, the search would never
see the state that the operation left, and a failure behind it would be lost. The check of the source refuses
such a client. This file checks the compiled actions again, and proves what the check gives:

- `follows_progress`: whatever comes after an operation, up to the state that the step gives, never ends with
  nothing. For each result of the operation it gives a state, a fault or a gap;
- `bind_each`: so no result of an operation is lost, not even beside another one that goes on;
- `bind_fault` and `bind_gap`: a fault or a gap behind an operation is one of the whole step.

An operation may still be disabled itself, and a guard before the first operation may disable the step.
-/

namespace F0.V11.Handle
open Surface
open SourceSem (Res Gap)

/-- Something came of it: a state, a fault or a gap. The only other run is one that is disabled. -/
def Progress (r : Run) : Prop := r ≠ .done [] false

/-- Named domains and constant sets compile to lists. A nonconstant set literal
evaluates its elements and then removes duplicates. -/
def populated : Core → Bool
  | .lit (.list (_ :: _)) | .op .toSet [.list (_ :: _)] => true
  | _ => false

/-- The action cannot be disabled, whatever its locals are. It may fault.
Only the client continuation gains choices. When it calls another operation,
retain the old check inside the callee, whose choices are not client binders. -/
def totalIn (p : Prog) : Nat → Bool → Act → Bool
  | 0, _, _ => false
  | n + 1, client, a => match a with
    | .ret _ | .unused => true
    | .require .. => false
    | .any d a => client && populated d && totalIn p n client a
    | .let_ _ a => totalIn p n client a
    | .ite _ a b | .bind a b => totalIn p n client a && totalIn p n client b
    | .arms as => !as.isEmpty && as.all (totalIn p n client)
    | .call f _ => (nth p.acts f).all (totalIn p n false)
    | .match_ part _ arms => !part && arms.all fun (_, _, b) => totalIn p n client b

def total (p : Prog) (n : Nat) : Act → Bool := totalIn p n true

/-- May the action run one of the operations `ops`? -/
def operates (p : Prog) (ops : List Nat) : Nat → Act → Bool
  | 0, _ => true
  | n + 1, a => match a with
    | .ret _ | .unused => false
    | .require _ a | .let_ _ a | .any _ a => operates p ops n a
    | .ite _ a b | .bind a b => operates p ops n a || operates p ops n b
    | .arms as => as.any (operates p ops n)
    | .call f _ => ops.contains f || (nth p.acts f).any (operates p ops n)
    | .match_ _ _ arms => arms.any fun (_, _, b) => operates p ops n b

/-- Whatever follows an operation in this action is total. A call is checked where its action is. -/
def careful (p : Prog) (ops : List Nat) : Nat → Act → Bool
  | 0, _ => false
  | n + 1, a => match a with
    | .ret _ | .unused | .call .. => true
    | .require _ a | .let_ _ a | .any _ a => careful p ops n a
    | .ite _ a b => careful p ops n a && careful p ops n b
    | .bind a b => careful p ops n a && careful p ops n b && (!operates p ops 64 a || total p 64 b)
    | .arms as => as.all (careful p ops n)
    | .match_ _ _ arms => arms.all fun (_, _, b) => careful p ops n b

/-- Every action of the table but the operations themselves. -/
def committed (p : Prog) (ops : List Nat) : Bool :=
  p.acts.zipIdx.all fun (a, i) => ops.contains i || careful p ops budget a

/-! ## A total action makes progress -/

theorem join_done {a b : List V} {e f} : Run.join (.done a e) (.done b f) = .done (a ++ b) (e || f) := rfl
theorem rnBind_done {rn : Runner} {env b ws f} :
    rnBind rn env b (.done ws f) = Run.join (.done [] f) (runs (fun w => rn (w :: env) b) ws) := rfl

theorem progress_gap {g} : Progress (.gap g) := nofun
theorem progress_fault {ws} : Progress (.done ws true) := nofun
theorem progress_some {w ws f} : Progress (.done (w :: ws) f) := nofun

theorem progress_after {α} {r : Res α} {k : α → Run} (h : ∀ v, Progress (k v)) :
    Progress (Run.after r k) := by
  cases r with
  | ok v => exact h v
  | fault => exact progress_fault
  | gap => exact progress_gap

theorem progress_onBool {r : Res V} {yes no : Unit → Run} (a : Progress (yes ())) (b : Progress (no ())) :
    Progress (onBool r yes no (.done [] true) .gap) := by
  unfold onBool
  split <;> first | exact a | exact b | exact progress_fault | exact progress_gap

theorem progress_join {a b : Run} (h : Progress a) : Progress (a.join b) := by
  cases a with
  | gap => exact progress_gap
  | done ws f => cases b with
    | gap => exact progress_gap
    | done us e =>
      intro no
      simp only [Run.join, Run.done.injEq, List.append_eq_nil_iff, Bool.or_eq_false_iff] at no
      exact h (by rw [no.1.1, no.2.1])

theorem progress_runs {α} {f : α → Run} {x xs} (h : Progress (f x)) : Progress (runs f (x :: xs)) :=
  progress_join h

theorem progress_bind {rn : Runner} {env b r} (h : Progress r) (k : ∀ w, Progress (rn (w :: env) b)) :
    Progress (rnBind rn env b r) := by
  cases r with
  | gap => exact progress_gap
  | done ws f => cases ws with
    | nil => cases f with
      | true => exact progress_fault
      | false => exact absurd rfl h
    | cons w ws =>
      have := progress_runs (f := fun w => rn (w :: env) b) (xs := ws) (k w)
      rw [rnBind_done]
      cases e : runs (fun w => rn (w :: env) b) (w :: ws) with
      | gap => exact progress_gap
      | done us g =>
        rw [e] at this
        rw [join_done]
        intro no
        simp only [List.nil_append, Run.done.injEq, Bool.or_eq_false_iff] at no
        exact this (by rw [no.1, no.2.2])

theorem select_arm {β} {ev : List V → Core → Res V} {v env} : ∀ {arms : List (Pat × Option Core × β)} {e b},
    select ev v env arms = .ok (some (e, b)) → ∃ p g, (p, g, b) ∈ arms
  | [], _, _, h => by cases h
  | (p, g, b) :: rest, e, b', h => by
    have later : select ev v env rest = .ok (some (e, b')) → ∃ q g', (q, g', b') ∈ (p, g, b) :: rest :=
      fun k => let ⟨q, g', m⟩ := select_arm k; ⟨q, g', List.mem_cons_of_mem _ m⟩
    unfold select at h
    split at h
    · exact later h
    · split at h
      · cases h; exact ⟨p, _, List.mem_cons_self⟩
      · split at h <;> first
          | contradiction
          | (cases h; exact ⟨p, _, List.mem_cons_self⟩)
          | exact later h

theorem populated_eval {p : Prog} {k env d} (h : populated d = true) {vs}
    (e : elements ((interp p k).ev env d) = .ok vs) : vs ≠ [] := by
  unfold populated at h
  split at h
  · cases k with
    | zero => cases e
    | succ k => cases e; simp
  · cases k with
    | zero => cases e
    | succ k =>
      cases k with
      | zero => cases e
      | succ k =>
        rename_i x xs
        change elements ((evals (evalStep p (interp p k) env) [.list (x :: xs)]).bind (apply .toSet)) =
          .ok vs at e
        simp only [evals, evalStep] at e
        cases hx : (interp p k).ev env x <;> rw [hx] at e <;> try cases e
        cases ht : evals ((interp p k).ev env) xs <;> rw [ht] at e <;> try cases e
        exact List.ne_nil_of_mem (mem_toSet.mpr List.mem_cons_self)
  · contradiction

theorem totalIn_progress {p : Prog} : ∀ {n client a}, totalIn p n client a = true →
    ∀ k env, Progress (run p k env a)
  | 0, _, _, h, _, _ => by cases h
  | _ + 1, _, _, _, 0, _ => progress_gap
  | n + 1, _, a, h, k + 1, env => by
    have ih : ∀ {client b}, totalIn p n client b = true → ∀ env, Progress ((interp p k).rn env b) :=
      fun h env => totalIn_progress h k env
    change Progress (runStep p (interp p k) env a)
    cases a with
    | ret e => exact progress_after fun _ => progress_some
    | unused => exact progress_gap
    | require => cases h
    | any d a =>
      simp only [totalIn, Bool.and_eq_true] at h
      change Progress (Run.after (elements ((interp p k).ev env d)) _)
      cases e : elements ((interp p k).ev env d) with
      | fault => exact progress_fault
      | gap => exact progress_gap
      | ok vs =>
        cases vs with
        | nil => exact absurd rfl (populated_eval h.1.2 e)
        | cons v vs =>
          exact progress_runs (f := fun v => (interp p k).rn (v :: env) a) (xs := vs) (ih h.2 (v :: env))
    | let_ e a => exact progress_after fun _ => ih h _
    | ite c a b =>
      simp only [totalIn, Bool.and_eq_true] at h
      exact progress_onBool (yes := fun _ => _) (no := fun _ => _) (ih h.1 env) (ih h.2 env)
    | bind a b =>
      simp only [totalIn, Bool.and_eq_true] at h
      exact progress_bind (ih h.1 _) fun _ => ih h.2 _
    | arms as =>
      simp only [totalIn, Bool.and_eq_true] at h
      cases as with
      | nil => cases h.1
      | cons a as => exact progress_runs (ih (List.all_eq_true.mp h.2 a List.mem_cons_self) _)
    | call f args =>
      refine progress_after fun vs => ?_
      split
      · rename_i b e
        simp only [totalIn, e, Option.all_some] at h
        exact ih h _
      · exact progress_gap
    | match_ part e arms =>
      simp only [totalIn, Bool.and_eq_true, Bool.not_eq_true'] at h
      refine progress_after fun v => ?_
      cases s : select (interp p k).ev v env arms with
      | fault => exact progress_fault
      | gap => exact progress_gap
      | ok r => cases r with
        | none =>
          rw [h.1]
          exact progress_gap
        | some r =>
          obtain ⟨env', b⟩ := r
          obtain ⟨q, g, m⟩ := select_arm s
          exact ih (List.all_eq_true.mp h.2 _ m) _

/-- **A total action is never disabled**, at any fuel and with any locals. -/
theorem total_progress {p : Prog} : ∀ {n a}, total p n a = true → ∀ k env, Progress (run p k env a) :=
  fun h => totalIn_progress h

/-! ## What follows an operation -/

/-- The action may run an operation, in a call as well. -/
inductive Operates (p : Prog) (ops : List Nat) : Act → Prop where
  | op : f ∈ ops → Operates p ops (.call f args)
  | call : nth p.acts f = some a → Operates p ops a → Operates p ops (.call f args)
  | require : Operates p ops a → Operates p ops (.require c a)
  | let_ : Operates p ops a → Operates p ops (.let_ c a)
  | any : Operates p ops a → Operates p ops (.any c a)
  | yes : Operates p ops a → Operates p ops (.ite c a b)
  | no : Operates p ops b → Operates p ops (.ite c a b)
  | first : Operates p ops a → Operates p ops (.bind a b)
  | second : Operates p ops b → Operates p ops (.bind a b)
  | arms : a ∈ as → Operates p ops a → Operates p ops (.arms as)
  | match_ : (q, g, a) ∈ as → Operates p ops a → Operates p ops (.match_ part c as)

/-- `Follows p ops a k`: when `a` runs, `k` is what goes on with a result that an operation had a part in.
It goes on up to the next binding, whose own rest is another such `k`, and so on up to the last state. The
inside of an operation is its own affair. -/
inductive Follows (p : Prog) (ops : List Nat) : Act → Act → Prop where
  | here : Operates p ops a → Follows p ops (.bind a b) b
  | first : Follows p ops a k → Follows p ops (.bind a b) k
  | second : Follows p ops b k → Follows p ops (.bind a b) k
  | call : f ∉ ops → nth p.acts f = some a → Follows p ops a k → Follows p ops (.call f args) k
  | require : Follows p ops a k → Follows p ops (.require c a) k
  | let_ : Follows p ops a k → Follows p ops (.let_ c a) k
  | any : Follows p ops a k → Follows p ops (.any c a) k
  | yes : Follows p ops a k → Follows p ops (.ite c a b) k
  | no : Follows p ops b k → Follows p ops (.ite c a b) k
  | arms : a ∈ as → Follows p ops a k → Follows p ops (.arms as) k
  | match_ : (q, g, a) ∈ as → Follows p ops a k → Follows p ops (.match_ part c as) k

theorem operates_complete {p : Prog} {ops a} (h : Operates p ops a) : ∀ n, operates p ops n a = true := by
  induction h with
  | op m =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp only [operates, List.contains_iff_mem.mpr m, Bool.true_or]
  | call e _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp only [operates, e, Option.any_some, ih n, Bool.or_true]
  | require _ ih | let_ _ ih | any _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => exact ih n
  | yes _ ih | first _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp only [operates, ih n, Bool.true_or]
  | no _ ih | second _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp only [operates, ih n, Bool.or_true]
  | arms m _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => exact List.any_eq_true.mpr ⟨_, m, ih n⟩
  | match_ m _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => exact List.any_eq_true.mpr ⟨_, m, ih n⟩

theorem nth_zipIdx {α} : ∀ {xs : List α} {i a} (n : Nat), nth xs i = some a → (a, n + i) ∈ xs.zipIdx n
  | [], _, _, _, h => by cases h
  | x :: xs, 0, a, n, h => by cases h; exact List.mem_cons_self
  | x :: xs, i + 1, a, n, h => by
    have := nth_zipIdx (n + 1) (show nth xs i = some a from h)
    rw [List.zipIdx_cons]
    exact List.mem_cons_of_mem _ (by rwa [show n + (i + 1) = n + 1 + i by omega])

theorem committed_at {p : Prog} {ops f a} (h : committed p ops = true) (e : nth p.acts f = some a)
    (no : f ∉ ops) : careful p ops budget a = true := by
  have := List.all_eq_true.mp h _ (nth_zipIdx 0 e)
  simpa [List.contains_iff_mem, no] using this

theorem follows_total {p : Prog} {ops a k} (table : committed p ops = true) (h : Follows p ops a k) :
    ∀ {n}, careful p ops n a = true → ∃ m, total p m k = true := by
  induction h with
  | here o =>
    intro n c
    cases n with
    | zero => cases c
    | succ n =>
      simp only [careful, Bool.and_eq_true, operates_complete o, Bool.not_true, Bool.false_or] at c
      exact ⟨_, c.2⟩
  | first _ ih =>
    intro n c
    cases n with
    | zero => cases c
    | succ n =>
      simp only [careful, Bool.and_eq_true] at c
      exact ih c.1.1
  | second _ ih =>
    intro n c
    cases n with
    | zero => cases c
    | succ n =>
      simp only [careful, Bool.and_eq_true] at c
      exact ih c.1.2
  | call no e _ ih => exact fun _ => ih (committed_at table e no)
  | require _ ih | let_ _ ih | any _ ih =>
    intro n c
    cases n with
    | zero => cases c
    | succ n => exact ih (n := n) c
  | yes _ ih =>
    intro n c
    cases n with
    | zero => cases c
    | succ n =>
      simp only [careful, Bool.and_eq_true] at c
      exact ih c.1
  | no _ ih =>
    intro n c
    cases n with
    | zero => cases c
    | succ n =>
      simp only [careful, Bool.and_eq_true] at c
      exact ih c.2
  | arms m _ ih =>
    intro n c
    cases n with
    | zero => cases c
    | succ n => exact ih (List.all_eq_true.mp c _ m)
  | match_ m _ ih =>
    intro n c
    cases n with
    | zero => cases c
    | succ n => exact ih (List.all_eq_true.mp c _ m)

/-- **What follows an operation is productive.** In a table that passes, let the step call any action that is
no operation itself. Whatever goes on after an operation, at whatever depth of calls, never ends with
nothing. -/
theorem follows_progress {p : Prog} {ops f args k} (table : committed p ops = true)
    (h : Follows p ops (.call f args) k) (fuel : Nat) (env : List V) : Progress (run p fuel env k) := by
  obtain ⟨m, t⟩ := follows_total table h (n := 1) rfl
  exact total_progress t fuel env

/-! ## No result is lost -/

theorem runs_mem {α} {f : α → Run} : ∀ {xs ws e}, runs f xs = .done ws e → ∀ x ∈ xs,
    ∃ us b, f x = .done us b ∧ (∀ u ∈ us, u ∈ ws) ∧ (b = true → e = true)
  | [], _, _, _, _, m => by cases m
  | y :: ys, ws, e, h, x, m => by
    unfold runs at h
    cases a : f y with
    | gap => rw [a] at h; cases h
    | done us b =>
      cases c : runs f ys with
      | gap => rw [a, c] at h; cases h
      | done vs d =>
        rw [a, c] at h
        cases h
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨us, b, a, fun u hu => List.mem_append_left _ hu, fun h => by simp [h]⟩
        · obtain ⟨us', b', k, inside, bad⟩ := runs_mem c x m
          exact ⟨us', b', k, fun u hu => List.mem_append_right _ (inside u hu), fun h => by simp [bad h]⟩

theorem bind_done {p : Prog} {k env a b vs e} (h : run p (k + 1) env (.bind a b) = .done vs e) :
    ∃ ws d us c, run p k env a = .done ws d ∧ runs (fun w => run p k (w :: env) b) ws = .done us c ∧
      vs = us ∧ e = (d || c) := by
  change rnBind (interp p k).rn env b (run p k env a) = _ at h
  cases r : run p k env a with
  | gap => rw [r] at h; cases h
  | done ws d =>
    rw [r] at h
    rw [rnBind_done] at h
    cases s : runs (fun w => (interp p k).rn (w :: env) b) ws with
    | gap => rw [s] at h; cases h
    | done us c =>
      rw [s] at h
      cases h
      exact ⟨ws, d, us, c, rfl, s, rfl, rfl⟩

/-- **Every result of the first action goes on.** If what follows is productive, each result gives a state of
the whole, or its fault is a fault of the whole. No other result can stand in for it. -/
theorem bind_each {p : Prog} {k env a b vs e} (h : run p (k + 1) env (.bind a b) = .done vs e)
    (next : ∀ w, Progress (run p k (w :: env) b)) {ws d} (first : run p k env a = .done ws d) :
    ∀ w ∈ ws, (∃ v ∈ vs, ∃ us c, run p k (w :: env) b = .done us c ∧ v ∈ us) ∨ e = true := by
  obtain ⟨ws', d', us, c, r, s, rfl, rfl⟩ := bind_done h
  cases r.symm.trans first
  intro w m
  obtain ⟨us', b', eq, inside, bad⟩ := runs_mem s w m
  cases us' with
  | cons v us' => exact .inl ⟨v, inside v List.mem_cons_self, _, _, eq, List.mem_cons_self⟩
  | nil => cases b' with
    | true => exact .inr (by simp [bad rfl])
    | false => exact absurd eq (next w)

/-- A fault of the first action, or behind any of its results, is a fault of the whole. -/
theorem bind_fault {p : Prog} {k env a b vs e ws d} (h : run p (k + 1) env (.bind a b) = .done vs e)
    (first : run p k env a = .done ws d)
    (bad : d = true ∨ ∃ w ∈ ws, ∃ us, run p k (w :: env) b = .done us true) : e = true := by
  obtain ⟨ws', d', us, c, r, s, rfl, rfl⟩ := bind_done h
  cases r.symm.trans first
  rcases bad with rfl | ⟨w, m, us', f⟩
  · rfl
  · obtain ⟨_, _, eq, _, bad⟩ := runs_mem s w m
    cases eq.symm.trans f
    simp [bad rfl]

/-- A gap behind any result is a gap of the whole. So nothing is ever safe beside it. -/
theorem bind_gap {p : Prog} {k env a b ws d w g} (first : run p k env a = .done ws d) (m : w ∈ ws)
    (bad : run p k (w :: env) b = .gap g) : ∃ g', run p (k + 1) env (.bind a b) = .gap g' := by
  cases h : run p (k + 1) env (.bind a b) with
  | gap g' => exact ⟨g', rfl⟩
  | done vs e =>
    obtain ⟨_, _, _, _, r, s, _⟩ := bind_done h
    cases r.symm.trans first
    obtain ⟨_, _, eq, _⟩ := runs_mem s w m
    cases eq.symm.trans bad

/-! ## The pair of an operation -/

/-- What `let (h, r) = x.op(..);` compiles to. The pair is bound first, and the match that takes it apart
binds the instance and then the value. It has one arm, which every pair fits. -/
theorem pair_bind {p : Prog} {k env t h r b} :
    run p (k + 2) (.con t [h, r] :: env) (.match_ false (.var 0) [(.con t [.bind, .bind], none, b)]) =
      run p (k + 1) (r :: h :: .con t [h, r] :: env) b := by
  change rnMatch (interp p (k + 1)) (.con t [h, r] :: env) false (.var 0) _ = _
  have read : (interp p (k + 1)).ev (.con t [h, r] :: env) (.var 0) = .ok (.con t [h, r]) := rfl
  simp only [rnMatch, read, Run.after, select, patDepth, matches_, fields, Nat.beq_refl, ite_true]
  rfl

/-- Something that is no pair is a gap there, never a step that is disabled. -/
theorem pair_total {p : Prog} {b n} (h : total p n b = true) :
    total p (n + 1) (.match_ false (.var 0) [(.con 0 [.bind, .bind], none, b)]) = true := by
  simp [total, totalIn, show totalIn p n true b = true from h]

end F0.V11.Handle
