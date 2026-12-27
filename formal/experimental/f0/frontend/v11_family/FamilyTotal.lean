import FamilyTests

/-!
# Total Boolean tests in the smaller view

The worker proof may forget *which* earlier tests failed when keeping
a deciding witness. This is safe only if each test in the view returns
a Boolean. The two views need not get the same Boolean here.
-/

namespace F0.V11.Family.Total
open SourceSem (Res)

set_option linter.unusedSectionVars false
variable [Elems] {P : Nat → Prog} {N : Nat} {fs : List Core}

private def arg (Γ : List Sh) : Nat → Core → Bool
  | n+1, .con _ es => (infs (inf n Γ) es).isSome
  | n, e => (inf n Γ e).isSome

private theorem arg_ok {q : Prog} {n Γ e k is env env'} (h : arg Γ n e = true)
    (le : n ≤ k) (W : Win N is) (R : RelAll N is Γ env env') :
    ∃ v, eval q k env' (fill is.length e) = .ok v := by
  unfold arg at h
  split at h
  · rename_i n t es
    obtain ⟨ss, hint⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨_, ws, _, ok, _⟩ := infs_values (p := q) (q := q) W (show n ≤ k by omega) R hint
    refine ⟨.con t ws, ?_⟩
    change (evals (eval q k env') (fills is.length es)).bind _ = _
    rw [ok]
    rfl
  · obtain ⟨s, hint⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_, w, _, ok, _⟩ := inf_values (p := q) (q := q) W hint k le env env' R
    exact ⟨w, ok⟩

private def domain (n : Nat) (Γ : List Sh) : Core → Option Sh
  | everyAtom => if n = 0 then none else some .atom
  | d => match inf n Γ d with
    | some (.ordered _ s) => some s
    | _ => none

private theorem items {q : Prog} {n Γ d s k is env env'} (h : domain n Γ d = some s)
    (le : n ≤ k) (W : Win N is) (R : RelAll N is Γ env env') :
    ∃ xs, eval q k env' (fill is.length d) = .ok (.list xs) ∧
      ∀ y ∈ xs, ∃ x, Rel N is s x y := by
  unfold domain at h
  split at h
  · split at h <;> cases h
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine ⟨atoms is.length, rfl, ?_⟩
    intro y m
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp m
    have lt := List.mem_range.mp hj
    exact ⟨atomV is[j], j, _, List.getElem?_eq_getElem lt, rfl, rfl⟩
  · split at h <;> cases h
    rename_i cap hint
    obtain ⟨_, _, _, eq, xs, _, rfl, _, valid⟩ :=
      inf_values (p := q) (q := q) W hint k le env env' R
    exact ⟨xs, eq, fun y m => ⟨y, still_rel W (valid y m)⟩⟩

private theorem quant_ok (b : Bool) (f : V → Res V) :
    ∀ {xs}, (∀ x ∈ xs, ∃ c, f x = .ok (.bool c)) → ∃ c, quant b f xs = .ok (.bool c)
  | [], _ => ⟨b, rfl⟩
  | x :: xs, h => by
    obtain ⟨c, ec⟩ := h x List.mem_cons_self
    obtain ⟨d, ed⟩ := quant_ok b f (List.forall_mem_cons.mp h).2
    cases b <;> cases c <;> simp [quant, ec, ed]

def check (fs : List Core) : Nat → List Sh → Core → Bool
  | 0, _, _ => false
  | n+1, Γ, e => match e with
    | .op .mem [x, y] => match inf n Γ y with
      | some (.set _) => arg Γ n x
      | _ => false
    | .op (.rel _) [a, b] => match inf n Γ a, inf n Γ b with
      | some (.range ..), some (.range ..) => true
      | _, _ => false
    | .op .not [e] => check fs n Γ e
    | .ite c a b => check fs n Γ c && (check fs n Γ a && check fs n Γ b)
    | .call f es => match infs (inf n Γ) es, nth fs f with
      | some ss, some b => check fs n ss.reverse b
      | _, _ => false
    | .all d body | .exists_ d body => match domain n Γ d with
      | some s => check fs n (s :: Γ) body
      | none => false
    | e => Flat.total Γ (n+1) e && chk (n+1) Γ e .bool

private theorem loop {q : Prog} {n Γ d s k is env env' body} (b : Bool)
    (h : domain n Γ d = some s) (le : n ≤ k) (W : Win N is) (R : RelAll N is Γ env env')
    (total : ∀ {vs ws}, RelAll N is (s :: Γ) vs ws →
      ∃ c, eval q k ws (fill is.length body) = .ok (.bool c)) :
    ∃ c, (elements (eval q k env' (fill is.length d))).bind
      (quant b fun y => eval q k (y :: env') (fill is.length body)) = .ok (.bool c) := by
  obtain ⟨xs, ok, lift⟩ := items (q := q) h le W R
  rw [ok]
  apply quant_ok (xs := xs)
  intro y m
  obtain ⟨x, r⟩ := lift y m
  exact total (vs := x :: env) ⟨_, _, _, _, rfl, rfl, r, R⟩

theorem returns (T : Text P fs) : ∀ {n Γ e}, check fs n Γ e = true →
    ∀ {k is env env'}, n ≤ k → Win N is → RelAll N is Γ env env' →
      ∃ c, eval (P is.length) k env' (fill is.length e) = .ok (.bool c)
  | 0, _, _, h, _, _, _, _, _, _, _ => by cases h
  | n+1, Γ, e, h, k, is, env, env', le, W, R => by
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have lt : n ≤ k := by omega
    let q := P is.length
    unfold check at h
    split at h
    · rename_i x y
      split at h <;> try cases h
      rename_i s hint
      obtain ⟨v, a⟩ := arg_ok (q := q) h lt W R
      obtain ⟨_, _, _, b, _, ys, _, rfl, _⟩ := inf_values (p := q) (q := q) W hint k lt env env' R
      refine ⟨mem v ys, ?_⟩
      change (evals (eval q k env') [fill is.length x, fill is.length y]).bind (apply .mem) = _
      rw [evals_cons, a, evals_cons, b]
      rfl
    · rename_i op a b
      split at h <;> cases h
      rename_i left right
      obtain ⟨_, _, _, l, rfl, ml⟩ := inf_values (p := q) (q := q) W left k lt env env' R
      obtain ⟨_, _, _, r, rfl, mr⟩ := inf_values (p := q) (q := q) W right k lt env env' R
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ml
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mr
      change ∃ c, (evals (eval q k env') [fill is.length a, fill is.length b]).bind (apply (.rel op)) = .ok (.bool c)
      rw [evals_cons, l, evals_cons, r]
      exact ⟨_, rfl⟩
    · rename_i a
      obtain ⟨c, val⟩ := returns T h lt W R
      refine ⟨!c, ?_⟩
      change (evals (eval (P is.length) k env') [fill is.length a]).bind (apply .not) = _
      rw [evals_cons, val]
      rfl
    · rename_i c a b
      simp only [Bool.and_eq_true] at h
      obtain ⟨d, val⟩ := returns T h.1 lt W R
      change ∃ z, onBool (eval (P is.length) k env' (fill is.length c))
        (fun _ => eval q k env' (fill is.length a)) (fun _ => eval q k env' (fill is.length b))
        .fault .gap = .ok (.bool z)
      rw [val]
      cases d
      · exact returns T h.2.2 lt W R
      · exact returns T h.2.1 lt W R
    · rename_i f es
      split at h <;> try cases h
      rename_i ss b args fn
      obtain ⟨vs, ws, _, ok, rr⟩ := infs_values (p := q) (q := q) W lt R args
      obtain ⟨c, val⟩ := returns T h lt W (relAll_reverse rr)
      refine ⟨c, ?_⟩
      change evCall q (eval q k) env' f (fills is.length es) = _
      unfold evCall
      rw [ok]
      change (match nth (P is.length).funcs f with
        | some body => eval q k (frame ws []) body
        | none => bad "function") = _
      rw [T.funcs, nth_fills fn, frame_eq, List.append_nil]
      exact val
    · split at h <;> try cases h
      rename_i s dom
      exact loop true dom lt W R fun r => returns T h lt W r
    · split at h <;> try cases h
      rename_i s dom
      exact loop false dom lt W R fun r => returns T h lt W r
    · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨c, _, val⟩ := Flat.test (p := q) (q := q) W R a b le
      exact ⟨c, val⟩

end F0.V11.Family.Total
