import FamilyMembers

/-!
# Boolean tests that cannot fail on related inputs

A set view need not keep the order of a set of tuples. Before moving
a deciding test past another element we require a Boolean result on
every related pair. The ordinary expression checker proves agreement.
-/

namespace F0.V11.Family.Flat
open SourceSem (Res)
set_option linter.unusedSectionVars false
variable [Elems] {N : Nat} {is : List Nat} {Γ : List Sh} {env env' : List V}

private def value (Γ : List Sh) : Nat → Core → Bool
  | _+1, .lit _ => true
  | _+1, .var i => (nth Γ i).isSome
  | _+2, .op (.proj i) [.var j] => match nth Γ j with
    | some (.data [row]) => (nth row i).isSome
    | _ => false
  | _, _ => false

private theorem value_ok {p : Prog} (R : RelAll N is Γ env env') {n k e}
    (h : value Γ n e = true) (le : n ≤ k) : ∃ v, eval p k env (fill N e) = .ok v := by
  unfold value at h
  split at h <;> try cases h
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact ⟨_, rfl⟩
  · obtain ⟨s, at_⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨v, _, a, _, _⟩ := relAll_nth R at_
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact ⟨v, by simp only [evalAt, fill, evalStep, evLocal, a]⟩
  · rename_i i j
    split at h <;> try cases h
    rename_i row found
    obtain ⟨_, _, a, _, t, vs, ws, rfl, _, r⟩ := relAll_nth R found
    obtain ⟨s, at_⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨v, _, field, _, _⟩ := relAll_nth (relAt_one r) at_
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have val : eval p (k+1) env (fill N (.var j)) = .ok (.con t vs) := by
      simp only [evalAt, fill, evalStep, evLocal, a]
    refine ⟨v, ?_⟩
    change (evals (eval p (k+1) env) [fill N (.var j)]).bind (apply (.proj i)) = _
    rw [evals_cons, val]
    change apply (.proj i) [.con t vs] = _
    simp only [apply, opProj, field]

def total (Γ : List Sh) : Nat → Core → Bool
  | 0, _ => false
  | n+1, e => match e with
    | .lit (.bool _) => true
    | .op .eq [a, b] | .op .ne [a, b] => value Γ n a && value Γ n b
    | .ite c a b => total Γ n c && (total Γ n a && total Γ n b)
    | _ => false

private theorem returns {p : Prog} (R : RelAll N is Γ env env') :
    ∀ {n e k}, total Γ n e = true → n ≤ k → ∃ b, eval p k env (fill N e) = .ok (.bool b)
  | 0, _, _, h, _ => by cases h
  | n+1, e, k, h, le => by
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have lt : n ≤ k := by omega
    unfold total at h
    split at h <;> try cases h
    · exact ⟨_, rfl⟩
    · rename_i a b
      obtain ⟨u, hu⟩ := value_ok (p := p) R (Bool.and_eq_true_iff.mp h).1 lt
      obtain ⟨v, hv⟩ := value_ok (p := p) R (Bool.and_eq_true_iff.mp h).2 lt
      refine ⟨u.same v, ?_⟩
      change (evals (eval p k env) [fill N a, fill N b]).bind (apply .eq) = _
      rw [evals_cons, hu, evals_cons, hv]
      rfl
    · rename_i a b
      obtain ⟨u, hu⟩ := value_ok (p := p) R (Bool.and_eq_true_iff.mp h).1 lt
      obtain ⟨v, hv⟩ := value_ok (p := p) R (Bool.and_eq_true_iff.mp h).2 lt
      refine ⟨!u.same v, ?_⟩
      change (evals (eval p k env) [fill N a, fill N b]).bind (apply .ne) = _
      rw [evals_cons, hu, evals_cons, hv]
      rfl
    · rename_i c a b
      simp only [Bool.and_eq_true] at h
      obtain ⟨d, hd⟩ := returns (p := p) R h.1 lt
      change ∃ z, onBool (eval p k env (fill N c)) (fun _ => eval p k env (fill N a))
        (fun _ => eval p k env (fill N b)) .fault .gap = .ok (.bool z)
      rw [hd]
      cases d
      · exact returns R h.2.2 lt
      · exact returns R h.2.1 lt

theorem test {p q : Prog} {n k e} (W : Win N is) (R : RelAll N is Γ env env')
    (ok : total Γ n e = true) (h : chk [] n Γ e .bool = true) (le : n ≤ k) :
    ∃ b, eval p k env (fill N e) = .ok (.bool b) ∧ eval q k env' (fill is.length e) = .ok (.bool b) := by
  obtain ⟨b, val⟩ := returns (p := p) R ok le
  have same := simple_rel (p := p) (q := q) W h k le env env' R
  rw [val] at same
  refine ⟨b, val, ?_⟩
  generalize eval q k env' (fill is.length e) = t at same ⊢
  cases t <;> try exact same.elim
  obtain ⟨_, e, rfl⟩ := same
  cases e
  rfl

/-- A continuing result needs no witnesses. Any other result
can keep one deciding tuple. -/
def cost (b : Bool) (s : Sh) : Wd :=
  if b then ⟨some 0, some s.slots, s.slots⟩ else ⟨some s.slots, some 0, s.slots⟩

def plan (b : Bool) (n : Nat) (Γ : List Sh) (d body : Core) : Option Wd :=
  match inf n Γ d with
  | some (.set s) =>
    if s.flat && (total (s :: Γ) n body && chk [] n (s :: Γ) body .bool) then some (cost b s) else none
  | _ => none

end F0.V11.Family.Flat
