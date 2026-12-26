import RenameAction
import RenameMatch

/-!
# Constructor guards in actions

The surface reader lowers `require let` to a partial match with one arm.
A missed pattern disables the action on both sides. A hit binds related
fields before the rest of the action runs.
-/

namespace F0.V11.Rename

theorem requireMatch {n p Γ s t ss pat b e} (x : Expr n p Γ e s)
    (pattern : Pattern n s pat ss) (body : Action n p (ss.reverse ++ Γ) b t) :
    Action n p Γ (.match_ true e [(pat, none, b)]) t := by
  rintro (_ | k) σ xs ys _ _ i h l r
  · cases l
  · change rnMatch (interp p k) xs true e [(pat, none, b)] = _ at l
    change rnMatch (interp p k) ys true e [(pat, none, b)] = _ at r
    unfold rnMatch at l r
    obtain ⟨_, lu, l⟩ := after_ok l
    obtain ⟨_, rv, r⟩ := after_ok r
    rw [select, show patDepth = (patDepth - 2) + 2 from rfl] at l r
    rcases pattern (patDepth - 2) (x k i h lu rv) h with ⟨a, z⟩ | ⟨_, _, a, z, bound⟩
    · rw [a] at l
      rw [z] at r
      cases l; cases r
      constructor <;> simp
    · rw [a] at l
      rw [z] at r
      exact body k i bound l r

end F0.V11.Rename
/-!
# Unique constructor witnesses

The first witness of an arbitrary predicate on a set is order-sensitive.
If applying a unary constructor to the witness must equal a fixed local,
two successful searches must recover corresponding payloads. The proof
does not require either witness to occur at the same index.
-/

namespace F0.V11.Rename

theorem first_yes {f xs v} (e : first f xs = .ok v) : f v = .ok (.bool true) := by
  induction xs with
  | nil => cases e
  | cons x xs ih =>
    rw [first] at e
    split at e <;> try contradiction
    · cases e; assumption
    · exact ih e

theorem local_ok {p k xs j v} (h : eval p k xs (.var j) = .ok v) : nth xs j = some v := by
  cases k with
  | zero => cases h
  | succ k =>
    change evLocal xs j = _ at h
    unfold evLocal at h
    split at h <;> try contradiction
    cases h; assumption

theorem equal_terms {p k xs a b}
    (e : eval p k xs (.op .eq [a, b]) = .ok (.bool true)) :
    ∃ i v, eval p i xs a = .ok v ∧ eval p i xs b = .ok v := by
  cases k with
  | zero => cases e
  | succ k =>
    change (evals (eval p k xs) [a, b]).bind (apply .eq) = _ at e
    obtain ⟨_, args, result⟩ := success e
    obtain ⟨x, _, l, t, rfl⟩ := evals_cons args
    obtain ⟨y, _, r, z, rfl⟩ := evals_cons t
    cases z
    change SourceSem.Res.ok (V.bool (x.same y)) = .ok (.bool true) at result
    have h := same_iff.mp (V.bool.inj (SourceSem.Res.ok.inj result))
    exact ⟨k, x, l, h.symm ▸ r⟩

def pin (j tag : Nat) (flip : Bool) : Core :=
  let a := Core.var (j+1)
  let b := Core.con tag [.var 0]
  .op .eq (if flip then [b, a] else [a, b])

theorem pinned_value {p k xs d j tag flip v}
    (e : eval p k xs (.choose d (pin j tag flip)) = .ok v) :
    nth xs j = some (.con tag [v]) := by
  cases k with
  | zero => cases e
  | succ k =>
    change (elements (eval p k xs d)).bind
      (first fun x => eval p k (x :: xs) (pin j tag flip)) = _ at e
    obtain ⟨_, _, h⟩ := success e
    have body := first_yes h
    have equal : ∃ i u, eval p i (v :: xs) (.var (j+1)) = .ok u ∧
        eval p i (v :: xs) (.con tag [.var 0]) = .ok u := by
      cases flip
      · exact equal_terms body
      · obtain ⟨_, _, a, b⟩ := equal_terms body
        exact ⟨_, _, b, a⟩
    obtain ⟨i, u, a, b⟩ := equal
    have atLocal := local_ok a
    cases i with
    | zero => cases b
    | succ i =>
      change (evals (eval p i (v :: xs)) [.var 0]).bind
        (fun vs => .ok (V.con tag vs)) = _ at b
      obtain ⟨_, args, done⟩ := success b
      obtain ⟨x, _, vx, nil, rfl⟩ := evals_cons args
      cases nil; cases done
      have xv : some v = some x := local_ok vx
      cases xv
      exact atLocal

theorem recover {n σ s rows tag x y} (row : nth rows tag = some [s])
    (h : Pair n σ (.con rows) (.con tag [x]) (.con tag [y])) : Pair n σ s x y := by
  obtain ⟨f, e⟩ := h
  obtain ⟨_, _, eq, fit⟩ := fits_con.mp f
  cases eq
  rw [Shape.ren] at e
  have a := rowArgs (σ := σ) row fit
  rw [← (V.con.inj e).2] at a
  cases a; assumption

theorem pinned {n p Γ s t d j tag flip} (index : nth Γ j = some s)
    (payload : ∀ {σ x y}, Pair n σ s (.con tag [x]) (.con tag [y]) → Pair n σ t x y) :
    Expr n p Γ (.choose d (pin j tag flip)) t := by
  intro k σ xs ys _ h _ _ l r
  exact payload (h.atIndex index (pinned_value l) (pinned_value r))

theorem plainPayload {n σ tag x y} (h : Pair n σ .plain (.con tag [x]) (.con tag [y])) :
    Pair n σ .plain x y := by
  cases h.eq
  exact plain _

end F0.V11.Rename
