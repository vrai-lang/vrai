import InstanceRangeDefine

/- Production uses first-writer wins for canonicalized bounds. In particular,
another field sharing a key cannot replace an exclusive bound by its literal
predecessor or change the source location of its explanation. -/
namespace F0029.Instance.Ranges
open _root_.Surface _root_.Surface.Check Family.Decl
set_option maxHeartbeats 500000
set_option Elab.async false

private theorem keep {α : Type} {m : Std.HashMap String α} {key : String} {x : α}
    (found : m.get? key = some x) (k : String) (v : α) :
    (if m.contains k then m else m.insert k v).get? key = some x := by
  by_cases same : k = key
  · subst k
    rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,found]
    exact found
  · split
    · exact found
    · rw [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,ite_eq_right (by simpa using same)]
      exact found

theorem Literal.retains (r : Literal) {s : St} {k x} (h : s.boundExprs.get? k = some x) :
    (r.apply s).boundExprs.get? k = some x := by
  have lo : (remember s r.lo r.lower).boundExprs.get? k = some x := keep h _ _
  unfold apply
  split <;> exact keep lo _ _

theorem Alias.retains (a : Alias) (ds : List FieldDecl) {s : St} {k x}
    (h : s.boundExprs.get? k = some x) :
    (ds.foldl a.note s).boundExprs.get? k = some x := by
  induction ds generalizing s with
  | nil => exact h
  | cons d ds ih =>
    rw [List.foldl_cons]
    apply ih
    unfold note
    split
    · exact Literal.retains _ h
    · exact h

theorem Alias.memo (a : Alias) (ds : List FieldDecl) (s : St) :
    (ds.foldl a.note s).aliasTys = s.aliasTys := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons,ih]
    unfold note
    split
    · unfold Literal.apply
      split <;> rfl
    · rfl

variable {a : Alias} {r : StructItem} {i : Nat} {fs : List Check.Field} {s : St}

theorem aliasCached :
    (complete a r i fs s).aliasTys.get? a.name.text = some a.target.type := by
  change (r.fields.foldl a.note _).aliasTys.get? a.name.text = _
  rw [a.memo]
  simp [Literal.install]

theorem originalEndpoint (upper : a.target.inclusive = false)
    (distinct : toString a.target.lo ≠ toString (a.target.hi - 1))
    (fresh : s.boundExprs = ∅) :
    (complete a r i fs s).boundExprs.get? (toString (a.target.hi - 1)) =
      some (boundLit a.target.hi a.target.upper,0,true) := by
  apply a.retains r.fields (s := a.target.install s a.name.text)
  simp only [Literal.install, Literal.apply, upper, Bool.false_eq_true, ↓reduceIte, previous,
    remember, fresh, Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getElem?_empty,
    Option.isSome_none, Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr distinct]
  simp

-- A graph may supply an endpoint outside the parser's signed Int domain.
example : boundPred? (2^63) = none ∧ boundPred? (-(2^63)) = none ∧
    boundPred? (2^63-1) = some (2^63-2) ∧ boundPred? (-(2^63)+1) = some (-(2^63)) := by
  decide +kernel

#print axioms originalEndpoint
run_cmd Induction.audit ``originalEndpoint
#print axioms aliasCached
run_cmd Induction.audit ``aliasCached
end F0029.Instance.Ranges
