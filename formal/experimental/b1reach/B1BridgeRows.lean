import ActionPair
import B1LoadClosure

namespace B1.V1.Bridge
open Surface F0029 Receiver SetupProof Actions

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {cs : Columns} {σ τ : State cs}

private theorem point {α : Type} {n} {f g : Fin n → α}
    (eq : List.ofFn f = List.ofFn g) (i : Fin n) : f i = g i := by
  have atIndex := congrArg (fun xs => xs[i.val]?) eq
  simpa [List.getElem?_ofFn, i.isLt] using atIndex

private theorem unique {k} {a b : SourceSem.Val × TypedTLA.Val}
    (l : Same k a.1 a.2) (r : Same k b.1 b.2)
    (eq : a.1 = b.1 ∨ a.2 = b.2) : a = b := by
  obtain ⟨v,x⟩ := a
  obtain ⟨w,y⟩ := b
  change Same k v x at l
  change Same k w y at r
  cases l <;> cases r <;> simp_all

private theorem unpack (xs : List SourceSem.Val) :
    (SourceSem.Vals.ofList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem recordInj {owner} (l : Receiver.Matches σ) (r : Receiver.Matches τ)
    (eq : record owner σ = record owner τ) : σ = τ := by
  have vals := congrArg SourceSem.Vals.toList (SourceSem.Val.record.inj eq).2.2
  rw [unpack,unpack] at vals
  funext i
  exact unique (l i) (r i) (.inl (point vals i))

-- The product encoding elides its singleton wrapper. Equal arity is
-- essential when decomposing the spine, even before using scalar typing.
private theorem spine {xs ys : List TypedTLA.Val} (len : xs.length = ys.length)
    (eq : tuple .pair (.bool false) xs = tuple .pair (.bool false) ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have tail := Nat.succ.inj len
      cases xs <;> cases ys <;> try contradiction
      · exact congrArg (fun v => [v]) eq
      · have p := TypedTLA.Val.pair.inj eq
        rw [p.1,ih tail p.2]

theorem valueInj (l : Receiver.Matches σ) (r : Receiver.Matches τ)
    (eq : value σ = value τ) : σ = τ := by
  unfold value at eq
  have vals := spine (by simp) eq
  funext i
  exact unique (l i) (r i) (.inr (point vals i))

#print axioms recordInj
#print axioms valueInj
end B1.V1.Bridge
