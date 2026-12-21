import ScalarBoolean

namespace B1.V1.Receiver
open Surface F0029

-- Coverage of the recursive proof only. The written else expression has
-- its own block node in the lexical pass, even though visit unwraps it.
def supported : Nat → Expr → Bool
  | 0, _ => false
  | n+1, e =>
    match e with
    | .mk (.int _) _ | .mk (.bool _) _ | .mk (.path ⟨[_],_⟩) _
    | .mk (.field (.mk .selfValue _) _) _ => true
    | .mk (.unary .not a) _ => supported n a
    | .mk (.binary o a b) _ => op o && supported n a && supported n b
    | .mk (.call (.mk (.path ⟨[_],_⟩) _) args) _ =>
      args.all fun arg => supported n (SourceSem.argValue arg)
    | .mk (.block (.mk [] a _)) _ => supported n a
    | .mk (.if_ g (.mk [] a _) (some b@(.mk (.block (.mk [] _ _)) _))) _ =>
      supported n g && supported n a && supported n b
    | _ => false

variable {e : Expr} {n : Nat}

theorem contextFree (cover : supported n e = true) (i) :
    SourceSem.needsContext i e = false := by
  induction n generalizing e i with
  | zero => contradiction
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      unfold supported at cover
      split at cover <;> first | rfl | contradiction | skip
      · exact ih cover i
      · rw [SourceSem.needsContext,ih (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp cover).1).2 i]
        rfl

-- Exactly the shared subtrees can use the old inline proof. Compound
-- operations, calls and receiver reads never have to be interpreted by Raw.
theorem sharedSlice {l xs} (cover : supported n e = true)
    (shared : Machine.shared l xs e = true) : Flat.Slice e := by
  induction n generalizing e with
  | zero => contradiction
  | succ n ih =>
    unfold supported at cover
    split at cover
    · exact .int _ _
    · exact .bool _ _
    · exact .path _ _ _
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exact .empty (ih cover shared)
    · simp only [Bool.and_eq_true] at cover
      rw [Machine.shared] at shared
      simp only [Bool.and_eq_true] at shared
      have no := ih cover.2 shared.2
      cases no with
      | empty tail => exact .cond (ih cover.1.1 shared.1.1) (ih cover.1.2 shared.1.2) tail
    · contradiction

theorem tailRead {env : Lex.Env} {sp v}
    (hit : Lex.block (Lex.resolve n) env false (.mk [] e sp) = some v) :
    ∃ u, Lex.resolve n env false e = some u ∧ u.kind = v.kind := by
  cases eq : Lex.resolve n env false e <;> simp [Lex.block,eq] at hit
  subst v
  exact ⟨_,rfl,rfl⟩

end B1.V1.Receiver
