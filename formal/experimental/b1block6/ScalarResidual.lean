import ScalarRecursive

namespace B1.V1.Receiver
open Surface F0029

-- Independent of the operator, literal, name and budget checks. On scalar
-- inputs accepted by both passes, this is the exact remaining restriction.
def statementFree : Nat → Expr → Bool
  | 0, _ => true
  | n+1, .mk k _ =>
    match k with
    | .block (.mk ss a _) => ss.isEmpty && statementFree n a
    | .if_ g (.mk ss a _) (some b) =>
      ss.isEmpty && statementFree n g && statementFree n a && statementFree n b
    | .binary _ a b => statementFree n a && statementFree n b
    | .unary _ a => statementFree n a
    | .call _ args => args.all fun arg => statementFree n (SourceSem.argValue arg)
    | _ => true

private theorem mapped {xs : List α} {x : α} {fn : α → Option β} {ys}
    (ok : xs.mapM fn = some ys) (mem : x ∈ xs) : ∃ y, fn x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.mapM_cons,bind,Option.bind_eq_some_iff,Option.pure_def] at ok
    obtain ⟨v,first,_,rest,_⟩ := ok
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨v,first⟩
    · exact ih rest tail

theorem residual {env t e n m flat v size} (lex : Lex.resolve n env false e = some v)
    (fee : measure t m false flat e = some size) :
    supported n e = statementFree n e := by
  induction m generalizing n e flat v size with
  | zero => contradiction
  | succ m ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      unfold measure at fee
      dsimp only at fee
      split at fee <;> first | contradiction | rfl | skip
      · next body sp =>
        cases body with
        | mk ss a p =>
          cases ss with
          | cons => rfl
          | nil =>
            rw [Lex.resolve] at lex
            obtain ⟨_,hit,_⟩ := tailRead lex
            simp [block,guard] at fee
            simp only [Option.bind_eq_some_iff,Option.some.injEq] at fee
            obtain ⟨_,paid,_⟩ := fee
            have eq := ih hit paid
            exact eq
      · simp only [Lex.resolve,bind,Option.bind_eq_some_iff] at lex
        simp only [bind,Option.bind_eq_some_iff] at fee
        obtain ⟨_,hit,_⟩ := lex
        obtain ⟨_,paid,_⟩ := fee
        have eq := ih hit paid
        exact eq
      · simp only [Lex.resolve,bind,Option.bind_eq_some_iff] at lex
        simp only [bind,Option.bind_eq_some_iff,guard_ok] at fee
        obtain ⟨_,left,_,right,_⟩ := lex
        obtain ⟨_,ok,_,a,_,b,_⟩ := fee
        simp only [supported,statementFree,ok,Bool.true_and,ih left a,ih right b]
      · simp only [Lex.resolve,bind,Option.bind_eq_some_iff] at lex
        simp only [bind,Option.bind_eq_some_iff] at fee
        obtain ⟨_,test,_,_,_,left,_,right,_⟩ := lex
        obtain ⟨_,_,_,g,_,a,_,b,_⟩ := fee
        obtain ⟨_,yes,_⟩ := tailRead left
        cases n with
        | zero => contradiction
        | succ n =>
          rw [Lex.resolve] at right
          obtain ⟨_,no,_⟩ := tailRead right
          rw [supported,statementFree]
          simp only [ih test g,ih yes a,List.isEmpty_nil,Bool.true_and]
          have tail := ih no b
          exact congrArg (fun z => _ && z) tail
      · simp only [Lex.resolve,bind,Option.bind_eq_some_iff] at lex
        simp only [bind,Option.bind_eq_some_iff] at fee
        obtain ⟨_,_,_,vs,_⟩ := lex
        obtain ⟨_,_,_,qs,_⟩ := fee
        rw [supported,statementFree]
        rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
        apply forall_congr'
        intro arg
        apply forall_congr'
        intro mem
        obtain ⟨_,hit⟩ := mapped vs mem
        obtain ⟨_,paid⟩ := mapped qs mem
        cases arg with
        | mk label _ =>
          cases label with
          | some => contradiction
          | none =>
            have eq := ih hit paid
            exact iff_of_eq (congrArg (· = true) eq)

end B1.V1.Receiver
