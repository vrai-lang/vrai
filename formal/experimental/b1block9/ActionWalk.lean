import ActionChoice

namespace B1.V1.Actions
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {table : Table} {pre : List Pass.Entry} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {n m d fuel : Nat} {v : Lex.Value} {q : Size} {e : Expr}

variable {hs : List Machine.Helper}

private theorem member {xs : List α} {f : α → Option β} {ys}
    (ok : xs.mapM f = some ys) {a} (mem : a ∈ xs) :
    ∃ z, f a = some z ∧ z ∈ ys := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨v,h,_,rest,rfl⟩ := ok
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,h,by simp⟩
    · obtain ⟨z,hit,tail⟩ := ih rest later
      exact ⟨z,hit,List.mem_cons_of_mem _ tail⟩

private theorem positive (paid : measure table (m+1) true true e = some q) : 0 < q.action := by
  unfold measure at paid
  dsimp only at paid
  split at paid <;> try contradiction
  · rename_i b _
    cases b
    unfold block at paid
    dsimp only at paid
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at paid
    obtain ⟨_,_,_,_,_,_,rfl⟩ := paid
    simp [node]; omega
  all_goals
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at paid
    first | obtain ⟨_,_,_,_,rfl⟩ := paid | obtain ⟨_,_,rfl⟩ := paid
    simp [node]; omega

theorem walk (records : Records cs ctx table pre)
    (a : World cs ctx l env table pre) (recv : env.receiver = true)
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (lex : Lex.resolve n env true e = some v)
    (fee : measure table m true true e = some q)
    (room : Room d fuel q) :
    Emits (.method cs) cs ctx l env.vars fuel
      (Machine.walk hs true d l (Flat.names env.vars) e)
      (fun j s => SourceSem.run j ctx s e) := by
  induction m generalizing l env n d fuel s ρ e v q with
  | zero => contradiction
  | succ m ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have pos := positive fee
      obtain _ | d := d
      · exact absurd (Nat.lt_of_lt_of_le pos room.walk) (Nat.lt_irrefl 0)
      obtain _ | fuel := fuel
      · have := room.run; omega
      have paid := fee
      unfold measure at fee
      dsimp only at fee
      split at fee <;> try contradiction
      · rename_i b sp
        cases b with
        | mk ss tail p =>
          rw [Lex.resolve] at lex
          have last : Tail cs ctx table pre n m d fuel
              (fun c ys => Machine.walk hs true d c ys tail) tail :=
            fun a r h lex fee room => ih a r h lex fee room
          obtain ⟨step,read,body,run⟩ := sequence (next := fun c ys => Machine.walk hs true d c ys tail)
            (d := d) (fuel := fuel) a recv h lex fee
            (by simpa [Nat.add_comm] using room) last
          refine ⟨step,read,body,?_⟩
          intro u δ r j enough depth
          cases j with
          | zero => omega
          | succ j => exact run r j (by omega) depth
      · rename_i es sp _
        rw [Lex.resolve] at lex
        dsimp only at lex
        simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at lex fee
        obtain ⟨_,_,_,inputs,_⟩ := lex
        obtain ⟨_,ne,charges,prices,rfl⟩ := fee
        have nonempty : es ≠ [] := by intro bad; simp [bad] at ne
        have small : Room (true.toNat + d) (fuel+1) (node charges true) := by
          simpa [Nat.add_comm] using room
        obtain ⟨step,read,body,run⟩ := choices (mode := .method cs) (l := l)
          (bs := env.vars) (fuel := fuel) (cs := cs) (ctx := ctx)
          (read := Machine.walk hs true d l (Flat.names env.vars)) nonempty (by
            intro arm mem
            obtain ⟨_,input,_⟩ := member inputs mem
            obtain ⟨_,cost,here⟩ := member prices mem
            exact ih a recv h input cost (child small here))
        refine ⟨step,?_,body,?_⟩
        · obtain ⟨xs,mapped,packed⟩ := Option.bind_eq_some_iff.mp read
          rw [Machine.walk]
          change (es.mapM (Machine.walk hs true d l (Flat.names env.vars)) >>= fun ys =>
            Machine.pack Machine.Step.either ys >>= fun b => some b) = _
          rw [mapped]
          change (Machine.pack Machine.Step.either xs >>= fun b => some b) = _
          rw [packed]; rfl
        · intro u δ r j enough depth
          cases j with
          | zero => omega
          | succ j => exact (run r j (by omega) depth).finish
      · have hit := literal (hs := hs) (init := false) records a recv
          (by simp) h lex paid room
        rw [recv] at hit
        exact hit

end B1.V1.Actions
