import SharedLet

namespace B1.V1.Receiver
open Surface F0029 Strict

variable {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {n m : Nat} {table : Table}
    {e : Expr} {v : Lex.Value} {q : Size} {flat : Bool}

theorem step_eq {bs ys : Lex.Names} {b} (step : Lex.extend bs b = some ys) :
    ys = b :: bs ∧ Lex.allowed b.name = true := by
  unfold Lex.extend at step
  split at step
  · next ok =>
    exact ⟨(Option.some.inj step).symm,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1⟩
  · contradiction

private theorem oneRead {x i j k a b p}
    (read : Lex.block (Lex.resolve n) env false (Flat.body x i j k p a b) = some v) :
    ∃ f g, Lex.resolve n env false a = some f ∧
      Lex.extend env.vars ⟨x.text,x.span,f.kind⟩ = some (⟨x.text,x.span,f.kind⟩ :: env.vars) ∧
      Lex.resolve n {env with vars := ⟨x.text,x.span,f.kind⟩ :: env.vars} false b = some g ∧
      g.kind = v.kind := by
  cases ha : Lex.resolve n env false a with
  | none => simp [Lex.block,Flat.body,localLet,ha] at read
  | some f =>
    cases step : Lex.extend env.vars ⟨x.text,x.span,f.kind⟩ with
    | none => simp [Lex.block,Flat.body,localLet,ha,step] at read
    | some bs =>
      cases hb : Lex.resolve n {env with vars := bs} false b <;>
        simp [Lex.block,Flat.body,localLet,ha,step,hb] at read
      subst v
      cases (step_eq step).1
      exact ⟨_,_,rfl,step,hb,rfl⟩

-- Invert the production partition and the unchanged charge pass together.
-- In particular, shared does not imply Flat.Slice.
theorem deriveShared (read : Lex.resolve n env false e = some v)
    (fee : measure table m false flat e = some q)
    (typed : Typed env.vars s ρ l) (shared : Machine.shared l (Flat.names env.vars) e = true) :
    Flat.Derived env.vars s ρ l ctx e v.kind q := by
  induction m generalizing n flat e env v q s ρ l with
  | zero => contradiction
  | succ m ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      have original := fee
      unfold measure at fee
      dsimp only at fee
      split at fee <;> first | contradiction | skip
      · next body sp =>
        rw [Lex.resolve] at read
        have h := shared
        rw [Machine.shared.eq_def] at h
        split at h <;> first | contradiction | (rename_i eq; cases eq)
        · obtain ⟨_,hit,eq⟩ := tailRead read
          simp [block,guard] at fee
          simp only [Option.bind_eq_some_iff,Option.some.injEq] at fee
          obtain ⟨_,cost,rfl⟩ := fee
          rw [← eq]
          exact Flat.empty (ih hit cost typed h)
        · obtain ⟨_,_,first,step,last,eq⟩ := oneRead read
          simp only [Bool.and_eq_true] at h
          cases flat with
          | false => contradiction
          | true =>
            simp [block,guard] at fee
            simp only [Option.bind_eq_some_iff,Option.some.injEq] at fee
            obtain ⟨_,⟨_,⟨_,ca,rfl⟩,rfl⟩,_,cb,rfl⟩ := fee
            rw [← eq]
            refine Flat.single typed step shared (ih first ca typed h.1.2) ?_
            intro s' ρ' t
            apply ih last cb t
            rw [Flat.shared_push]
            exact h.2
      · exact Flat.derive (.int _ _) read original typed
      · exact Flat.derive (.bool _ _) read original typed
      · exact Flat.derive (.path _ _ _) read original typed
      · simp only [Lex.resolve,bind,Option.bind_eq_some_iff,guard_ok,
          Option.pure_def,Option.some.injEq] at read
        obtain ⟨_,hg,_,kg,_,hx,_,hy,_,eq,rfl⟩ := read
        obtain ⟨_,ha,ka⟩ := tailRead hx
        cases n with
        | zero => contradiction
        | succ n =>
          rw [Lex.resolve] at hy
          obtain ⟨_,hb,kb⟩ := tailRead hy
          simp only [guard_ok,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at fee
          obtain ⟨_,_,_,cg,_,ca,_,cb,rfl⟩ := fee
          simp only [Machine.shared,Bool.and_eq_true] at shared
          have guardRead := ih hg cg typed shared.1.1
          have left := ih ha ca typed shared.1.2
          have right := ih hb cb typed shared.2
          rw [eq_of_beq kg] at guardRead
          rw [ka] at left
          rw [kb,← eq_of_beq eq] at right
          exact Flat.conditional guardRead left right

end B1.V1.Receiver

namespace B1.V1.Receiver
open Surface F0029 Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {σ : State cs}
  {table : Table} {n m : Nat} {flat : Bool} {e : Expr}

theorem ReadAt.shared (shared : Machine.shared l (Flat.names env.vars) e = true) :
    ReadAt cs ctx l env table n m flat e := by
  intro s ρ σ v q _ read fee h
  have r := deriveShared (ctx := ctx) read fee h.locals shared
  refine ⟨r.hint,?_⟩
  intro d hd w safe
  obtain ⟨t,hit,proof,run⟩ := r.read d hd true w safe
  refine ⟨t,hit,r.known,?_,r.hint,fun scope Φ => proof scope.locals Φ,?_⟩
  · intro j bound
    have ok := run (j+1) bound 0 (fun _ => none)
    cases e
    rw [SourceSem.eval] at ok
    split at ok
    · exact False.elim (no_gap ok)
    · assumption
  · intro xs
    have again := deriveShared (ctx := ctx) read fee (h.staged xs).locals shared
    obtain ⟨_,hit',_,run'⟩ := again.read d hd true w safe
    cases Option.some.inj (hit.symm.trans hit')
    exact run'

-- A child proof is uniform in values. Determinism of visit keeps the
-- compiled suffix fixed across the static seed and every successful run.
theorem ReadAt.emit {v q d w} (rule : ReadAt cs ctx l env table n m flat e)
    (fields : env.fields = cs.map Column.binder)
    (lex : Lex.resolve n env false e = some v)
    (fee : measure table m false flat e = some q)
    (seed : Rel cs env.vars ctx l s ρ σ) (room : q.height ≤ d) (safe : w ≠ some .nat) :
    ∃ t, Emitted cs ctx l env.vars e v.kind q d w t := by
  obtain ⟨t,hit,r⟩ := (rule fields lex fee seed).2 d room w safe
  refine ⟨t,hit,fun scope Φ => r.infer scope Φ,?_⟩
  intro s' ρ' σ' h
  obtain ⟨_,hit',res⟩ := (rule fields lex fee h).2 d room w safe
  cases Option.some.inj (hit.symm.trans hit')
  exact res

end B1.V1.Receiver
