import ReceiverAddition

namespace B1.V1.Receiver
open Surface F0029 Strict

-- A coverage witness only. The original lexical reader resolves every
-- use and the original meter prices every child.
inductive Sum : Expr → Prop
  | project (x p sp) : Sum (field x p sp)
  | localVar (x p sp) : Sum (Raw.path x p sp)
  | int (i sp) : Sum (.mk (.int i) sp)
  | add : Sum a → Sum b → Sum (.mk (.binary .add a b) sp)

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {σ : State cs}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {env : Lex.Env}
  {e : Expr} {q : Size} {v : Lex.Value} {table : Table}

private theorem position {x b} (pick : Lex.lookup (cs.map Column.binder) x = some b) :
    ∃ i : Fin cs.length, b = (cs.get i).binder ∧ x = (cs.get i).key := by
  have key : b.name = x := eq_of_beq (List.find?_some
    (p := fun a : Lex.Binder => a.name == x) pick)
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some pick)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  exact ⟨i,rfl,key.symm⟩

private theorem ints {a b k} (ok : Lex.binary .add a b = some k) :
    a = .int ∧ b = .int ∧ k = .int := by
  cases a <;> cases b <;> first | contradiction | cases ok; exact ⟨rfl,rfl,rfl⟩

theorem derive (form : Sum e) {n m flat}
    (fields : env.fields = cs.map Column.binder)
    (lex : Lex.resolve n env false e = some v) (cost : measure table m false flat e = some q)
    (h : Rel cs env.vars ctx l s ρ σ) : ∃ t, Result cs env.vars ctx l s ρ e v.kind q t := by
  induction form generalizing n m flat v q <;>
    cases n <;> first | contradiction | cases m <;> first | contradiction | skip
  case project.succ.succ x p sp _ _ =>
    simp only [field,Lex.resolve,Lex.read,fields,bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at lex
    obtain ⟨_,_,_,pick,rfl⟩ := lex
    obtain ⟨i,rfl,name⟩ := position pick
    cases cost
    exact ⟨_,h.derive i name p sp⟩
  case localVar.succ.succ x p sp _ _ =>
    simp only [Raw.path,Lex.resolve,Lex.read,bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at lex
    obtain ⟨b,pick,rfl⟩ := lex
    cases cost
    have r := Flat.path (ctx := ctx) h.locals pick p sp
    refine ⟨Flat.raw (Raw.path x p sp),r.known,?_,r.hint,?_,?_,?_⟩
    · intros; rfl
    · intro d hd w nw
      cases d with
      | zero => contradiction
      | succ d => exact Flat.read_path h.locals pick p sp d true nw
    · intro Γ a Φ
      exact (Flat.Inline.path pick h.locals p sp).evidence a.locals Φ
    · intro xs
      exact ((Flat.path (ctx := ctx) (h.staged xs).locals pick p sp).embed (Flat.visible pick)).2
  case int.succ.succ i sp _ _ =>
    simp only [measure] at cost
    split at cost <;> try contradiction
    next ok =>
      cases cost
      simp [Lex.resolve,Lex.number,ok,guard] at lex
      subst v
      have r := Flat.integer (bs := env.vars) (ctx := ctx) (s := s) (ρ := ρ) (l := l) i ok sp
      refine ⟨Flat.raw (.mk (.int i) sp),r.known,?_,r.hint,?_,?_,?_⟩
      · intros
        have bounds := of_decide_eq_true ok
        simp [SourceSem.support,SourceSem.inRange,SourceSem.minI64,SourceSem.maxI64,bounds]
      · intro d hd w nw
        cases d with
        | zero => contradiction
        | succ d =>
          rw [Machine.visit]
          simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false] <;> rfl
      · intro Γ a Φ
        exact (r.embed rfl).1.evidence a.locals Φ
      · intro xs
        exact ((Flat.integer (bs := env.vars) (ctx := ctx) (s := s)
          (ρ := stage ρ xs) (l := l) i ok sp).embed rfl).2
  case add.succ.succ ihA ihB _ _ =>
    simp only [Lex.resolve,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at lex
    obtain ⟨x,hx,y,hy,k,op,rfl⟩ := lex
    obtain ⟨ka,kb,rfl⟩ := ints op
    simp only [measure,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cost
    obtain ⟨_,_,_,ca,_,cb,rfl⟩ := cost
    obtain ⟨_,left⟩ := ihA hx ca
    obtain ⟨_,right⟩ := ihB hy cb
    rw [ka] at left
    rw [kb] at right
    exact ⟨_,left.add right _⟩

end B1.V1.Receiver
