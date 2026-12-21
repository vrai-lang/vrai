import FlatIf
import FlatEmpty
import FlatArithmetic

namespace B1.V1.Flat
open Surface F0029

-- Coverage of this induction only. Typing, lexical lookup, flatness,
-- literal limits and costs still come from the two frozen source passes.
inductive Slice : Expr → Prop
  | path (x : Ident) (p sp) : Slice (Raw.path x p sp)
  | int (i sp) : Slice (.mk (.int i) sp)
  | bool (b sp) : Slice (.mk (.bool b) sp)
  | sub : Slice a → Slice b → Slice (.mk (.binary .sub a b) sp)
  | lt : Slice a → Slice b → Slice (.mk (.binary .lt a b) sp)
  | empty : Slice e → Slice (wrap e p sp)
  | cond : Slice g → Slice a → Slice b → Slice (branch g a b p q r sp)

private theorem integerOp {op k a b} (covered : op = BinaryOp.sub ∨ op = .lt)
    (hit : Lex.binary op a b = some k) :
    a = .int ∧ b = .int ∧ k = (match (generalizing := false) op with | .lt => Lex.Kind.flag | _ => Lex.Kind.int) := by
  rcases covered with rfl | rfl <;> cases a <;> cases b <;>
    first | contradiction | cases hit; exact ⟨rfl,rfl,rfl⟩

variable {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {l : Machine.Layout} {env : Lex.Env}
    {ctx : SourceSem.Ctx} {e : Expr} {q : Size} {table : Table} {v : Lex.Value}

private theorem emptyBlock {n b sp v}
    (hit : Lex.block (Lex.resolve n) env false (.mk [] b sp) = some v) :
    ∃ u, Lex.resolve n env false b = some u ∧ u.kind = v.kind := by
  cases eq : Lex.resolve n env false b <;> simp [Lex.block,eq] at hit
  subst v
  exact ⟨_,rfl,rfl⟩

theorem derive (h : Slice e) {n m flat}
    (read : Lex.resolve n env false e = some v)
    (scan : measure table m false flat e = some q)
    (a : Typed env.vars s ρ l) : Derived env.vars s ρ l ctx e v.kind q := by
  induction h generalizing v n m flat q <;>
    cases n <;> first | contradiction | cases m <;> first | contradiction | skip
  case path.succ.succ =>
    simp only [Raw.path,Lex.resolve,Lex.read,bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at read
    obtain ⟨b,pick,rfl⟩ := read
    simp only [Raw.path,measure,Option.some.injEq] at scan
    subst q
    exact path a pick _ _
  case int.succ.succ i sp _ _ =>
    simp only [measure] at scan
    split at scan <;> try contradiction
    next ok =>
      cases scan
      simp [Lex.resolve,Lex.number,ok,guard] at read
      subst v
      exact integer i ok sp
  case bool.succ.succ b sp _ _ =>
    cases read
    cases scan
    exact flag b sp
  case sub.succ.succ ihA ihB n _ =>
    simp only [Lex.resolve,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨x,hx,y,hy,k,op,rfl⟩ := read
    obtain ⟨ka,kb,rfl⟩ := integerOp (.inl rfl) op
    simp only [measure,guard_ok,bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at scan
    obtain ⟨_,_,u,hu,w,hw,rfl⟩ := scan
    exact subtraction (ka ▸ ihA hx hu) (kb ▸ ihB hy hw)
  case lt.succ.succ ihA ihB n _ =>
    simp only [Lex.resolve,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
    obtain ⟨x,hx,y,hy,k,op,rfl⟩ := read
    obtain ⟨ka,kb,rfl⟩ := integerOp (.inr rfl) op
    simp only [measure,guard_ok,bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at scan
    obtain ⟨_,_,u,hu,w,hw,rfl⟩ := scan
    exact less (ka ▸ ihA hx hu) (kb ▸ ihB hy hw)
  case empty.succ.succ ih _ _ =>
    rw [wrap,Lex.resolve] at read
    obtain ⟨u,hu,ku⟩ := emptyBlock read
    simp [wrap,measure,block,guard] at scan
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at scan
    obtain ⟨_,ht,rfl⟩ := scan
    rw [← ku]
    exact empty (ih hu ht)
  case cond.succ.succ ihG ihA ihB n _ =>
    simp only [branch,Lex.resolve,bind,Option.bind_eq_some_iff,guard_ok,
      Option.pure_def,Option.some.injEq] at read
    obtain ⟨g,hg,_,kg,x,hx,y,hy,_,eq,rfl⟩ := read
    have kg := eq_of_beq kg
    have eq := eq_of_beq eq
    obtain ⟨u,hu,ku⟩ := emptyBlock hx
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Lex.resolve] at hy
      obtain ⟨w,hw,kw⟩ := emptyBlock hy
      simp only [branch,measure,guard_ok,bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at scan
      obtain ⟨_,_,c,hc,i,hi,j,hj,rfl⟩ := scan
      have left := ihA hu hi
      have right := ihB hw hj
      rw [ku] at left
      rw [kw,← eq] at right
      exact conditional (kg ▸ ihG hg hc) left right

end B1.V1.Flat
