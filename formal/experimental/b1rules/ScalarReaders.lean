import QuantifiedRule
import ActionReader

/- Four proved scalar readers and a union, as parameters of the action
   rules. Neither action proof changes when a reader is added. -/
namespace B1.V1.Actions.Rules
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {table : Table} {pre : List Pass.Entry} {e : Expr} {v : Lex.Value} {q : Size}

/-- Literals, fields, locals, +, -, comparisons, negation, conditionals,
blocks and earlier free functions. -/
def core (table : Table) : Reads := fun env e => do
  let v ← Lex.resolve 127 env false e
  let q ← measure table 240 false true e
  guard (decide (q.height ≤ 256))
  return (v,q)

theorem coreReads : Scalars cs ctx (core table) (fun l env =>
    World cs ctx l env table pre ∧ env.receiver = true) := by
  have parts {env e v q} (hit : core table env e = some (v,q)) :
      Lex.resolve 127 env false e = some v ∧ measure table 240 false true e = some q ∧
        q.height ≤ 256 := by
    simp only [core,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at hit
    obtain ⟨_,lex,_,fee,_,room,rfl,rfl⟩ := hit
    exact ⟨lex,fee,of_decide_eq_true room⟩
  refine ⟨fun g => g.1.schema,fun g => ⟨g.1.fields,g.1.owner,g.2⟩,
    fun g b hint => ⟨g.1.under b hint,g.2⟩,fun g hit => ?_,fun g h hit w safe => ?_⟩
  · obtain ⟨lex,fee,_⟩ := parts hit
    obtain ⟨no,same⟩ := Actions.scalar _ fee
    exact ⟨no,noDraw g.1.lib lex,same⟩
  · obtain ⟨lex,fee,room⟩ := parts hit
    exact Receiver.compile (mode := .method cs) g.1.lib g.1.fields lex fee h room safe

/-- Expressions with neither a call nor a block. They need no completed
pass over the free functions, so they do not depend on program admission. -/
def closed : Nat → Expr → Bool
  | 0,_ => false
  | m+1,e => match e with
    | .mk (.int _) _ | .mk (.bool _) _ | .mk (.path ⟨[_],_⟩) _
    | .mk (.field (.mk .selfValue _) _) _ => true
    | .mk (.unary .not a) _ => closed m a
    | .mk (.binary _ a b) _ => closed m a && closed m b
    | .mk (.if_ c (.mk [] a _) (some (.mk (.block (.mk [] b _)) _))) _ =>
      closed m c && closed m a && closed m b
    | _ => false

private theorem closedAt {mode : Mode} {n m : Nat} {flat : Bool} (ok : closed m e = true) :
    ReadAt mode ctx l env table n m flat e := by
  induction m generalizing n e flat with
  | zero => contradiction
  | succ m ih =>
    intro s ρ v q fields lex fee h
    cases n with
    | zero => contradiction
    | succ n =>
      have paid := fee
      unfold measure at fee
      dsimp only at fee
      split at fee <;> first | contradiction | skip
      · exact Derives.flat (.int _ _) fields lex paid h
      · exact Derives.flat (.bool _ _) fields lex paid h
      · exact Derives.flat (.path _ _ _) fields lex paid h
      · exact Derives.project _ _ _ fields lex paid h
      · exact ReadAt.negate (ih ok) fields lex paid h
      · next o a b sp _ =>
        obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨_,known,_⟩ := Option.bind_eq_some_iff.mp fee
        have which : (o = .add ∨ o = .sub) ∨ o = .lt ∨ (o = .eq ∨ o = .ne) := by
          cases o <;> first | contradiction | simp
        rcases which with arith | rfl | test
        · exact ReadAt.arithmetic arith (ih x) (ih y) fields lex paid h
        · exact ReadAt.less (ih x) (ih y) fields lex paid h
        · exact ReadAt.compare test (ih x) (ih y) fields lex paid h
      · obtain ⟨both,z⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp both
        exact ReadAt.conditional (ih x) (ih y) (ih z) fields lex paid h

/-- The scope of a reader that uses no declaration beside the state. -/
def Own (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout) (env : Lex.Env) : Prop :=
  Schema cs ctx l ∧ env.fields = cs.map Column.binder ∧ env.record = l.owner ∧ env.receiver = true

private theorem Own.under (g : Own cs ctx l env) (b : Lex.Binder) (hint) :
    Own cs ctx (push l b.name hint) {env with vars := b :: env.vars} := by
  obtain ⟨⟨ne,nd,o,src,fs,col,out,ty⟩,rest⟩ := g
  exact ⟨⟨ne,nd,o,src,fs,col,out,ty⟩,rest⟩

def simple : Reads := fun env e => do
  guard (closed 240 e)
  core [] env e

theorem simpleReads : Scalars cs ctx simple (Own cs ctx) := by
  have parts {env e v q} (hit : simple env e = some (v,q)) : closed 240 e = true ∧
      Lex.resolve 127 env false e = some v ∧ measure [] 240 false true e = some q ∧
        q.height ≤ 256 := by
    simp only [simple,core,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨_,ok,_,lex,_,fee,_,room,rfl,rfl⟩ := hit
    exact ⟨ok,lex,fee,of_decide_eq_true room⟩
  refine ⟨fun g => g.1,fun g => g.2,Own.under,fun _ hit => ?_,fun g h hit w safe => ?_⟩
  · obtain ⟨ok,_,fee,_⟩ := parts hit
    obtain ⟨no,same⟩ := Actions.scalar _ fee
    refine ⟨no,?_,same⟩
    unfold domain
    split
    · contradiction
    · rfl
  · obtain ⟨ok,lex,fee,room⟩ := parts hit
    exact ReadAt.emit (mode := .method cs) (closedAt ok) g.2.1 lex fee h room safe

/-- Checked arithmetic, comparisons, logic, scalar conditionals and singleton and pair membership. -/
def extended : Reads := fun env e => do
  let (v,q) ← Extension.read env [] true 127 e
  guard (decide (q.height ≤ 256))
  return (v,q)

private theorem branchDirect {g a b p q r sp} (arm : Direct l a) :
    Direct l (Flat.branch g a b p q r sp) := by
  have scalar : Machine.localRecord l (Flat.branch g a b p q r sp) = false := by
    rw [Flat.branch,Machine.localRecord,arm.1] <;> rfl
  refine ⟨scalar,rfl,?_⟩
  intro recv xs
  unfold Flat.branch at *
  rw [Machine.actionValue,scalar] <;> rfl

private theorem plain {flat n} (hit : Extension.read env [] flat n e = some (v,q)) : Direct l e := by
  induction n generalizing flat e v q with
  | zero => contradiction
  | succ n ih =>
    unfold Extension.read at hit
    dsimp only at hit
    split at hit <;> try exact ⟨rfl,rfl,fun _ _ => rfl⟩
    · split at hit <;> try contradiction
      cases n with
      | zero => contradiction
      | succ i =>
        simp only [Extension.conditional,bind,Option.bind_eq_some_iff,guard_ok,
          Option.pure_def,Option.some.injEq] at hit
        obtain ⟨_,_,_,_,⟨x,u⟩,hx,_⟩ := hit
        exact branchDirect (ih hx)
    · simp only [bind,Option.bind_eq_some_iff,guard_ok] at hit
      obtain ⟨_,ok,_⟩ := hit
      unfold Extension.core at ok
      split at ok <;> first | contradiction | exact ⟨rfl,rfl,fun _ _ => rfl⟩

theorem extendedReads : Scalars cs ctx extended (Own cs ctx) := by
  have parts {env e v q} (hit : extended env e = some (v,q)) :
      Extension.read env [] true 127 e = some (v,q) ∧ q.height ≤ 256 := by
    simp only [extended,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨⟨_,_⟩,lex,_,room,eq⟩ := hit
    cases eq
    exact ⟨lex,of_decide_eq_true room⟩
  refine ⟨fun g => g.1,fun g => g.2,Own.under,fun _ hit => plain (parts hit).1,
    fun g h hit w safe => ?_⟩
  obtain ⟨lex,room⟩ := parts hit
  exact Extension.compile (mode := .method cs) g.2.1 h lex room safe

/-- The union of two readers. The first one that admits an expression wins. -/
def orElse (a b : Reads) : Reads := fun env e => (a env e).or (b env e)

theorem Scalars.orElse {a b good other} (x : Scalars cs ctx a good) (y : Scalars cs ctx b other) :
    Scalars cs ctx (Rules.orElse a b) (fun l env => good l env ∧ other l env) := by
  refine ⟨fun g => x.schema g.1,fun g => x.fields g.1,
    fun g b hint => ⟨x.under g.1 b hint,y.under g.2 b hint⟩,fun g hit => ?_,fun g h hit => ?_⟩
  · rcases Option.or_eq_some_iff.mp hit with one | ⟨_,two⟩
    · exact x.direct g.1 one
    · exact y.direct g.2 two
  · rcases Option.or_eq_some_iff.mp hit with one | ⟨_,two⟩
    · exact x.compile g.1 h one
    · exact y.compile g.2 h two

/-- All that the program check uses: every declaration it needs is the state's own. -/
def scalars : Reads := orElse simple (orElse extended quantified)

theorem scalarsReads : Scalars cs ctx scalars (fun l env => Own cs ctx l env ∧ Own cs ctx l env) := by
    have quant : Scalars cs ctx quantified (Own cs ctx) :=
      ⟨fun g => g.1,fun g => g.2,Own.under,
        fun _ hit => quantifiedDirect (fun read => branchDirect (plain read)) hit,
        fun g h hit => quantifiedCompile g.2.1 h hit⟩
    have both := extendedReads.orElse quant
    exact simpleReads.orElse ⟨fun g => g.1,fun g => g.2,Own.under,
      fun g => both.direct ⟨g,g⟩,fun g => both.compile ⟨g,g⟩⟩

end B1.V1.Actions.Rules
