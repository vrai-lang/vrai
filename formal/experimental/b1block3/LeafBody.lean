import FlatBlock

namespace B1.V1.Leaf
open Surface F0029 Strict
open Flat (Slice Evidence)
open Machine (Shape)

-- Syntactic proof coverage. The lexical and cost checks below still
-- consume the original blocks, including spans and the actual patterns.
inductive Covered : Block → Prop
  | tail : Slice e → Covered (.mk [] e sp)
  | bind : Slice e → Slice b → Covered (Flat.body x i j k sp e b)

-- The body step of scopedValue after the declaration and signature checks.
def readBody (l : Machine.Layout) (bs : Lex.Names) (t : Shape) : Block → Option Machine.Term
  | .mk ss e _ => do
    let (after,xs,defs) ← Machine.localBindings Machine.expression l false (Flat.names bs) ss
    let b ← Machine.expression after false xs (some t) e
    return defs.foldr (fun (x,a) b => Machine.Term.bind x a b) b

theorem body {b : Block} {s ρ l ctx q env table v t n}
    (slice : Covered b)
    (lex : Lex.block (Lex.resolve 127) env false b = some v)
    (scan : block (measure table 241) false true true b = some q)
    (aligned : Typed env.vars s ρ l) (hint : shapeOf v.kind = some t)
    (hd : q.height ≤ 256) (hn : 2 * q.expanded ≤ n) (depth δ) :
    ∃ code, readBody l env.vars t b = some code ∧ Evidence env.vars v.kind code ∧
      Related v.kind (SourceSem.evalBlock n ctx s b) (code.evalIn depth δ ρ) := by
  have nw : some t ≠ some Shape.nat := (Hint.safe (k := v.kind) (.inr hint.symm)).1
  cases slice with
  | bind rhs rest =>
    obtain ⟨a,b,first,last,proof,run⟩ :=
      Flat.let_step (ctx := ctx) rhs rest lex scan aligned hd hn false nw depth δ
    refine ⟨_,?_,proof,run⟩
    unfold Flat.body readBody
    simp only [Machine.expression,first,last,bind,Option.bind_some,Option.pure_def,
      List.foldr_cons,List.foldr_nil]
  | @tail e sp h =>
    simp [Lex.block] at lex
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at lex
    obtain ⟨v',read,rfl⟩ := lex
    simp [block,guard] at scan
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at scan
    obtain ⟨u,cost,rfl⟩ := scan
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd hn
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have a := Flat.derive (ctx := ctx) h read cost aligned
    obtain ⟨code,hit,valid,run⟩ := a.read 256 (by omega) false _ nw
    refine ⟨code,?_,valid,run m (by omega) depth δ⟩
    simp [readBody,Machine.localBindings,Machine.expression,hit]

end B1.V1.Leaf
