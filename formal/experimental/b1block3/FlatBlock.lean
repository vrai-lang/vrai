import FlatSource

namespace B1.V1.Flat
open Surface F0029 Strict

variable {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {l : Machine.Layout} {env : Lex.Env}
    {ctx : SourceSem.Ctx} {e tail : Expr} {q : Size} {table : Table} {v : Lex.Value}
    {x : Ident} {i j k sp : Span}

def body (x : Ident) (i j k sp : Span) (e tail : Expr) : Block :=
  .mk [localLet x i j k e] tail sp

private theorem splitRead {n}
    (h : Lex.block (Lex.resolve n) env false (body x i j k sp e tail) = some v) :
    ∃ u bs w, Lex.resolve n env false e = some u ∧
      Lex.extend env.vars ⟨x.text,x.span,u.kind⟩ = some bs ∧
      Lex.resolve n {env with vars := bs} false tail = some w ∧ w.kind = v.kind := by
  cases he : Lex.resolve n env false e with
  | none => simp [Lex.block,body,localLet,he] at h
  | some u =>
    cases hb : Lex.extend env.vars ⟨x.text,x.span,u.kind⟩ with
    | none => simp [Lex.block,body,localLet,he,hb] at h
    | some bs =>
      cases ht : Lex.resolve n {env with vars := bs} false tail <;>
        simp [Lex.block,body,localLet,he,hb,ht] at h
      subst v
      exact ⟨_,_,_,rfl,hb,ht,rfl⟩

private theorem splitCost {m}
    (scan : block (measure table m) false true true (body x i j k sp e tail) = some q) :
    ∃ a b, measure table m false true e = some a ∧
      measure table m false true tail = some b ∧ q = node [node [a],b] := by
  cases he : measure table m false true e <;> cases ht : measure table m false true tail <;>
    simp [block,body,localLet,he,ht,guard] at scan
  exact ⟨_,_,rfl,rfl,scan.symm⟩

private theorem room {a b d n} (hd : (node [node [a],b]).height ≤ d)
    (hn : 2 * (node [node [a],b]).expanded ≤ n+1) :
    a.height ≤ d ∧ b.height ≤ d ∧ 2 * a.expanded ≤ n ∧ 2 * b.expanded ≤ n := by
  simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hd hn
  omega

-- The actual localBindings call and the tail visit used by scopedValue.
-- No agreement test or compiler answer occurs in the input.
def Result (ctx : SourceSem.Ctx) (s : SourceSem.Env) (ρ : TypedTLA.ValEnv)
    (l : Machine.Layout) (bs : Lex.Names) (x : Ident) (i j k sp : Span) (e tail : Expr)
    (kind : Lex.Kind) (recv : Bool) (w : Option Machine.Shape) (d fuel depth : Nat)
    (δ : Machine.Calls) : Prop :=
  let after := push l x.text (Machine.hint l e)
  let xs := x.text :: names bs
  ∃ a b, Machine.localBindings (Machine.visit d) l recv (names bs) [localLet x i j k e] =
          some (after,xs,[(x.text,a)]) ∧
        Machine.visit d after recv xs w tail = some b ∧
        Evidence bs kind (.bind x.text a b) ∧
        Related kind (SourceSem.evalBlock fuel ctx s (body x i j k sp e tail))
          ((Machine.Term.bind x.text a b).evalIn depth δ ρ)

theorem let_step {n m d fuel} (rhs : Slice e) (rest : Slice tail)
    (read : Lex.block (Lex.resolve n) env false (body x i j k sp e tail) = some v)
    (scan : block (measure table m) false true true (body x i j k sp e tail) = some q)
    (aligned : Typed env.vars s ρ l)
    (hd : q.height ≤ d) (hn : 2 * q.expanded ≤ fuel)
    (recv) {w} (nw : w ≠ some Machine.Shape.nat) (depth δ) :
    Result ctx s ρ l env.vars x i j k sp e tail v.kind recv w d fuel depth δ := by
  obtain ⟨u,bs,z,he,hb,ht,eq⟩ := splitRead read
  obtain ⟨a,b,ca,cb,rfl⟩ := splitCost scan
  obtain ⟨n,rfl⟩ : ∃ n, fuel = n+1 := by
    change 2 * (1 + _) ≤ fuel at hn
    exact ⟨fuel-1,by omega⟩
  obtain ⟨da,db,ha,hb'⟩ := room hd hn
  have first := derive (ctx := ctx) rhs he ca aligned
  obtain ⟨t,visit,proof,ev⟩ := first.read d da recv none (by decide)
  have ty := first.known n ha
  have ready := ev n ha depth δ
  unfold Lex.extend at hb
  split at hb <;> try contradiction
  next ok =>
    cases hb
    have allowed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    have one := aligned.bindOne (x := x) allowed i j k visit
    have suffix : ∀ {y r}, Same u.kind y r →
        ∃ t', Machine.visit d (push l x.text (Machine.hint l e)) recv
          (x.text :: names env.vars) w tail = some t' ∧
          Evidence env.vars v.kind (.bind x.text t t') ∧
          Related v.kind (SourceSem.eval n ctx (s.bind x.text y (SourceSem.tyOf ctx n s.tys e)) tail)
            (t'.evalIn depth δ (ρ.extend x.text r)) := by
      intro y r same
      have ext := aligned.extend (b := ⟨x.text,x.span,u.kind⟩)
        (by unfold Lex.extend; rw [ite_eq_left ok]) same ty first.hint
      obtain ⟨t',hit,tailProof,go⟩ := (derive (ctx := ctx) rest ht cb ext).read d db recv w nw
      have whole : Evidence env.vars z.kind (.bind x.text t t') :=
        Evidence.bind (x := ⟨x.text,x.span,u.kind⟩) proof tailProof
      exact ⟨t',hit,eq ▸ whole,eq ▸ go n hb' depth δ⟩
    generalize evS : SourceSem.eval n ctx s e = left, evT : t.evalIn depth δ ρ = right at ready
    cases ready with
    | ok same =>
      obtain ⟨t',hit,whole,value⟩ := suffix same
      refine ⟨_,_,one,hit,whole,?_⟩
      rw [body,localLet,SourceSem.evalBlock,SourceSem.blockWith,Machine.Term.evalIn,evT]
      simp only [SourceSem.patternName,Option.any_none,evS]
      exact value
    | fault =>
      -- The tail still translates. Use inhabitation only to recover
      -- that static fact. Neither evaluator reaches the tail.
      have inhabited : ∀ {kind t}, HasType kind t → ∃ y r, Same kind y r := by
        intro kind t h
        cases h <;> first | exact ⟨_,_,.int 0⟩ | exact ⟨_,_,.flag false⟩
      obtain ⟨_,_,same⟩ := inhabited ty
      obtain ⟨_,hit,whole,_⟩ := suffix same
      refine ⟨_,_,one,hit,whole,?_⟩
      rw [body,localLet,SourceSem.evalBlock,SourceSem.blockWith,Machine.Term.evalIn,evT]
      simp only [SourceSem.patternName,Option.any_none,evS]
      exact .fault

-- At a measured body root no external fuel witness is required.
theorem root {fields ranges roots} (rhs : Slice e) (rest : Slice tail)
    (read : Lex.block (Lex.resolve 127) env false (body x i j k sp e tail) = some v)
    (scan : block (measure table 241) false true true (body x i j k sp e tail) = some q)
    (member : q ∈ roots) (bounds : Within (total fields ranges roots))
    (aligned : Typed env.vars s ρ l) (recv) {w} (nw : w ≠ some Machine.Shape.nat)
    (depth δ) :
    Result ctx s ρ l env.vars x i j k sp e tail v.kind recv w 256 SourceSem.budget depth δ := by
  obtain ⟨hd,hn⟩ := Strict.root_room bounds member
  exact let_step rhs rest read scan aligned hd (by omega) recv nw depth δ

end B1.V1.Flat
