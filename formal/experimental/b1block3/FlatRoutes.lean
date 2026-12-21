import FlatBlock

namespace B1.V1.Flat
open Surface F0029 Strict

variable {bs : Lex.Names} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {l : Machine.Layout}
    {ctx : SourceSem.Ctx}

-- A consequence for any three visible references. The producer consults
-- the names of the two result arms. The guard does not select the route.
theorem paths (a : Typed bs s ρ l) {g x y : Ident} {bg bx by'}
    (hg : Lex.lookup bs g.text = some bg) (kg : bg.kind = .flag)
    (hx : Lex.lookup bs x.text = some bx) (hy : Lex.lookup bs y.text = some by')
    (same : bx.kind = by'.kind) (pg sg px sx py sy p q r sp : Span)
    (recv : Bool) (depth δ) :
    let c := Raw.path g pg sg
    let t := Raw.path x px sx
    let f := Raw.path y py sy
    let e := branch c t f p q r sp
    let code := if l.scalarNames.contains x.text || l.scalarNames.contains y.text then raw e
      else Machine.Term.select (raw c) (raw t) (raw f)
    Machine.expression l recv (names bs) none e = some code ∧
    Evidence bs bx.kind code ∧
    Related bx.kind (SourceSem.eval SourceSem.budget ctx s e) (code.evalIn depth δ ρ) := by
  have cg := path (ctx := ctx) a hg pg sg
  have ct := path (ctx := ctx) a hx px sx
  have cf := path (ctx := ctx) a hy py sy
  rw [kg] at cg
  rw [← same] at cf
  have h := conditional (p := p) (q := q) (r := r) (sp := sp) cg ct cf
  obtain ⟨t,hit,proof,ev⟩ := h.read 256 (by decide) recv none (by decide)
  have exactRead := branch_read (p := p) (q := q) (r := r) (sp := sp)
    (w := none) (by decide) (read_path a hg pg sg 254 recv (by decide))
    (read_path a hx px sx 254 recv (by decide)) (read_path a hy py sy 254 recv (by decide))
  simp only [useInline,branch,Machine.shared,Machine.sharedResult,Raw.path,visible hg,
    visible hx,visible hy,Option.bind_none,Option.isSome_none,Bool.false_or,Bool.true_and] at exactRead
  dsimp only
  refine ⟨exactRead,?_⟩
  have eq := Option.some.inj (hit.symm.trans exactRead)
  rw [eq] at ev proof
  exact ⟨proof,ev _ (by decide) depth δ⟩

end B1.V1.Flat
