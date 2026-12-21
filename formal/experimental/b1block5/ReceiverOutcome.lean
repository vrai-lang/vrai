import ReceiverSite

namespace B1.V1.Receiver
open Surface F0029 Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout}
    {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {bs : Lex.Names} {σ : State cs}
    {e : Expr} {size : Size} {t : Machine.Term} {i j : Fin cs.length}

-- Syntactic positions, with arbitrary original spans.
def PairAt (i j : Fin cs.length) (e : Expr) :=
  ∃ x y a b c d sp, e = .mk (.binary .add (field x a b) (field y c d)) sp ∧
    x.text = (cs.get i).key ∧ y.text = (cs.get j).key

def outcome (z : Int) : TypedTLA.EvalRes :=
  if SourceSem.inRange z then .ok (.int z) else .err

theorem Rel.pair (h : Rel cs bs ctx l s ρ σ) (atPair : PairAt i j e)
    {x y} (a : (σ i).1 = .int x) (b : (σ j).1 = .int y) (n) :
    SourceSem.eval (n+3) ctx s e = SourceSem.checked (x+y) := by
  obtain ⟨u,v,p,r,w,q,sp,rfl,left,right⟩ := atPair
  rw [SourceSem.eval]
  simp only [SourceSem.support,h.sourceValue i left p r n,h.sourceValue j right w q n,a,b]
  rfl

theorem Result.outcome (r : Result cs bs ctx l s ρ e .int size t)
    (h : Rel cs bs ctx l s ρ σ) (atPair : PairAt i j e)
    {x y} (a : (σ i).1 = .int x) (b : (σ j).1 = .int y)
    {n} (ok : 2 * size.expanded ≤ n+3) (xs depth δ) :
    SourceSem.eval (n+3) ctx s e = SourceSem.checked (x+y) ∧
    t.evalIn depth δ (stage ρ xs) = Receiver.outcome (x+y) := by
  have src := h.pair atPair a b n
  have matchVal := r.run xs _ ok depth δ
  rw [src,SourceSem.checked] at matchVal
  refine ⟨src,?_⟩
  unfold Receiver.outcome
  generalize t.evalIn depth δ (stage ρ xs) = z at matchVal ⊢
  split at matchVal <;> rename_i eq
  · cases matchVal with | ok same => cases same; simp [eq]
  · cases matchVal; simp [eq]

-- Observe the actual hidden bind used by applyFn with any remaining
-- continuation. Overflow fails before that continuation can use a formal.
def Saves (p : Input) (e : Expr) (t : Machine.Term) (z : Int) (ρ : TypedTLA.ValEnv)
    (depth : Nat) (δ : Machine.Calls) : Prop :=
  ∀ body, (hide [(p.child e t).binding] body).evalIn depth δ ρ =
    if SourceSem.inRange z then body.evalIn depth δ (ρ.extend (temp p.id.text) (.int z))
    else .err

theorem saves {z depth δ} (read : t.evalIn depth δ ρ = outcome z) (p e) :
    Saves p e t z ρ depth δ := by
  intro body
  simp only [hide,List.foldr_cons,List.foldr_nil,Child.binding,Input.child,
    Machine.Term.evalIn,read,outcome]
  cases SourceSem.inRange z <;> rfl

end B1.V1.Receiver
