import ReceiverSite

namespace B1.V1.Receiver
open Surface F0029 Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout}
    {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {bs : Lex.Names} {σ : State cs}
    {e : Expr} {size : Size} {t : Machine.Term} {i j : Fin cs.length}

def outcome (z : Int) : TypedTLA.EvalRes :=
  if SourceSem.inRange z then .ok (.int z) else .err

-- Observe a concrete arithmetic result after deriving the whole
-- expression. The field names only identify which two values to report.
theorem Result.outcome (r : Result (.method cs) bs ctx l s ρ e .int size t)
    (h : Rel cs bs ctx l s ρ σ) {u v : Ident} {p b₁ w b₂ sp : Span}
    (expr : e = .mk (.binary .add (field u p b₁) (field v w b₂)) sp)
    (left : u.text = (cs.get i).key) (right : v.text = (cs.get j).key)
    {x y} (a : (σ i).1 = .int x) (b : (σ j).1 = .int y)
    {n} (ok : 2 * size.expanded ≤ n+3) (xs depth δ) :
    SourceSem.eval (n+3) ctx s e = SourceSem.checked (x+y) ∧
    t.evalIn depth δ (stage ρ xs) = Receiver.outcome (x+y) := by
  have src : SourceSem.eval (n+3) ctx s e = SourceSem.checked (x+y) := by
    rw [expr,SourceSem.eval]
    simp only [SourceSem.support,h.sourceValue i left p b₁ n,h.sourceValue j right w b₂ n,a,b]
    rfl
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
