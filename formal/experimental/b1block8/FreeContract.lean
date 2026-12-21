import PassFinish

namespace B1.V1.Receiver.Free
open Surface F0029 Strict

variable {ctx : SourceSem.Ctx} {prior base : Machine.Layout}
  {a : Pass.Entry} {xs pre : List Pass.Entry}

-- The output and its evidence are fixed before any actual values are chosen.
structure Compiled (ctx : SourceSem.Ctx) (prior : Machine.Layout) (a : Pass.Entry)
    (code : Machine.Term) : Prop where
  shape : shapeOf a.kind = some a.result
  hit : Machine.scopedValue prior false a.fn = some (a.code code)
  evidence : Flat.Evidence a.params a.kind code
  run : ∀ {us vs}, Parameters a.fn.params us vs → ∀ ρ : TypedTLA.ValEnv,
    ∃ s, SourceSem.bindParams ctx ⟨[],none,[]⟩ a.fn.params us = .ok s ∧ s.self = none ∧
      ∀ n, 2*a.size.expanded ≤ n → ∀ depth δ,
        Related a.kind (SourceSem.evalBlock n ctx s a.fn.body) (code.evalIn depth δ (enter ρ vs))

theorem Compiled.infer {code Γ} (c : Compiled ctx prior a code) (scope : InScope a.params Γ) (Φ) :
    ∃ ev : Machine.ValueIn Φ Γ code a.result,
      Machine.inferIn Φ Γ code = some ⟨_,ev⟩ := by
  obtain ⟨_,eq,⟨ev⟩⟩ := c.evidence scope Φ
  cases Option.some.inj (c.shape.symm.trans eq)
  exact ⟨ev,ev.complete⟩

-- Semantic evidence at every cut of the actual ordered list. The layout
-- argument must be the producer's prefix at this cut, never its final table.
def All (ctx : SourceSem.Ctx) (base : Machine.Layout) (xs : List Pass.Entry) : Prop :=
  ∀ left a right prior, xs = left ++ a :: right → Pass.Built base left prior →
    ∃ code, Compiled ctx prior a code

theorem All.take {rest} (all : All ctx base xs) (eq : xs = pre ++ rest) : All ctx base pre := by
  intro left a right l split built
  exact all left a (right ++ rest) l (by rw [eq,split,List.append_assoc]; rfl) built

theorem All.compile (all : All ctx base xs) : Pass.Compile base xs := by
  intro left a right l eq built _ _
  obtain ⟨_,c⟩ := all left a right l eq built
  exact ⟨_,Leaf.resolved c.hit,rfl⟩

end B1.V1.Receiver.Free
