import B1RowScheduled
import B1V1Samples

namespace B1.V1.RowAdapter.Examples
open Scheduled Sample

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 100

-- Ordinary VM runs. No model-specific schema, projections or row proofs.
def gauge := vmRun% "gauge"

def inspect (run : Run) (i : Nat) := do
  let a ← admit run.graph (call run)
  let ir ← (SpockIR.Ctx.load run.program).toOption
  let r ← a.layout.sites[i]?
  return (aligned a.header ir.prog run.rows,check a ir run.rows i,r.physical,r.written.key)

def Witness (run : Run) (n i j : Nat) (x y : String) : Prop :=
  run.rows.length = n ∧ run.name = some (x ++ "::" ++ y) ∧
  ∃ a ir r ss, admit run.graph (call run) = some a ∧
    (SpockIR.Ctx.load run.program).toOption = some ir ∧
    Required a ir run.rows i ∧ Linked a ir run.rows i r x y ss ∧ r.physical = j

private theorem exercise {run : Run} {n i j x y}
    (len : run.rows.length = n) (reported : run.name = some (x ++ "::" ++ y))
    (obs : inspect run i = some (true,true,j,[x,y])) : Witness run n i j x y := by
  simp only [inspect,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq] at obs
  obtain ⟨a,adm,ir,loaded,r,site,rows,ok,slot,key⟩ := obs
  obtain ⟨req,t,u,v,ss,link⟩ := checked rows ok
  have same := Option.some.inj (site.symm.trans link.original.site)
  subst t
  obtain ⟨rfl,rfl⟩ := show u = x ∧ v = y by
    simpa using link.original.key.symm.trans key
  exact ⟨len,reported,a,ir,r,ss,adm,loaded,req,link,slot⟩

theorem dieHard : Witness die 7 0 1 "State" "not_solved" :=
  exercise rfl rfl (by decide +kernel)

theorem mixed : Witness gauge 3 0 1 "Gauge" "below" :=
  exercise rfl rfl (by decide +kernel)

#print axioms dieHard
#print axioms mixed
end B1.V1.RowAdapter.Examples
