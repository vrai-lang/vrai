import B1RecordCases
import B1SetupCutControls

namespace B1.V1.Assembly.Mixed
open Surface F0029 Receiver SetupProof SetupProof.Controls Cases

-- The original declarations are y : 0..5, live : Bool, count : Int, x : 0..2.
def caller := method permutedData.ctx (base (state permuted)) (Controls.after 4 2)
private theorem ready : Ready caller := by
  apply start permutedCut.cut.prepared.schema rfl rfl rfl
  exact Fin.cases (.int 4) (Fin.cases (.flag true) (Fin.cases (.int 99)
    (Fin.cases (.int 2) (fun i => Fin.elim0 i))))

def set (writes : List Write) : Literal :=
  ⟨idAt "Self",default,writes,some (.mk .selfValue default),default⟩

def swap := set [(idAt "x",some (field (idAt "y") default default)),
                 (idAt "y",some (field (idAt "x") default default))]

-- A sequential update would yield (4,4) or (2,2), not (2,4).
theorem swapped : Verified caller swap ∧
    SourceSem.eval 128 caller.ctx caller.s swap.expr =
      .ok (Receiver.record "State" (Controls.after 2 4)) ∧
    (Cases.read caller swap).map (·.run 0 caller.ρ) = some ([value (Controls.after 2 4)],false) := by
  refine ⟨applyRules ready rfl rfl ?_,by rfl',by rfl'⟩
  intro _ x e mem
  simp only [swap,set,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,Option.some.injEq] at mem
  rcases mem with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact Derives.project _ _ _

def shadow := bindInt (bindInt caller (idAt "x") 1) (idAt "x") 3
def short := set [(idAt "x",none)]

-- The new x = 3 shadows local 1 and field 2. It is stored successfully.
-- Only the later range fails, at the generated slot.
theorem shadowed : Verified shadow short ∧
    SourceSem.eval 128 shadow.ctx shadow.s short.expr =
      .ok (Receiver.record "State" (Controls.after 4 3)) ∧
    (Cases.read shadow short).map (·.run 0 shadow.ρ) = some ([value (Controls.after 4 3)],false) ∧
    Observed permutedData (Controls.after 4 3) (some false) := by
  have ok : Ready shadow :=
    entered (entered ready rfl rfl (by decide +kernel)) rfl rfl (by decide +kernel)
  exact ⟨applyRules ok rfl rfl (by simp [short,set]),by rfl',by rfl',laterFailure.2.2.2⟩

def overflow := set [(idAt "x",some (.mk (.binary .add (int 9223372036854775807) (int 1)) default)),
                     (idAt "live",some (.mk (.bool false) default))]

theorem fault : Verified caller overflow ∧
    SourceSem.eval 128 caller.ctx caller.s overflow.expr = .fault ∧
    (Cases.read caller overflow).map (·.run 0 caller.ρ) = some ([],true) := by
  refine ⟨applyRules ready rfl rfl ?_,by rfl',by rfl'⟩
  intro _ x e mem
  simp only [overflow,set,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,Option.some.injEq] at mem
  rcases mem with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact Derives.add (Derives.flat (.int _ _)) (Derives.flat (.int _ _))
  · exact Derives.flat (.bool _ _)

def duplicate := set (swap.fs ++ swap.fs)
def missing := {swap with spread := none}

theorem refusals :
    Lex.writes (Lex.resolve 32) caller.env false duplicate.expr = none ∧
    Cases.read caller duplicate = none ∧
    Lex.writes (Lex.resolve 32) caller.env false missing.expr = none ∧
    Cases.read caller missing = none ∧
    SourceSem.eval 1 caller.ctx caller.s overflow.expr = .gap .fuel :=
  ⟨by rfl',by rfl',by rfl',by rfl',by rfl'⟩

#print axioms swapped
#print axioms shadowed
#print axioms fault
#print axioms refusals
end B1.V1.Assembly.Mixed
