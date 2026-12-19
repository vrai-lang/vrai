import FamilyAgreement
import RecordRules

namespace F0029.Induction.Run
open Family.Decl Machine TypedTLA Pipeline
open Parametric (Entries Table)

set_option maxRecDepth 32768
set_option Elab.async false

def waiting := Val.inl (.bool false)
def sent := Val.inr (.bool false)

def recordValue (m : Entries) (xs : List Val) : Val := .pair (.map m) (.set xs)

def workerResult (v w : Val) :=
  evalActionM Surface.elabCfg ((Model.env v).extend actorVar w) translatedTail.a

def enabledWorker (phase : Val) (xs : List Val) (w : Val) : Bool :=
  decide (phase = waiting) || decide (w ∈ xs)

def publishValue (m : Entries) (xs : List Val) (w : Val) :=
  recordValue (updateMapEntries m w sent) (canonSet (xs ++ [w]))

theorem guardRead (m : Entries) (xs : List Val) (w : Val) :
    evalM Surface.elabCfg .empty (((Model.env (recordValue m xs)).extend actorVar w).extend paramVar w)
      testTm.e =
      (match mapLookup m w with
      | none => .err
      | some phase => .ok (.bool (enabledWorker phase xs w))) := by
  change evalM _ _ _ (.or (.eq (.mapIdx (.fst (.var "self")) (.var paramVar)) (.inl (.boolLit false)))
    (.mem (.var paramVar) (.snd (.var "self")))) = _
  have self :
      (((Model.env (recordValue m xs)).extend actorVar w).extend paramVar w) "self" =
        some (recordValue m xs) := by kernel_rfl
  have worker :
      (((Model.env (recordValue m xs)).extend actorVar w).extend paramVar w) paramVar =
        some w := by kernel_rfl
  simp only [evalM,self,worker]
  unfold recordValue enabledWorker waiting
  dsimp only
  cases mapLookup m w with
  | none => rfl
  | some phase =>
    dsimp only
    cases decide (phase = Val.inl (.bool false)) <;> rfl

theorem effect (m : Entries) (xs : List Val) (w : Val) :
    workerResult (recordValue m xs) w =
      match mapLookup m w with
      | none => ([],true)
      | some phase => if enabledWorker phase xs w then ([publishValue m xs w],false) else ([],false) := by
  have hit : ((Model.env (recordValue m xs)).extend actorVar w) actorVar = some w := by kernel_rfl
  unfold workerResult
  change evalActionM _ _ (.letAct paramVar (.var actorVar) (.req testTm.e (.ret updateTm.e))) = _
  rw [alias_outcome hit,evalActionM,guardRead]
  cases mapLookup m w with
  | none => rfl
  | some phase =>
    dsimp only
    cases enabledWorker phase xs w <;> rfl

theorem tableEffect {n} {m : Entries} {f : Fin n → Val} (h : Table m f)
    (xs : List Val) (i : Fin n) :
    let w := Parametric.key i
    workerResult (recordValue m xs) w =
      (if enabledWorker (f i) xs w then ([publishValue m xs w],false) else ([],false)) ∧
    Table (updateMapEntries m w sent) (Parametric.write f i sent) := by
  refine ⟨?_,h.store i sent⟩
  rw [effect,h.read]

#print axioms tableEffect
run_cmd audit ``tableEffect
end F0029.Induction.Run
