import FamilyCondition
import FamilyPairTr

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def updateTm :=
  Tm.pair (Tm.mapUpdate (Tm.fst recordTm) workerTm rightTag)
    (columnWrite workerTm (Tm.snd recordTm))

def writeAtSlot (i : Nat) : Option (Ident × SExpr) :=
  match guarded.value with
  | .mk (.struct _ _ given _) _ => do
    let (x,some e) ← given[i]? | none
    return (x,e)
  | _ => none

def mapWrite := (writeAtSlot 0).get (by kernel_rfl)
def extraWrite := (writeAtSlot 1).get (by kernel_rfl)

variable {s : Check.St} {xs : List Ident}

theorem extraLayout (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth extraType = some extraShape := by
  unfold declared
  rewrite [Methods.frame]
  kernel_rfl

theorem valueTerm (r : ReadyBody s xs) :
    Family.Decl.Term (bodyCx s) 988 guarded.value updateTm := by
  unfold updateTm
  refine struct_term r (by kernel_rfl) ((layoutAt xs).trans (by kernel_rfl)) (declFields xs) (fieldsLay r) viewSelf rfl ?_
  refine write_pair (f := firstSlot) (g := secondSlot) (i := mapWrite.1) (j := extraWrite.1)
    (l := mapWrite.2) (b := extraWrite.2) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) ?_ ?_
  · refine destination r (by kernel_rfl) (by kernel_rfl) rfl ?_
    refine write_term (i := cAtom) (j := cTag) r (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
      rfl ?_ ?_ ?_
    · exact getField (i := 0) r (by kernel_rfl) (by kernel_rfl) rfl
    · exact getWorker r (by kernel_rfl) (by kernel_rfl)
    · exact getTag (i := 1) r (by kernel_rfl) rfl
  · refine destination r (by kernel_rfl) (by kernel_rfl) rfl ?_
    first
    | exact int_term r (noBits r (by kernel_rfl))
    | refine union_term r ?_ rfl ?_ ?_
      · exact Binary.mk (noBits r (by kernel_rfl)) (noBits r (by kernel_rfl))
      · exact getField (i := 1) r (by kernel_rfl) (by kernel_rfl) rfl
      · refine singleton_term r (by kernel_rfl) (extraLayout xs) rfl ?_
        exact getWorker r (by kernel_rfl) (by kernel_rfl)

#print axioms valueTerm
run_cmd audit ``valueTerm
end F0029.Induction.Run
