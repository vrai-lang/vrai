import FamilyPreparedValues
import FamilyFieldValues

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 1400000
set_option Elab.async false

open TypedTLA

variable {Γ : TyEnv}

def pack (m : Tm .empty Γ mapShape) (t : Tm .empty Γ tmShape)
    (p : Tm .empty Γ (.set .atom)) (s : Tm .empty Γ (.set msgShape)) : Tm .empty Γ recordShape :=
  Tm.pair m (Tm.pair t (Tm.pair p s))

def valuesOf (m : Tm .empty Γ mapShape) (t : Tm .empty Γ tmShape)
    (p : Tm .empty Γ (.set .atom)) (s : Tm .empty Γ (.set msgShape)) : List (STm .empty Γ) :=
  [⟨_,m⟩,⟨_,t⟩,⟨_,p⟩,⟨_,s⟩]

theorem packValues (m : Tm .empty Γ mapShape) (t : Tm .empty Γ tmShape)
    (p : Tm .empty Γ (.set .atom)) (s : Tm .empty Γ (.set msgShape)) :
    tupOf columns (valuesOf m t p s) = .ok (pack m t p s) := by
  unfold tupOf valuesOf columns
  simp only [List.map_cons,List.map_nil,↓reduceDIte]
  rfl

def tmSlot := stateFields[1]'(of_decide_eq_true (by kernel_rfl))
def votesSlot := stateFields[2]'(of_decide_eq_true (by kernel_rfl))
def messagesSlot := stateFields[3]'(of_decide_eq_true (by kernel_rfl))

theorem destinations : (stateFields.zip columns).zipIdx =
    [((firstSlot,mapShape),0),((tmSlot,tmShape),1),((votesSlot,.set .atom),2),
      ((messagesSlot,.set msgShape),3)] := by kernel_rfl

def initialColumn : Tm .empty (fun _ => none) (.pair tmShape (.pair (.set .atom) (.set msgShape))) :=
  Tm.pair tmInit (Tm.pair (setLit .atom []) (setLit msgShape []))
def columnValue := TypedTLA.Val.pair (.inl (.bool false)) (.pair (.set []) (.set []))

def initialRecord (n : Nat) :=
  pack (mapTm n) tmInit (setLit .atom []) (setLit msgShape [])
def initialAction (n : Nat) := Ta.ret ((initialRecord n).cast recordState)

def startTM := (startField 1).get (by kernel_rfl)
def startVotes := (startField 2).get (by kernel_rfl)
def startMessages := (startField 3).get (by kernel_rfl)

theorem initialTranslation {s : Check.St} {n : Nat}
    (r : Ready (startCx s) (labels n)) :
    stepActOf s stateShape route.init (fun _ => none) false = .ok (initialAction n) := by
  unfold initialAction initialRecord
  refine init_return initHeader.2 recordState rfl ?_
  refine record_start r (by kernel_rfl) ((layoutAt _).trans (congrArg some recordState.symm))
    (declFields _) (layoutFields r) ?_ (packValues _ _ _ _)
  rw [destinations]
  unfold valuesOf
  refine Values.write (i := startMap.1) (e := startMap.2) (by kernel_rfl) ?_ ?_
  · exact destination r (by kernel_rfl) (by kernel_rfl) rfl (initialMapTr r)
  refine Values.write (i := startTM.1) (e := startTM.2) (by kernel_rfl) ?_ ?_
  · refine destination r (by kernel_rfl) (by kernel_rfl) rfl ?_
    exact tag_value (i := 0) r (by kernel_rfl) (tmTypes r.tables) rfl
  refine Values.write (i := startVotes.1) (e := startVotes.2) (by kernel_rfl) ?_ ?_
  · exact destination r (by kernel_rfl) (by kernel_rfl) rfl (empty_term r (by kernel_rfl) (voteLayout _))
  refine Values.write (i := startMessages.1) (e := startMessages.2) (by kernel_rfl) ?_ .nil
  exact destination r (by kernel_rfl) (by kernel_rfl) rfl (empty_term r (by kernel_rfl) (messagesLayout _))

#print axioms initialTranslation
run_cmd audit ``initialTranslation
end F0029.Induction.Run
