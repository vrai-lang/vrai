import FamilyCommitHelpers

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def deciding := readAt decideSelf decideParam
def eligible := Tm.mem deciding (setLit tagTy [working,prepared])
def commitTest (n : Nat) := Tm.and (Tm.eq deciding prepared) (canTest n)
def abortTest (n : Nat) := Tm.and eligible (noneTest n)

variable {s : Check.St} {n : Nat}

theorem setLayout (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth (.set cTag) = some (.set tagTy) := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

theorem canCall {p q} (r : Ready (decideCx s) (labels n))
    (ty : (annotations (labels n)).ty (slot p) = some (.def_ stateId)) :
    Family.Decl.Term (decideCx s) 980 (send p canRef.member [] q) (canTest n) := by
  have sig : signature schema.names stateId methods canRef =
      some (.fn [.def_ stateId] .bool) := by kernel_rfl
  have hits := (tablesAt (labels n)).hit sig
  refine helper_term (k := key canRef) (f := canFn) (e := canParts.2.1)
    (z := match canFn.body with | .mk _ _ span => span) r ty (visibleState _) rfl decideSelf (by kernel_rfl)
    ?_ hits.1 (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) rfl ?_ ?_
  · rw [hits.2]
    kernel_rfl
  · exact (layoutAt _).trans (congrArg some mapState.symm)
  · exact canAll (s := s) ⟨rfl,r.plain,r.book,r.tables⟩

theorem noneCall {p q} (r : Ready (decideCx s) (labels n))
    (ty : (annotations (labels n)).ty (slot p) = some (.def_ stateId)) :
    Family.Decl.Term (decideCx s) 980 (send p noneRef.member [] q) (noneTest n) := by
  have sig : signature schema.names stateId methods noneRef =
      some (.fn [.def_ stateId] .bool) := by kernel_rfl
  have hits := (tablesAt (labels n)).hit sig
  refine helper_term (k := key noneRef) (f := noneFn) (e := noneParts.2.1)
    (z := match noneFn.body with | .mk _ _ span => span) r ty (visibleState _) rfl decideSelf (by kernel_rfl)
    ?_ hits.1 (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) rfl ?_ ?_
  · rw [hits.2]
    kernel_rfl
  · exact (layoutAt _).trans (congrArg some mapState.symm)
  · exact noneAll (s := s) ⟨rfl,r.plain,r.book,r.tables⟩

local macro "ordinaryOp" r:ident : tactic => `(tactic|
  exact Binary.mk (noBits $r (by kernel_rfl)) (noBits $r (by kernel_rfl)))

local macro "readDecision" r:ident : tactic => `(tactic| (
  unfold deciding readAt
  refine index_term $r ?_ ?_
  · exact getMap $r (by kernel_rfl) (by kernel_rfl) rfl decideSelf
  · exact local_term $r (by kernel_rfl) (by kernel_rfl) decideParam))

theorem commitGuard (r : Ready (decideCx s) (labels n)) :
    trAt 984 .empty decideEnv (decideCx s) .bool commitArm.guard = .ok (commitTest n) := by
  refine Term.expect rfl ?_
  unfold commitTest
  refine and_term r ?_ ?_ ?_
  · ordinaryOp r
  · refine equal_term r ?_ rfl ?_ ?_
    · ordinaryOp r
    · readDecision r
    · exact four_tag (i := 1) r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl
  · exact canCall r (by kernel_rfl)

theorem abortGuard (r : Ready (decideCx s) (labels n)) :
    trAt 984 .empty decideEnv (decideCx s) .bool abortArm.guard = .ok (abortTest n) := by
  refine Term.expect rfl ?_
  unfold abortTest eligible
  refine and_term r ?_ ?_ ?_
  · ordinaryOp r
  · refine literal_member r ?_ rfl ?_ ?_
    · ordinaryOp r
    · readDecision r
    · refine two_set r (by kernel_rfl) (setLayout _) rfl ?_ ?_
      · exact four_tag (i := 0) r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl
      · exact four_tag (i := 1) r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl
  · exact noneCall r (by kernel_rfl)

#print axioms commitGuard
run_cmd audit ``commitGuard
#print axioms abortGuard
run_cmd audit ``abortGuard
end F0029.Induction.Run
