import FamilyTestTr

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {s : Check.St} {xs : List Ident}

theorem getField {p q d i} {x : Ident} {τ} {v : Tm .empty updateEnv τ}
    (r : ReadyBody s xs) (ty : (annotations xs).ty (slot p) = some (.def_ stateId))
    (idx : stateFields.findIdx? (·.name == x.text) = some i)
    (project : Tm.field [mapShape,extraShape] i recordTm = .ok ⟨τ,v⟩) :
    Family.Decl.Term (bodyCx s) (d+3) (.mk (.field (.mk .selfValue p) x) q) v := by
  refine field_term r ty (declFields xs) (visibleState xs) (fieldsLay r) idx ?_ project
  exact (self_term (Φ := .empty) (p := p) (d := d) r rfl viewSelf).expect rfl

theorem getWorker {p q d} {x : Ident}
    (r : ReadyBody s xs)
    (eq : (annotations xs).res (slot q) = some (.local_ x.text))
    (name : x.text = guarded.x.text) :
    Family.Decl.Term (bodyCx s) (d+2) (localExpr x q p) workerTm := by
  refine local_term r eq ?_ viewParam
  rw [name]
  kernel_rfl

theorem getTag {p q d i} {x : Ident} {v : Tm .empty updateEnv tagTy}
    (r : ReadyBody s xs)
    (eq : (annotations xs).res (slot q) = some (.ctor cTag i))
    (inj : nullary [.bool,.bool] i = .ok v) :
    Family.Decl.Term (bodyCx s) (d+2) (localExpr x q p) v :=
  tag_term r eq (declTags _) (by kernel_rfl) inj

local macro "binaryTypes" r:ident : tactic => `(tactic|
  exact Binary.mk (noBits $r (by kernel_rfl)) (noBits $r (by kernel_rfl)))

theorem condition (r : ReadyBody s xs) :
    trAt 990 .empty updateEnv (bodyCx s) .bool guarded.guard = .ok testTm := by
  refine Term.expect rfl ?_
  unfold testTm
  refine or_term r ?_ ?_ ?_
  · binaryTypes r
  · refine equal_term r ?_ rfl ?_ ?_
    · binaryTypes r
    · refine index_term r ?_ ?_
      · exact getField (i := 0) r (by kernel_rfl) (by kernel_rfl) rfl
      · exact getWorker r (by kernel_rfl) (by kernel_rfl)
    · exact getTag (i := 0) r (by kernel_rfl) rfl
  · first
    | refine member_term r ?_ rfl ?_ ?_
      · binaryTypes r
      · exact getWorker r (by kernel_rfl) (by kernel_rfl)
      · exact getField (i := 1) r (by kernel_rfl) (by kernel_rfl) rfl
    | refine equal_term r ?_ rfl ?_ ?_
      · binaryTypes r
      · exact getField (i := 1) r (by kernel_rfl) (by kernel_rfl) rfl
      · exact int_term r (noBits r (by kernel_rfl))

#print axioms condition
run_cmd audit ``condition
end F0029.Induction.Run
