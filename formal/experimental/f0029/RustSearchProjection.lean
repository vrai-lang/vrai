import RustSearchSweep
import RustSearchInventory
/- Shared recording, translation and binding proof for a single
   record with no outgoing calls. This makes no B0 membership claim. -/
namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option cbv.maxSteps 1200000
set_option pp.maxSteps 380
attribute [local cbv_opaque] String.hash Std.HashMap.toList
attribute [local cbv_eval] Plain.boolFn exprBodyAt.eq_def binaryAt.eq_def defaultBinaryAt.eq_def
  pairAt.eq_def pairRhsAt.eq_def binaryValuesAt.eq_def methodExprAt.eq_def
  bindersAt.eq_def blockAt.eq_def stepAt.eq_def stepBranchAt.eq_def mapOfAt.eq_def
  actionCallAt.eq_def callArgsAt.eq_def stepBlockAt.eq_def stepStmtAt.eq_def
attribute [local cbv_eval] Tr.trBlockA.eq_def Tr.trA.eq_def Tr.tr.eq_def
  Tr.trFields.eq_def Tr.trDest.eq_def Tr.trAt.eq_def Tr.trPath.eq_def Tr.tyDom.eq_def
  Tr.typeDom.eq_def Tr.binderDom.eq_def Tr.Tm.tup.eq_def Tr.Tm.field.eq_def
  Tr.trMethod.eq_def Tr.trBinary.eq_def Tr.trBlockAt.eq_def Tr.trBlock.eq_def Tr.trQuant.eq_def

def logged : Option St := do
  let u ← calls (atBodies true).1 (atBodies true).2
  if !u.pending.isEmpty then none else
    let (_,v) ← ((settings []).run u).toOption
    return {v with effects := []}

/-- Keep the projections of the opaque maps separate until the proof
    has replaced their reads by the insert and lookup equations. -/
def confirm (st : St) (t : Tr.TFull) (actions : Tr.E Tr.Behavior) (dead : Tr.E Bool)
    (cs : Tr.E (List CertifiedRun.Claim)) (gen : Tr.E (List TypedTLA.Expr)) : Prop :=
  t.model.M = capture.2.1 ∧ st.refs = {} ∧
  (Tr.behaviorOf st = actions → Tr.deadlockOf st = dead → CertifiedRun.claims st t = cs →
   CertifiedRun.generated st = gen → AlignmentCases (fun rs sites b =>
      align {capture.1 with requests := rs, sites} st t b produced))

attribute [local cbv_opaque] confirm

def checkB0 : Prop :=
  match logged with
  | none => False
  | some st =>
    match Tr.trFull st with
    | .error _ => False
    | .ok t => confirm st t (Tr.behaviorOf st) (Tr.deadlockOf st)
        (CertifiedRun.claims st t) (CertifiedRun.generated st)

theorem projected : checkB0 := by
  conv => cbv
  refine ⟨?_,?_,?_⟩
  · kernel_rfl
  · kernel_rfl
  intro beh dead cs gen
  simp -zeta only [align,beh,dead,cs,gen,alignOne,CertifiedRun.resolve,
    Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,Std.HashMap.getElem?_emptyWithCapacity]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> kernel_rfl

theorem recordedProjections : ∃ st t,
    checkModel capture.1.graph capture.1.id.model true = .ok st ∧ Tr.trFull st = .ok t ∧
    Tr.disciplineOf st (SurfaceErase.file chosen.file.ast) capture.1.id.model = .ok () ∧
    t.model.M = capture.2.1 ∧ AlignmentCases (fun rs sites b =>
      align {capture.1 with requests := rs, sites} st t b produced) := by
  have h := projected
  unfold checkB0 logged at h
  cases hit : calls (atBodies true).1 (atBodies true).2 with
  | none => rw [hit] at h; contradiction
  | some u =>
    rw [hit] at h
    cases pending : u.pending with
    | cons => simp [pending] at h
    | nil =>
      have done := callsContinue (xs := (atBodies true).1) (s := (atBodies true).2) hit
        (Bodies.done (Family.Decl.drain_empty _ pending))
      rw [List.append_nil] at done
      cases config : (settings []).run u with
      | error err => simp [pending,config,Except.toOption] at h
      | ok pair =>
        obtain ⟨i,v⟩ := pair
        simp only [pending,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,
          config,Except.toOption,Option.bind,Bind.bind,pure] at h
        cases tr : Tr.trFull {v with effects := []} with
        | error err => rw [tr] at h; contradiction
        | ok t =>
          rw [tr] at h
          obtain ⟨same,empty,tests⟩ := h
          have acyclic : Family.Decl.Acyclic v := by
            intro a _ _ _
            have edges : Family.Decl.edges v a = [] := by
              unfold Family.Decl.edges
              rw [show v.refs = {} from empty]
              simp
            exact ⟨1,by decide,by rw [edges]; rfl⟩
          exact ⟨_,t,sweep_accepts done config (Family.Decl.mark v acyclic),tr,rfl,same,
            tests rfl rfl rfl rfl⟩

end F0029.RustSearch.Kernel
