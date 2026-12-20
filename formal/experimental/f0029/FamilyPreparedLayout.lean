import FamilyManagerMap
import FamilyPreparedRequests

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 1250000
set_option Elab.async false

open TypedTLA

abbrev Ready (cx : Cx) (xs : List Ident) := Recorded cx (declared xs) (annotations xs)

def tmId := typeIndex (stateFields[1]'(of_decide_eq_true (by kernel_rfl))).ty
def msgId := typeIndex (valueType (stateFields[3]'(of_decide_eq_true (by kernel_rfl))).ty)

def tmShape := Ty.sum .bool .bool
def msgShape := Ty.sum .atom (.sum .bool .bool)
def columns := [mapShape,tmShape,Ty.set .atom,Ty.set msgShape]
def recordShape := Front.tupTy columns

theorem recordState : recordShape = stateShape := by kernel_rfl

theorem fieldsAt :
    stateFields.map (·.ty) =
      [cMap,.def_ tmId,.set cAtom,.set (.def_ msgId)] := by kernel_rfl

theorem variantAt {xs : List Ident} (i : Nat)
    (hit : (populatedTypes xs).types[i]? = some ⟨(tagsOf i).1,.variant (tagsOf i).2⟩) :
    (declared xs).types[i]? = some ⟨(tagsOf i).1,.variant (tagsOf i).2⟩ := by
  unfold declared
  rw [Methods.frame,(typedAt _).frame]
  exact hit

theorem layoutFields {cx : Cx} {xs : List Ident} (r : Ready cx xs) :
    stateFields.mapM (fun fd => cx.lay fd.ty) = .ok columns := by
  have eq : stateFields.mapM (fun fd => cx.lay fd.ty) =
      (stateFields.map (·.ty)).mapM cx.lay := by kernel_rfl
  rw [eq,fieldsAt]
  simp only [List.mapM_cons,List.mapM_nil]
  rw [same_layout r.tables (mapLayout xs),
      same_layout (c := .def_ tmId) (τ := tmShape) r.tables (by unfold declared; rw [Methods.frame]; kernel_rfl),
      same_layout (c := .set cAtom) (τ := .set .atom) r.tables (by unfold declared; rw [Methods.frame]; kernel_rfl),
      same_layout (c := .set (.def_ msgId)) (τ := .set msgShape) r.tables (by unfold declared; rw [Methods.frame]; kernel_rfl)]
  rfl

#print axioms recordState
run_cmd audit ``recordState
#print axioms layoutFields
run_cmd audit ``layoutFields
end F0029.Induction.Run
