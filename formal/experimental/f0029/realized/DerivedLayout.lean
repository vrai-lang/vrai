import RecordedProgram
import FamilyDispatchTr
import FamilyFieldValues
import FamilyVariantTr
import FamilyLogic
import FamilyWrites

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 240000
set_option Elab.async false

abbrev SelfEnv := Pipeline.Model.selfTy stateShape
abbrev Step := Ta .empty SelfEnv stateShape

def stepCx (s : Check.St) := nextCx s (key header.next) nextHeader.2.name.text

theorem tablesFor (xs : List Ident) (last : Log) :
    TranslationState (resultAt xs last) (declared xs) :=
  complete_tables (declared xs) last stateId header

theorem declared_atoms (xs : List Ident) :
    (declared xs).types[carrierId]? = some ⟨header.carrier.text,.atoms (xs.map Ident.text)⟩ := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

theorem declFields (xs : List Ident) :
    (declared xs).types[stateId]? = some ⟨ownerSchema.state,.struct stateFields⟩ := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

theorem visibleState (xs : List Ident) :
    (declared xs).opaqueTys.contains stateId = false := by
  unfold declared
  rw [Methods.frame,(typedAt _).frame]
  rfl

def columns := stateFields.map fun f => (Front.lay (populatedTypes []) Front.layDepth f.ty).getD .bool

theorem recordState : Front.tupTy columns = stateShape := by kernel_rfl

variable {cx : Cx} {xs : List Ident} {n : Nat} {s : Check.St}

theorem declaredLayout (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth = Front.lay (populatedTypes xs) Front.layDepth := by
  have same : (declared xs).types = (populatedTypes xs).types ∧
      (declared xs).opaqueTys = (populatedTypes xs).opaqueTys := by
    unfold declared
    rw [Methods.frame]
    exact ⟨rfl,rfl⟩
  exact funext (layout_eq same.1 same.2 Front.layDepth).1

theorem layTable (r : Ready cx xs) :
    Front.lay cx.st Front.layDepth = Front.lay (populatedTypes xs) Front.layDepth :=
  (funext (layout_eq r.tables.types r.tables.opaqueEq Front.layDepth).1).trans (declaredLayout xs)

theorem fieldLayout {c τ} (xs : List Ident)
    (eq : Front.lay (populatedTypes xs) Front.layDepth c = some τ) :
    Front.lay (declared xs) Front.layDepth c = some τ :=
  (congrFun (declaredLayout xs) c).trans eq

theorem layoutFields (r : Ready cx xs) :
    stateFields.mapM (fun fd => cx.lay fd.ty) = .ok columns := by
  simp only [Cx.lay,layTable r]
  kernel_rfl

theorem noBits {p} (r : Ready cx xs)
    (ok : (match (annotations xs).ty (slot p) >>= Front.lay (populatedTypes xs) Front.layDepth with
      | some (.bv ..) => false | _ => true) = true) :
    bvAt cx p = none := by
  apply no_bits r
  rw [← funext (layout_eq r.tables.types r.tables.opaqueEq Front.layDepth).1,layTable r]
  exact ok

def payloads (id : Nat) := (tagsOf id).2.map fun _ => Ty.bool

theorem payloadLayout {id} (r : Ready cx xs)
    (hit : (populatedTypes xs).types[id]? = some ⟨(tagsOf id).1,.variant (tagsOf id).2⟩)
    (empty : (tagsOf id).2.all (fun k => k.fields.isEmpty) = true) :
    cx.payloadTys (.def_ id) = .ok (payloads id) := by
  have ht := r.tables.types
  unfold declared at ht
  rw [Methods.frame] at ht
  simp only [Cx.payloadTys,Cx.ctors,ht,hit,Bind.bind,Except.bind,pure,Except.pure,payloads]
  clear hit
  generalize (tagsOf id).2 = cs at empty ⊢
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.all_cons,Bool.and_eq_true,List.isEmpty_iff] at empty
    simp only [List.map_cons,List.mapM_cons,empty.1,ih empty.2]
    rfl

theorem reenter (r : Ready (stepCx s) (labels n)) (st : cx.st = s) (unit : cx.unit = 0) :
    Ready cx (labels n) :=
  ⟨unit, by rw [st]; exact r.plain, by rw [st]; exact r.book, by rw [st]; exact r.tables⟩

#print axioms layoutFields
#print axioms payloadLayout
run_cmd audit ``layoutFields
run_cmd audit ``payloadLayout
end F0029.Induction.Run
