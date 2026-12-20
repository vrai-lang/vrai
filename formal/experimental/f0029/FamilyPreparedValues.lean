import FamilyPreparedLayout
import FamilyVariantTr

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
set_option Elab.async false

open TypedTLA

def tmInit {Γ} : Tm .empty Γ tmShape := Tm.inl _ (Tm.boolLit false)
def done {Γ} (b : Bool) : Tm .empty Γ tmShape := Tm.inr _ (Tm.boolLit b)
def vote {Γ} (x : Tm .empty Γ .atom) : Tm .empty Γ msgShape := Tm.inl _ x
def commitMsg {Γ} : Tm .empty Γ msgShape := Tm.inr _ (Tm.inl _ (Tm.boolLit false))
def abortMsg {Γ} : Tm .empty Γ msgShape := Tm.inr _ (Tm.inr _ (Tm.boolLit false))

def managerCtor := (tagsOf tmId).2[1]'(of_decide_eq_true (by kernel_rfl))
def messageCtor := (tagsOf msgId).2[0]'(of_decide_eq_true (by kernel_rfl))
def flagField := managerCtor.fields[0]'(of_decide_eq_true (by kernel_rfl))
def rmField := messageCtor.fields[0]'(of_decide_eq_true (by kernel_rfl))

theorem tmLayout (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth (.def_ tmId) = some tmShape := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

theorem msgLayout (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth (.def_ msgId) = some msgShape := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

theorem voteLayout (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth (.set cAtom) = some (.set .atom) := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

theorem messagesLayout (xs : List Ident) :
    Front.lay (declared xs) Front.layDepth (.set (.def_ msgId)) = some (.set msgShape) := by
  unfold declared
  rw [Methods.frame]
  kernel_rfl

variable {cx : Cx} {xs : List Ident} {Γ : TyEnv} {d : Nat} {p q : Span}

theorem tmTypes (t : TranslationState cx.st (declared xs)) : cx.payloadTys (.def_ tmId) = .ok [.bool,.bool] := by
  have decl := variantAt (xs := xs) tmId (by kernel_rfl)
  have shape : (tagsOf tmId).2.map (fun k => k.fields.map (·.ty)) = [[],[.bool]] := by kernel_rfl
  have flag : cx.lay .bool = .ok .bool := same_layout t rfl
  simp only [Cx.payloadTys,Cx.ctors,t.types,decl,shape,Bind.bind,Except.bind,pure,
    Except.pure,List.mapM_cons,List.mapM_nil,flag]
  rfl

theorem msgTypes (t : TranslationState cx.st (declared xs)) : cx.payloadTys (.def_ msgId) = .ok [.atom,.bool,.bool] := by
  have decl := variantAt (xs := xs) msgId (by kernel_rfl)
  have shape : (tagsOf msgId).2.map (fun k => k.fields.map (·.ty)) = [[cAtom],[],[]] := by kernel_rfl
  have atom : cx.lay cAtom = .ok .atom := same_layout t (carrierLayout xs)
  simp only [Cx.payloadTys,Cx.ctors,t.types,decl,shape,Bind.bind,Except.bind,pure,
    Except.pure,List.mapM_cons,List.mapM_nil,atom]
  rfl

theorem doneTerm {x y : Ident} {z b} (r : Ready cx xs)
    (ty : (annotations xs).ty (slot p) = some (.def_ tmId))
    (name : x.text = "Done") (arg : y.text = "committed") :
    Family.Decl.Term cx (d+5) (.mk (.struct ⟨[x],z⟩ [] [(y,some (.mk (.bool b) q))] none) p)
      (done (Γ := Γ) b) := by
  refine payload_value (k := managerCtor) (f := flagField) (ts := [.bool,.bool])
    (v := Tm.boolLit b) (i := 1) r ty (tmLayout xs) (variantAt tmId (by kernel_rfl))
    ?_ (by kernel_rfl) (same_layout r.tables (by kernel_rfl)) (tmTypes r.tables) ?_ rfl
  · simp only [List.getLast?_singleton,Option.map_some,Option.getD_some,name]
    kernel_rfl
  · refine write_single (i := y) (l := .mk (.bool b) q) none rfl ?_
      (destination r (by kernel_rfl) (by kernel_rfl) rfl (bool_value r))
    simp only [List.find?,arg]
    kernel_rfl

theorem voteTerm {x y : Ident} {z var} (r : Ready cx xs)
    (ty : (annotations xs).ty (slot p) = some (.def_ msgId))
    (name : x.text = "PreparedMsg") (arg : y.text = "rm")
    (loc : cx.locals.lookup "rm" = some var) (bound : Γ var = some .atom) :
    Family.Decl.Term cx (d+2) (.mk (.struct ⟨[x],z⟩ [] [(y,none)] none) p)
      (vote (variableAt bound)) := by
  have nameEq : rmField.name = "rm" := by kernel_rfl
  have typeEq : rmField.ty = cAtom := by kernel_rfl
  refine payload_value (k := messageCtor) (f := rmField) (ts := [.atom,.bool,.bool])
    (v := variableAt bound) (i := 0) r ty (msgLayout xs) (variantAt msgId (by kernel_rfl))
    ?_ (by kernel_rfl) (by rw [typeEq]; exact same_layout r.tables (carrierLayout xs)) (msgTypes r.tables) ?_ rfl
  · simp only [List.getLast?_singleton,Option.map_some,Option.getD_some,name]
    kernel_rfl
  · exact shorthand_atom (arg.trans nameEq.symm) (by kernel_rfl) (by kernel_rfl) (by rw [nameEq]; exact loc) bound

#print axioms tmTypes
run_cmd audit ``tmTypes
#print axioms msgTypes
run_cmd audit ``msgTypes
#print axioms doneTerm
run_cmd audit ``doneTerm
#print axioms voteTerm
run_cmd audit ``voteTerm
end F0029.Induction.Run
