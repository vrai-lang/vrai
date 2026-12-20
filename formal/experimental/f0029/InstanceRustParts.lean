import InstanceRustInputs

namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Family.Decl Pipeline.Surface
open Instance.Run (header idx initDecl annotations)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 800000
set_option cbv.maxSteps 180000
attribute [local cbv_opaque] String.hash Std.HashMap.toList

attribute [local cbv_opaque] recordedState annotations Tr.Cx.tyAtRec Tr.Cx.resAtRec
  Tr.Cx.patTyRec Tr.Cx.wantAtRec
attribute [local cbv_eval] recordedTypes noOpaque noDerived noOps bareAtoms
  tyRead resRead patTyRead wantRead
attribute [local cbv_simproc cbv_eval] fastTy fastRes fastPat

open Pipeline.Surface.Tr.Fragment (headerKey)
open Instance.Run (methods)

def byKey (hs : List Tr.Fragment.Header) (x : String) := hs.find? fun h => headerKey h == x

theorem lookupKey {ns i hs s t} (a : Tables ns i hs s t) (x : String) :
    t.fnDefs.get? x = (byKey hs x).map (fun h => (h.2,0)) ∧
    t.callables.get? x = (byKey hs x).map (fun h => Methods.callable ns i h.2) := by
  unfold byKey
  cases found : hs.find? (fun h => headerKey h == x) with
  | some h =>
    have name := List.find?_some found
    have eq : headerKey h = x := eq_of_beq name
    obtain ⟨c,d⟩ := a.installed h (List.mem_of_find?_eq_some found)
    rw [eq] at c d
    exact ⟨d,c⟩
  | none =>
    have miss : x ∉ hs.map headerKey := by
      intro mem
      obtain ⟨h,hm,rfl⟩ := List.mem_map.mp mem
      have nope := List.find?_eq_none.mp found h hm
      simp at nope
    exact ⟨(a.absent x miss).2,(a.absent x miss).1⟩

-- Keep the physical maps opaque. These two rules cover every key,
-- including misses and declarations of the wrong kind.
def bodiesByKey := Instance.Run.declared.fnDefs
def signaturesByKey := Instance.Run.declared.callables

theorem cleared : recordedState.effects = [] := rfl
theorem readBodies : recordedState.fnDefs = bodiesByKey := by kernel_rfl
theorem readSignatures : recordedState.callables = signaturesByKey := by kernel_rfl

theorem definitionAt (x : String) :
    bodiesByKey.get? x = (byKey methods x).map (fun h => (h.2,0)) :=
  (lookupKey Instance.Run.tables x).1

theorem signatureAt (x : String) :
    signaturesByKey.get? x =
      (byKey methods x).map (fun h => Methods.callable Instance.Run.plan.names idx h.2) :=
  (lookupKey Instance.Run.tables x).2

attribute [local cbv_opaque] bodiesByKey signaturesByKey Std.HashMap.get?
attribute [local cbv_eval] cleared readBodies readSignatures definitionAt signatureAt

/-- Avoid generating the large dependent equation for inject. Split a
    nullary variant into its last, first and subsequent alternatives. -/
theorem lastTag {Φ Γ} :
    Tr.nullary (Φ := Φ) (Γ := Γ) [.bool] 0 = .ok (Tr.Tm.boolLit false) := by rfl

theorem moreTags {Φ Γ} (t : TypedTLA.Ty) (ts : List TypedTLA.Ty) (i : Nat) :
    Tr.nullary (Φ := Φ) (Γ := Γ) (.bool :: t :: ts) i =
      if i == 0 then .ok (Tr.Tm.inl (Front.sumTy (t :: ts)) (Tr.Tm.boolLit false))
      else (Tr.nullary (Φ := Φ) (Γ := Γ) (t :: ts) (i-1)).map (Tr.Tm.inr .bool) := by
  cases i <;> rfl

attribute [local cbv_opaque] Tr.nullary
attribute [local cbv_eval] lastTag moreTags Tr.Tm.tup.eq_def

attribute [local cbv_eval] Tr.trBlockA.eq_def Tr.trA.eq_def Tr.tr.eq_def
  Tr.trFields.eq_def Tr.trDest.eq_def Tr.trAt.eq_def Tr.trPath.eq_def Tr.tyDom.eq_def
  Tr.typeDom.eq_def Tr.binderDom.eq_def

theorem initEq :
    (Tr.stepActOf recordedState stateTy startFn (fun _ => none) false).toOption.map
      (·.a) = some capture.2.1.init := by
  conv => lhs; cbv
  kernel_rfl

#print axioms initEq
run_cmd Induction.audit ``initEq

attribute [local cbv_eval] Tr.trAny.eq_def Tr.inlineA.eq_def Tr.bindParamsA.eq_def
  Tr.trMethod.eq_def Tr.trBinary.eq_def Tr.Tm.field.eq_def

theorem nextEq :
    (Tr.stepActOf recordedState stateTy stepFn (Pipeline.Model.selfTy stateTy) true).toOption.map
      (·.a) = some capture.2.1.next := by
  conv => lhs; cbv
  kernel_rfl

#print axioms nextEq
run_cmd Induction.audit ``nextEq

def resolvePredicate (p : Frame.Ref) : Option Tr.ResolvedFn :=
  (source methods p).map fun h => (h.2,0,key p)

theorem resolvedPredicates (v : Log) (S : TypedTLA.Ty) {ps : List Frame.Ref}
    {ds : List Tr.ResolvedFn} (subset : ps ⊆ header.invs)
    (present : ps.mapM resolvePredicate = some ds) :
    (ps.map Frame.Ref.expr).mapM (Tr.statePred (finalLog v) S) =
      ds.mapM (Tr.statePredFn (finalLog v) S (fun _ => none)) := by
  induction ps generalizing ds with
  | nil =>
    simp at present
    subst ds
    rfl
  | cons p ps ih =>
    have mem : p ∈ refs header := .tail _ (.tail _ (subset (.head _)))
    obtain ⟨m,src,read,_⟩ := resolution v mem
    rw [List.mapM_cons,resolvePredicate,src] at present
    cases rest : ps.mapM resolvePredicate with
    | none => rw [rest] at present; contradiction
    | some tail =>
      rw [rest] at present
      cases Option.some.inj present
      have one : Tr.statePred (finalLog v) S p.expr =
          Tr.statePredFn (finalLog v) S (fun _ => none) (m.2,0,key p) := by
        unfold Tr.statePred Tr.statePredIn
        rw [read]
        rfl
      rw [List.map_cons,List.mapM_cons,List.mapM_cons,one]
      rw [ih (fun _ hm => subset (.tail _ hm)) rest]
      rfl

def requestedDefs := (header.invs.mapM resolvePredicate).get (by kernel_rfl)
elab "predicates%" : term => return Lean.toExpr requestedDefs
def predicateFns : List Tr.ResolvedFn := predicates%

theorem compactPredicates : header.invs.mapM resolvePredicate = some predicateFns := by kernel_rfl

attribute [local cbv_eval] Tr.trBlockAt.eq_def Tr.trBlock.eq_def Tr.trQuant.eq_def

theorem invEq :
    ((header.invs.map Frame.Ref.expr).mapM (Tr.statePred recordedState stateTy)).toOption.map
      (List.map (·.e)) = some capture.2.1.invs := by
  rw [show (header.invs.map Frame.Ref.expr).mapM (Tr.statePred recordedState stateTy) =
      predicateFns.mapM (Tr.statePredFn recordedState stateTy (fun _ => none)) from
    resolvedPredicates log stateTy (fun _ hm => hm) compactPredicates]
  conv => lhs; cbv
  kernel_rfl

#print axioms invEq
run_cmd Induction.audit ``invEq

/-- Recover the typed witness after comparing its erased form. A failed
    translation cannot supply a witness, even for an empty inventory. -/
theorem exactResult {α β : Type} {e : Except String α} {f : α → β} {b : β}
    (ok : e.toOption.map f = some b) : ∃ x, e = .ok x ∧ f x = b := by
  cases e with
  | error _ => contradiction
  | ok x => exact ⟨x,rfl,Option.some.inj ok⟩

def Parts (st : St) (S : TypedTLA.Ty) (b : Tr.Behavior)
    (rs : List Frame.Ref) (M : Pipeline.Model) : Prop :=
  (∃ a, Tr.stepActOf st S b.init (fun _ => none) false = .ok a ∧ a.a = M.init) ∧
  (∃ a, Tr.stepActOf st S b.next (Pipeline.Model.selfTy S) true = .ok a ∧ a.a = M.next) ∧
  (∃ ps, (rs.map Frame.Ref.expr).mapM (Tr.statePred st S) = .ok ps ∧
    ps.map (·.e) = M.invs)

theorem parts : Parts recordedState layout behavior header.invs capture.2.1 := by
  unfold Parts
  rw [compactLayout,compactInit,compactNext]
  exact ⟨exactResult initEq,exactResult nextEq,exactResult invEq⟩

private def returns : TypedTLA.Action → Bool
  | .ret _ => true
  | _ => false

theorem rejectSwapped :
    ¬Parts recordedState layout behavior header.invs
      {capture.2.1 with init := capture.2.1.next, next := capture.2.1.init} := by
  have init : returns capture.2.1.init = true := by kernel_rfl
  have step : returns capture.2.1.next = false := by kernel_rfl
  intro swapped
  obtain ⟨a,found,eq⟩ := parts.1
  obtain ⟨b,other,wrong⟩ := swapped.1
  have mismatch : capture.2.1.init = capture.2.1.next :=
    eq.symm.trans ((congrArg (·.a) (Except.ok.inj (found.symm.trans other))).trans wrong)
  rw [mismatch,step] at init
  contradiction

theorem rejectSkipped :
    ¬Parts recordedState layout behavior header.invs {capture.2.1 with invs := []} := by
  have present : capture.2.1.invs.isEmpty = false := by kernel_rfl
  intro dropped
  obtain ⟨ps,found,eq⟩ := parts.2.2
  obtain ⟨qs,other,wrong⟩ := dropped.2.2
  have same := Except.ok.inj (found.symm.trans other)
  subst qs
  rw [← eq,wrong] at present
  contradiction

#print axioms parts
#print axioms rejectSwapped
#print axioms rejectSkipped
run_cmd Induction.audit ``parts
run_cmd Induction.audit ``rejectSwapped
run_cmd Induction.audit ``rejectSkipped

end F0029.RustSearch.Kernel
