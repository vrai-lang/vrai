import FamilyInstance

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem unitsUnchanged (t : Check.St) (last : Log) (id : Nat) (h : Frame.Header) :
    (completed t last id h).typeUnits = t.typeUnits := by
  have keep (rs : List Frame.Ref) (a : Check.St) :
      (rs.foldl recordRef a).typeUnits = a.typeUnits := by
    induction rs generalizing a with
    | nil => rfl
    | cons p ps ih => exact ih (recordRef a p)
  exact keep h.invs (after id (putLog t last) h.init h.next)

theorem noTypeCheck (xs : List Ident) (last : Log) :
    typeOkOf (resultAt xs last) (.def_ stateId) stateShape 0 = .ok none := by
  have unit : (resultAt xs last).typeUnits[stateId]? = some 0 := by
    unfold resultAt
    rw [show (clearEffects _).typeUnits = (declared xs).typeUnits from
      unitsUnchanged (declared xs) last stateId header]
    unfold declared
    rw [Methods.frame]
    kernel_rfl
  have no := noRangeAt (tablesFor xs last) unit (fun _ => Tm.var "self")
  simp only [typeOkOf]
  unfold rangeCx at no
  rw [no]
  rfl

#print axioms noTypeCheck
run_cmd audit ``noTypeCheck

/-- All translations refer to one output of the production checker. -/
structure Components (n : Nat) (s : Check.St) : Prop where
  check : Check.checkModelInfo (graphAt n) request.2 true false =
    .ok ({invariants := header.invs.map key,deadlock := header.deadlock},s)
  state : stateOf s = .ok (.def_ stateId,stateShape)
  behavior : behaviorOf s = .ok route
  start : stepActOf s stateShape route.init (fun _ => none) false = .ok (initialAction n)
  step : stepActOf s stateShape route.next (Pipeline.Model.selfTy stateShape) true =
    .ok (translatedAction n)
  ranges : typeOkOf s (.def_ stateId) stateShape 0 = .ok none
  pred : statePred s stateShape goalRef.expr = .ok (goalTm n)
  reference : refFn s goalRef.expr = .ok (goalHeader.2,0,key goalRef)
  effects : s.effects = []

theorem components (n : Nat) (pos : 0 < n) :
    ∃ s, Components n s := by
  obtain ⟨last,run,book⟩ := annotated n pos
  have t := tablesFor (labels n) last
  have plain := ordinaryAt (labels n) last
  refine ⟨resultAt (labels n) last,run.1,run.2.2,run.2.1,?_,stepTranslated n _ t plain book,
    noTypeCheck _ _,?_,findGoal t book,t.effects⟩
  · exact initialTranslation ⟨rfl,plain,book,t⟩
  · exact atGoal ⟨rfl,plain,book,t⟩

#print axioms components
run_cmd audit ``components
end F0029.Induction.Run
