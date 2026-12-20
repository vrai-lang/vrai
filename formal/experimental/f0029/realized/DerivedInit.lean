import DerivedStep
namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 1250000
set_option Elab.async false

open Bridge.Generated
variable {cx : Cx} {n d : Nat} {Γ : TyEnv}

theorem fieldLayout {c τ} (xs : List Ident)
    (eq : Front.lay (populatedTypes xs) Front.layDepth c = some τ) :
    Front.lay (declared xs) Front.layDepth c = some τ := by
  have same : (declared xs).types = (populatedTypes xs).types ∧
      (declared xs).opaqueTys = (populatedTypes xs).opaqueTys := by
    unfold declared
    rw [Methods.frame]
    exact ⟨rfl,rfl⟩
  exact ((layout_eq same.1 same.2 Front.layDepth).1 c).trans eq

theorem mapAt {x b : Ident} {p c sp q bp pat te z e} {τ : TypedTLA.Ty}
    {v : Tm .empty (Γ.extend (cx.name b.text) .atom) τ}
    (r : Ready cx (labels n))
    (ty : (annotations (labels n)).ty (slot p) = some c)
    (lay : Front.lay (populatedTypes (labels n)) Front.layDepth c = some (.map .atom τ))
    (bound : (annotations (labels n)).pat (slot pat) = some (.def_ carrierId))
    (key : x.text = b.text) (ok : notBits τ = true)
    (body : Family.Decl.Term (cx.bind b.text) (d+2) e v) :
    Family.Decl.Term cx (d+4)
      (.mk (.mapOf (localExpr x q sp) e [varBinder b bp pat te z]) p)
      (Tm.mapOf (cx.name b.text) (actorSet n) v) :=
  map_term r ty (fieldLayout _ lay) (declared_atoms _) (by simp [labels]) bound key (body.expect ok)

theorem startAtRecord {p writes path} {vs : List (STm .empty Γ)}
    {v : Tm .empty Γ (Front.tupTy columns)}
    (r : Ready cx (labels n))
    (ty : (annotations (labels n)).ty (slot p) = some (.def_ stateId))
    (args : Values d cx columns writes none columnOrder vs)
    (tuple : tupOf columns vs = .ok v) :
    Family.Decl.Term cx (d+2) (.mk (.struct path [] writes none) p) v :=
  record_start r ty ((layoutAt _).trans (congrArg some recordState.symm))
    (declFields _) (layoutFields r) (destinations.symm ▸ args) tuple

attribute [local irreducible] Family.Decl.Term

abbrev Initial := Ta .empty (fun _ => none) stateShape
def startCx (s : Check.St) := initCx s (key header.init) initHeader.2.name.text

noncomputable def derivedInit (n : Nat) (s : Check.St) (r : Ready (stepCx s) (labels n)) :
    {u : Initial // stepActOf s stateShape route.init (fun _ => none) false = .ok u} := by
  apply Subtype.mk
  apply init_return initHeader.2 recordState
  readLeaf
  apply startAtRecord (reenter r rfl rfl) (by kernel_rfl)
  repeat' first
    | readLeaf
    | apply writtenAt (reenter r rfl rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    | apply mapAt (reenter r rfl rfl)
    | exact Values.nil
  all_goals synthTerm r
  all_goals try readLeaf

theorem initShape (n : Nat) (s : Check.St) (r : Ready (stepCx s) (labels n)) :
    (derivedInit n s r).val.a = (candidate n).init := by domain_shape

def initialAction (n : Nat) : Initial :=
  ⟨(candidate n).init, by
    obtain ⟨s,r⟩ := readyAt n
    rw [← initShape n s r]
    exact (derivedInit n s r).val.ok⟩

theorem initialTranslation {s : Check.St} (r : Ready (startCx s) (labels n)) :
    stepActOf s stateShape route.init (fun _ => none) false = .ok (initialAction n) := by
  have b : Ready (stepCx s) (labels n) := ⟨rfl,r.plain,r.book,r.tables⟩
  exact (derivedInit n s b).property.trans (congrArg Except.ok (sameAction (initShape n s b)))

#print axioms derivedInit
#print axioms initShape
#print axioms initialTranslation
run_cmd audit ``derivedInit
run_cmd audit ``initShape
run_cmd audit ``initialTranslation
end F0029.Induction.Run
