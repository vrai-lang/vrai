import FamilyTranslated
import FamilyInitialPair

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def extraStart := (startField 1).get (by kernel_rfl)
def mapTm (n : Nat) : Tm .empty (fun _ => none) mapShape :=
  Tm.mapOf startVar (actorSet n) (Tm.inl .bool (Tm.boolLit false))

def initialTm (n : Nat) := Tm.pair (mapTm n) initialColumn
def initialAction (n : Nat) := Ta.ret ((initialTm n).cast pairLayout)

variable {s : Check.St} {n : Nat}

theorem initialMapTr (r : Recorded (startCx s) (declared (labels n)) (annotations (labels n))) :
    Family.Decl.Term (startCx s) 994 startMap.2 (mapTm n) := by
  have bound : Recorded ((startCx s).bind startBinder.text)
      (declared (labels n)) (annotations (labels n)) := ⟨r.unit,r.plain,r.book,r.tables⟩
  unfold mapTm
  refine map_term r (by kernel_rfl) (mapLayout _) (declared_atoms _) (by simp [labels])
    (by kernel_rfl) (by kernel_rfl) ?_
  refine Term.expect rfl ?_
  exact tag_term (i := 0) bound (by kernel_rfl) (declTags _) (by kernel_rfl) rfl

theorem startLayout {xs : List Ident} {cx : Cx}
    (r : Recorded cx (declared xs) (annotations xs)) :
    stateFields.mapM (fun fd => cx.lay fd.ty) = .ok [mapShape,extraShape] :=
  two_fields (j := firstSlot.name) (k := secondSlot.name) (u := cMap) (v := extraType)
    r (by kernel_rfl) (mapLayout _) (extraLayout _)

theorem initialTranslation
    (r : Recorded (startCx s) (declared (labels n)) (annotations (labels n))) :
    stepActOf s stateShape route.init (fun _ => none) false = .ok (initialAction n) := by
  unfold initialAction initialTm
  refine init_return initHeader.2 pairLayout rfl ?_
  refine initial_pair (f := firstSlot) (g := secondSlot) (i := startMap.1) (j := extraStart.1)
    (l := startMap.2) (b := extraStart.2) r (by kernel_rfl) ((layoutAt _).trans (congrArg some pairLayout.symm))
    (declFields _) (startLayout r) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) ?_ ?_
  · exact destination r (by kernel_rfl) (by kernel_rfl) rfl (initialMapTr r)
  · refine destination r (by kernel_rfl) (by kernel_rfl) rfl ?_
    first
    | exact empty_term r (by kernel_rfl) (extraLayout _)
    | exact int_term r (noBits r (by kernel_rfl))

theorem startTranslated (n : Nat) (pos : 0 < n) :
    ∃ last, Routed n last ∧
      stepActOf (resultAt (labels n) last) stateShape route.init (fun _ => none) false =
        .ok (initialAction n) := by
  obtain ⟨last,run,book⟩ := annotated n pos
  exact ⟨last,run,initialTranslation ⟨rfl,ordinaryAt _ _,book,tablesFor _ _⟩⟩

#print axioms initialMapTr
run_cmd audit ``initialMapTr
#print axioms startTranslated
run_cmd audit ``startTranslated
end F0029.Induction.Run
