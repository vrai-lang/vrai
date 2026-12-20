import FamilyRoute

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem recorded {a : Summary} {l u} (h : Tracks a l u) (yes : a.isSome = true) :
    notes u = a.getD (fun x => x) (notes l) := by
  cases a with
  | none => contradiction
  | some f => exact h f rfl

def recordedAt (xs : List Ident) : Notes :=
  (program xs).summary.getD (fun a => a) ⟨seedTypes,fun _ => none,fun _ => none⟩

theorem annotationsAt (xs : List Ident) (last : Log)
    (tracking : Tracks (program xs).summary (capture (declared xs)) last) :
    notes last = recordedAt xs := by
  have clean : notes (capture (declared xs)) = ⟨seedTypes,fun _ => none,fun _ => none⟩ := by
    have ty : (declared xs).tyAt.get? = seedTypes := funext (priorTypes xs)
    have rest : (declared xs).resAt = {} ∧ (declared xs).patTy = {} := by
      unfold declared
      rw [Methods.frame,(typedAt _).frame]
      exact ⟨rfl,rfl⟩
    simp [notes,capture,ty,rest.1,rest.2,funext_iff]
  have eq := recorded tracking (by kernel_rfl)
  rw [clean] at eq
  exact eq

def annotations (xs : List Ident) :=
  (refs header).foldl refer (recordedAt xs)

theorem ordinaryAt (xs : List Ident) (last : Log) : Ordinary (resultAt xs last) := by
  apply Ordinary.lower
  unfold declared
  rw [Methods.frame,(typedAt _).frame]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem annotated (n : Nat) (pos : 0 < n) :
    ∃ last, Routed n last ∧
      entriesAt (resultAt (labels n) last) = annotations (labels n) := by
  obtain ⟨last,run,book⟩ := routed n pos
  refine ⟨last,run,?_⟩
  have eq := annotationsAt _ _ book
  exact (lowered_notes (declared (labels n)) last header stateId).trans
    (congrArg ((refs header).foldl refer) eq)

#print axioms annotated
run_cmd audit ``annotated

end F0029.Induction.Run
