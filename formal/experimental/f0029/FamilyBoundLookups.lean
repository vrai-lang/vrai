import FamilyMapField
import FamilyIntTr

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def endpoint (i : Nat) : Span :=
  let x := boundSites[i]?.getD (0,0,0)
  ⟨x.2.1,x.2.2⟩

def BoundEntries (s : Check.St) :=
  s.boundExprs.get? "0" = some (boundLit 0 (endpoint 0),0,false) ∧
  s.boundExprs.get? "1" = some (boundLit 1 (endpoint 1),0,false)

theorem keepBounds (s : Check.St) (l : Log) (h : Frame.Header) (i : Nat) :
    (completed s l i h).boundExprs = s.boundExprs := by
  have keep (rs : List Frame.Ref) (s : Check.St) :
      (rs.foldl recordRef s).boundExprs = s.boundExprs := by
    induction rs generalizing s with
    | nil => rfl
    | cons p ps ih => exact ih (recordRef s p)
  exact keep h.invs (after i (putLog s l) h.init h.next)

theorem boundEntries (xs : List Ident) (last : Log) :
    BoundEntries (resultAt xs last) := by
  unfold BoundEntries resultAt
  rw [show (clearEffects _).boundExprs = (declared xs).boundExprs from
      keepBounds (declared xs) last header stateId]
  unfold declared
  rw [Methods.frame]
  let a := boundLit 0 (endpoint 0)
  let b := boundLit 1 (endpoint 1)
  let m : Std.HashMap String (SExpr × Nat × Bool) := {}
  let t := if m.contains "0" then m else m.insert "0" (a,0,false)
  have eq : (populatedTypes xs).boundExprs =
      if t.contains "1" then t else t.insert "1" (b,0,false) := by kernel_rfl
  change (populatedTypes xs).boundExprs.get? _ = _ ∧ (populatedTypes xs).boundExprs.get? _ = _
  rw [eq]
  simp [t,m,a,b,Std.HashMap.getElem_insert]

theorem checkedBounds (n : Nat) (pos : 0 < n) :
    ∃ last, Routed n last ∧ BoundEntries (resultAt (labels n) last) := by
  obtain ⟨last,run,_⟩ := annotated n pos
  exact ⟨last,run,boundEntries _ _⟩

theorem translatedBounds {s xs} (r : Recorded (rangeCx s) (declared xs) (annotations xs))
    (look : BoundEntries s) (Γ : TypedTLA.TyEnv) :
    trBound 1000 .empty Γ (rangeCx s) "0" = .ok (Tm.intLit 0,false) ∧
    trBound 1000 .empty Γ (rangeCx s) "1" = .ok (Tm.intLit 1,false) := by
  refine ⟨literal_bound r look.1 ?_,literal_bound r look.2 ?_⟩
  all_goals exact noBits r (by kernel_rfl)

#print axioms translatedBounds
run_cmd audit ``translatedBounds
#print axioms checkedBounds
run_cmd audit ``checkedBounds
end F0029.Induction.Run
