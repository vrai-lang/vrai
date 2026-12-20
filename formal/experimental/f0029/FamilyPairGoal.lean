import FamilyGoal
import FamilyAllBinders

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def goalParts :=
  (match goalHeader.2.body with
    | .mk [] (.mk (.quant .all [.mk (.mk (.path ⟨[x],_⟩) _) _ _,
        .mk (.mk (.path ⟨[y],_⟩) _) _ _] (.mk [] e _)) _) _ =>
      some (x,y,e)
    | _ => none).get (by kernel_rfl)

def leftVar := goalHeader.2.name.text ++ "." ++ goalParts.1.text
def rightVar := goalHeader.2.name.text ++ "." ++ goalParts.2.1.text
def firstCx (s : Check.St) :=
  ((goalCx s).quantVar goalParts.1.text).bind goalParts.1.text
def secondCx (s : Check.St) :=
  ((firstCx s).quantVar goalParts.2.1.text).bind goalParts.2.1.text

def goalEnv := ((Pipeline.Model.selfTy stateShape).extend leftVar .atom).extend rightVar .atom
theorem goalLeft : goalEnv leftVar = some .atom := by kernel_rfl
theorem goalRight : goalEnv rightVar = some .atom := by kernel_rfl

def pairGoal (row : Tm .empty goalEnv .bool) (n : Nat) := Tm.forallIn leftVar (actorSet n)
  (Tm.forallIn rightVar (actorSet n) row)

abbrev PairReady (cx : Cx) (xs : List Ident) :=
  Recorded cx (declared xs) (annotations xs)

theorem atPair {s : Check.St} {n : Nat} {row : Tm .empty goalEnv .bool}
    (r : PairReady (goalCx s) (labels n))
    (body : PairReady (secondCx s) (labels n) →
      Family.Decl.Term (secondCx s) 992 goalParts.2.2 row) :
    statePred s stateShape goalRef.expr = .ok (pairGoal row n) := by
  have hit := findGoal (s := s) r.tables r.book
  rw [pred_enter goalHeader.2 hit r.tables.effects (by kernel_rfl) (by kernel_rfl) rfl]
  refine bool_block ?_
  unfold pairGoal
  refine all_entry r ?_
  refine all_cons r (declared_atoms _) (by simp [labels]) (by kernel_rfl) ?_
  have r' : PairReady (firstCx s) (labels n) := ⟨rfl,r.plain,r.book,r.tables⟩
  refine all_cons r' (declared_atoms _) (by simp [labels]) (by kernel_rfl) ?_
  exact all_done (body ⟨rfl,r.plain,r.book,r.tables⟩)

#print axioms atPair
run_cmd audit ``atPair
end F0029.Induction.Run
