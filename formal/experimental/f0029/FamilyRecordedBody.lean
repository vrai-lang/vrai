import FamilyInitialTr
import FamilyForallTr

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def goalRef := header.invs.head (of_decide_eq_true (by kernel_rfl))
def goalHeader := (source methods goalRef).get (by kernel_rfl)

def quantParts :=
  (match goalHeader.2.body with
    | .mk [] (.mk (.quant .all [.mk (.mk (.path ⟨[x],_⟩) _) _ _] (.mk [] e _)) _) _ =>
      some (x,e)
    | _ => none).get (by kernel_rfl)

def goalCx (s : Check.St) := nextCx s (key goalRef) goalHeader.2.name.text
def innerCx (s : Check.St) :=
  ((goalCx s).quantVar quantParts.1.text).bind quantParts.1.text

def goalVar := goalHeader.2.name.text ++ "." ++ quantParts.1.text
def goalEnv := (Pipeline.Model.selfTy stateShape).extend goalVar .atom
theorem goalSelf : goalEnv "self" = some pairShape := by kernel_rfl
theorem goalWorker : goalEnv goalVar = some .atom := by kernel_rfl

def innerTm :=
  let w := variableAt (Φ := .empty) goalWorker
  let v := variableAt (Φ := .empty) goalSelf
  Tm.or (Tm.eq (Tm.mapIdx (Tm.fst v) w) (Tm.inl .bool (Tm.boolLit false)))
    (Tm.mem w (Tm.snd v))

def goalTm (n : Nat) := Tm.forallIn goalVar (actorSet n) innerTm

variable {s : Check.St} {xs : List Ident}

theorem innerTranslation (r : Recorded (innerCx s) (declared xs) (annotations xs)) :
    Family.Decl.Term (innerCx s) 993 quantParts.2 innerTm := by
  have field {p q d i} {x : Ident} {τ} {v : Tm .empty goalEnv τ}
      (ty : (annotations xs).ty (slot p) = some (.def_ stateId))
      (idx : stateFields.findIdx? (·.name == x.text) = some i)
      (project : Tm.field [mapShape,setShape] i (variableAt goalSelf) = .ok ⟨τ,v⟩) :
      Family.Decl.Term (innerCx s) (d+3) (.mk (.field (.mk .selfValue p) x) q) v := by
    refine field_term r ty (declFields xs) (visibleState xs) (startLayout r) idx ?_ project
    exact (self_term (Φ := .empty) (p := p) (d := d) r rfl goalSelf).expect rfl
  have bits {p} (ok : (match (annotations xs).ty (slot p) >>= Front.lay (populatedTypes xs) Front.layDepth with
      | some (.bv ..) => false | _ => true) = true) : bvAt (innerCx s) p = none := by
    apply no_bits r
    have eq : (declared xs).types = (populatedTypes xs).types ∧
        (declared xs).opaqueTys = (populatedTypes xs).opaqueTys := by
      unfold declared
      rw [Methods.frame]
      exact ⟨rfl,rfl⟩
    rw [funext (layout_eq eq.1 eq.2 Front.layDepth).1]
    exact ok
  unfold innerTm
  dsimp only
  refine or_term r ?_ ?_ ?_
  · exact Binary.mk (bits (by kernel_rfl)) (bits (by kernel_rfl))
  · refine equal_term r ?_ rfl ?_ ?_
    · exact Binary.mk (bits (by kernel_rfl)) (bits (by kernel_rfl))
    · refine index_term r ?_ ?_
      · exact field (i := 0) (by kernel_rfl) (by kernel_rfl) rfl
      · exact local_term r (by kernel_rfl) (by kernel_rfl) goalWorker
    · exact tag_term (i := 0) r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl
  · refine member_term r ?_ ?_ ?_
    · exact Binary.mk (bits (by kernel_rfl)) (bits (by kernel_rfl))
    · exact local_term r (by kernel_rfl) (by kernel_rfl) goalWorker
    · exact field (i := 1) (by kernel_rfl) (by kernel_rfl) rfl

#print axioms innerTranslation
run_cmd audit ``innerTranslation
end F0029.Induction.Run
