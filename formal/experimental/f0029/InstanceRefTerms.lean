import InstanceRefCompare
import InstanceCollectionMaps
import InstanceCollectionValues

/- Re-enter a recorded declaration through trPath, including its value
unit, layout, destination type and cycle check. Resolution and spelling
are deliberately independent inputs for the corruption control. -/
namespace F0029.Instance.Ref
open _root_.Surface Pipeline.Surface.Tr
open Family.Decl (slot)
open Schedule (Notes names types)
open Collection (Built Code View)
set_option maxHeartbeats 1300000
set_option Elab.async false

structure Reads (s : Check.St) (d : Nat) (x : Use) (t : Ty) where
  code : Code t
  run : ∀ {cx : Cx}, cx.st = s → cx.unit = 0 → cx.consts = [] → ∀ f Φ Γ,
    tr (f+d) Φ Γ cx x.expr = .ok ⟨t,code Φ Γ⟩
  ordinary : ∀ {cx : Cx}, cx.st = s → cx.unit = 0 → bvAt cx x.pos = none

variable {s : Check.St} {ws : Notes} {x : Use} {d : Nat} {key : String}

def read {id : Nat} {decl : Check.ConstDef} {e : SExpr} (a : View s ws)
    (resolved : (names ws).lookup (slot x.path) = some (.const key))
    (declared : s.consts.get? key = some decl) (value : decl.value = some e)
    (unit : decl.valueUnit = 0)
    (type : (types ws).lookup (slot x.path) = some (.map (.def_ id) .int))
    (layout : Collection.layout s ws x.path = some (.map .atom .int))
    (outer : Collection.layout s ws x.pos = some (.map .atom .int))
    (b : Built s d e (.map .atom .int)) :
    Reads s (d+3) x (.map .atom .int) where
  code := b.code
  ordinary := by
    intro cx same root
    rw [bvAt,root,(a.reads same x.pos).1,same]
    change ((types ws).lookup (slot x.pos) >>= Pipeline.Surface.Front.lay s
      Pipeline.Surface.Front.layDepth) = some (.map .atom .int) at outer
    rw [outer]
  run := by
    intro cx same root free f Φ Γ
    have res : cx.res x.path = .ok (.const key) := by
      rw [Cx.res,root,(a.reads same x.path).2.1,resolved]; rfl
    have hit : cx.st.consts.get? key = some decl := by rw [same,declared]
    have ty : cx.checkTy x.path = .ok (.map (.def_ id) .int) := by
      rw [Cx.checkTy,root,(a.reads same x.path).1,type]; rfl
    let own := {cx with unit := decl.valueUnit, locals := [], self := none, consts := key :: cx.consts}
    have dest : trDest (f+d+1) Φ Γ own (.map (.def_ id) .int) (.map .atom .int) e =
        .ok (b.code Φ Γ) := by
      have plain : own.wantAtRec own.unit e.sp = none := by
        rw [show own.unit = 0 from unit,(a.reads (cx := own) same _).2.2]
      rw [trDest,plain]
      exact b.run (cx := own) same unit f Φ Γ
    have path : trPath (f+d+2) Φ Γ cx x.path = .ok ⟨.map .atom .int,b.code Φ Γ⟩ := by
      rw [trPath,res]
      unfold own at dest
      rw [free] at dest
      simp only [Bind.bind,Except.bind,hit,value,free,List.contains_nil,Bool.false_eq_true,
        ↓reduceIte,a.typed same root layout,ty,dest]
      rfl
    have plain : cx.wantAtRec cx.unit x.pos = none := by rw [root,(a.reads same _).2.2]
    simp only [← Nat.add_assoc,Use.expr,Family.Decl.localExpr,tr,plain,path]

run_cmd Induction.audit ``read
end F0029.Instance.Ref
