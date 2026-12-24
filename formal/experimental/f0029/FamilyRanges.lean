import FamilyPredicateEntry

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The production range pass produces no additional test on this type,
independently of the open expression used for the field. -/
def NoRange (cx : Cx) (u d : Nat) (c : Check.Ty) : Prop :=
  ∀ v : SOpen .empty, tyOk cx u d c v = .ok none

variable {cx : Cx} {u d i : Nat} {name : String}

theorem atom_range {xs}
    (visible : cx.st.opaqueTys.contains i = false)
    (decl : cx.st.types[i]? = some ⟨name,.atoms xs⟩) :
    NoRange cx u (d+1) (.def_ i) := by
  intro v
  rw [tyOk.eq_def]
  simp only [natNested,visible,decl,Bool.false_eq_true,↓reduceIte]
  rfl

theorem tags_range {cs}
    (visible : cx.st.opaqueTys.contains i = false)
    (decl : cx.st.types[i]? = some ⟨name,.variant cs⟩)
    (shape : ∃ a b, cs = [a,b] ∧ a.fields = [] ∧ b.fields = []) :
    NoRange cx u (d+1) (.def_ i) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := shape
  intro v
  rw [tyOk.eq_def]
  simp only [natNested,visible,decl,Bool.false_eq_true,↓reduceIte,Cx.payloadTys,Cx.ctors,
    List.map_cons,List.map_nil,ha,hb,List.mapM_cons,List.mapM_nil]
  rfl

theorem set_range {τ}
    (layout : cx.lay (.def_ i) = .ok τ)
    (atom : NoRange cx u d (.def_ i)) :
    NoRange cx u (d+1) (.set (.def_ i)) := by
  intro v
  rw [tyOk.eq_def]
  unfold NoRange at atom
  simp only [natNested,layout,Bind.bind,Except.bind,atom]
  rfl

theorem map_range {j τ σ}
    (key : cx.lay (.def_ i) = .ok τ) (tag : cx.lay (.def_ j) = .ok σ)
    (dom : NoRange cx u d (.def_ i)) (ran : NoRange cx u d (.def_ j)) :
    NoRange cx u (d+1) (.map (.def_ i) (.def_ j)) := by
  intro v
  rw [tyOk.eq_def]
  unfold NoRange at dom ran
  simp only [natNested,key,tag,Bind.bind,Except.bind,dom,ran]
  rfl

theorem record_right {fs a b x y}
    (visible : cx.st.opaqueTys.contains i = false)
    (decl : cx.st.types[i]? = some ⟨name,.struct fs⟩)
    (unit : cx.st.typeUnits[i]? = some u)
    (fields : fs.map (·.ty) = [a,b])
    (first : cx.lay a = .ok x) (second : cx.lay b = .ok y)
    (left : NoRange cx u d a) (v : SOpen .empty) :
    tyOk cx u (d+1) (.def_ i) v = tyOk cx u d b (fieldS [x,y] 1 v) := by
  rw [tyOk.eq_def]
  unfold NoRange at left
  simp only [natNested,visible,decl,unit,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    fields,List.mapM_cons,List.mapM_nil,first,second,List.zipIdx_cons,List.zipIdx_nil,
    left,Bind.bind,Except.bind,pure,Except.pure]
  cases tyOk cx u d b (fieldS [x,y] 1 v) with
  | error e => rfl
  | ok p => cases p <;> rfl

run_cmd Induction.audit ``atom_range
run_cmd Induction.audit ``tags_range
run_cmd Induction.audit ``map_range
run_cmd Induction.audit ``set_range
run_cmd Induction.audit ``record_right
end F0029.Family.Decl
