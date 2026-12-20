import InstanceRangeDomain

/- Build the positive generated test for a ranged map and a scalar.
Both map keys and stored values are checked at each element of the
actual domain. -/
namespace F0029.Instance.Ranges
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev Value := SOpen .empty
abbrev Pred := Open .empty .bool

def member (lo hi : Int) (b : Bool) (v : Value) : Pred := fun Γ => do
  return Tm.mem (← (← v Γ).at .int "an integer") (interval lo hi b)

variable {c : Cx} {u d : Nat}

theorem rangeOk {l k lo hi b} (a : Domain c.st l k lo hi b) (v : Value) :
    tyOk c u (d+1) (.range l k) v = .ok (some (member lo hi b v)) := by
  rw [tyOk.eq_def]
  simp only [natNested]
  apply congrArg (fun f : Pred => Except.ok (some f))
  funext Γ
  have x := term (cx := c) a.left 997 .empty Γ
  have y := term (cx := c) a.right 997 .empty Γ
  rw [show 1000 = 997 + 3 from rfl,x]
  simp only [bind,Except.bind,y]
  cases b <;> rfl

abbrev table := Ty.map .int .int

def checkMap (d : Nat) (left right : Value → Pred) (v : Value) : Pred :=
  let x := s!"type_ok.{d}"
  let vm : Open .empty table := fun Γ => do (← v Γ).at table "a map"
  let key : Value := fun _ => Tm.var x
  let value : Value := fun Γ => do return ⟨.int,Tm.mapIdx (← vm Γ) (← varAt x .int)⟩
  fun Γ => do
    return Tm.forallIn x (Tm.mapDom (← vm Γ)) (← andsO [left key,right value] (Γ.extend x .int))

theorem mapOk {a b x y i j e f k g} (left : Domain c.st a b x y e)
    (right : Domain c.st k j i f g) (v : Value) :
    tyOk c u (d+2) (.map (.range a b) (.range k j)) v =
      .ok (some (checkMap (d+1) (member x y e) (member i f g) v)) := by
  have lay (lo hi : String) : c.lay (.range lo hi) = .ok .int := by rfl
  rw [tyOk.eq_def]
  simp only [natNested,lay,bind,Except.bind,rangeOk (c := c) left,rangeOk (c := c) right]
  rfl

def checkFields (first second : Value → Pred) (v : Value) : Pred :=
  let ts := [table,Ty.int]
  andsO [first (fieldS ts 0 v),second (fieldS ts 1 v)]

theorem recordOk {a b lo hi excl x y m n incl i name fs}
    (left : Domain c.st a b lo hi excl) (right : Domain c.st x y m n incl)
    (visible : c.st.opaqueTys.contains i = false)
    (decl : c.st.types[i]? = some ⟨name,.struct fs⟩)
    (unit : c.st.typeUnits[i]? = some u)
    (fields : fs.map Check.Field.ty = [.map (.range a b) (.range x y),.range x y])
    (v : Value) :
    tyOk c u (d+3) (.def_ i) v =
      .ok (some (checkFields (checkMap (d+1) (member lo hi excl) (member m n incl))
        (member m n incl) v)) := by
  have first : c.lay (.map (.range a b) (.range x y)) = .ok table := by rfl
  have second : c.lay (.range x y) = .ok .int := by rfl
  rw [tyOk.eq_def]
  simp only [natNested,visible,decl,unit,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
    fields,List.mapM_cons,List.mapM_nil,first,second,List.zipIdx_cons,List.zipIdx_nil,
    mapOk (c := c) left right,rangeOk (c := c) right,Bind.bind,Except.bind,pure,Except.pure]
  rfl

#print axioms recordOk
run_cmd Induction.audit ``recordOk
#print axioms mapOk
run_cmd Induction.audit ``mapOk
end F0029.Instance.Ranges
