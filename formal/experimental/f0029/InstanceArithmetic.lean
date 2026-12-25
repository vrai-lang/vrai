import InstanceIntFields
import FamilyCompare
import FamilyReads

/- Replay the production scheduling and contextual right operand. These
rules establish body checking, without evaluating arithmetic in Lean. -/
namespace F0029.Instance.Numeric
open _root_.Surface _root_.Surface.Check Family.Decl Family.Decl.Replay
set_option maxHeartbeats 1000000
set_option Elab.async false

private theorem intPair {l u v : St} {a b : Expr} {d : Nat} {lit : Option Int}
    (free : direct a = true) (rhs : (needsContext b).run l = .ok (false,l))
    (left : (exprAt (d+3) a none).run l = .ok ({ty := .int},u))
    (right : (exprInnerAt (d+2) b (some .int)).run u = .ok ({ty := .int,lit := lit},v)) :
    (pairAt (d+4) a b).run l = .ok (({ty := .int},{ty := .int,lit := lit}),v) := by
  obtain ⟨no,ctx⟩ := unhinted free l
  rw [pairAt.eq_def]
  dsimp only
  rw [no]
  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rw [StateT.run_bind,rhs,ok_bind,StateT.run_bind,ctx,ok_bind,StateT.run_bind,rhs,ok_bind]
  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rw [StateT.run_bind,left,ok_bind]
  dsimp only
  rw [pairRhsAt]
  dsimp only
  rw [StateT.run_bind,siblingTy.eq_def,right,ok_bind]
  simp [pairCheckedV,expectTy,siblingTy.eq_def,show compatible .int .int = true by rfl,
    show needsCoerce .int .int = false by rfl]
  rfl

def increment {s k env d a n p sp w} (root : Root s) (free : direct a = true)
    (lhs : Eval s k env (d+3) a none .int) :
    Raw s k env (d+6) (.mk (.binary .add a (.mk (.int n) p)) sp) w .int :=
  lhs.pair (numeral (d := d) root n p) fun _ _ _ x y => by
    have pair := intPair free (by rfl) x y
    unfold boundLit at pair
    unfold Returns
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k,Expr.sp]
    rw [binaryAt.eq_def]
    dsimp only
    rw [ite_eq_right (by
      unfold direct at free
      split at free <;> first | exact (by decide : ¬ false = true) | contradiction),
      defaultBinaryAt.eq_def]
    dsimp only
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rw [StateT.run_bind,pair,ok_bind]
    dsimp only
    rw [binaryValuesAt.eq_def]
    rfl

def length {s : St} {k env d a b e sp w} {m : Ident}
    (static : s.staticOnly = false) (name : m.text = "len")
    (base : Eval s k env (d+1) e none (.map a b)) :
    Raw s k env (d+2) (.mk (.method e m []) sp) w .int :=
  base.map fun _ u recv => by
    unfold Returns at *
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k,Expr.sp]
    rw [methodExprAt.eq_def]
    dsimp only
    rw [StateT.run_bind,recv,ok_bind]
    dsimp only
    have no : (defKey?At (d+1) (.map a b)).run (atEnv s env u) =
        .ok (none,atEnv s env u) := by rw [defKey?At.eq_def]; rfl
    rw [StateT.run_bind,no,ok_bind]
    dsimp only
    simp only [isBv,isInt,Bool.false_or,Bool.false_eq_true,↓reduceIte]
    rw [StateT.run_bind,StateT.run_get,pure_bind,
      show (atEnv s env u).staticOnly = false from static,ite_eq_right (by decide : ¬ false = true),name]
    dsimp only
    erw [StateT.run_bind,callArgsAt.eq_def]
    rfl

def equalsMethod {s k env d a e m p sp w} (root : Root s) (free : direct a = true)
    (lhs : Eval s k env (d+3) a none .int)
    (rhs : Raw s k env d (.mk (.method e m []) p) (some .int) .int) :
    Raw s k env (d+6) (.mk (.binary .eq a (.mk (.method e m []) p)) sp) w .bool :=
  lhs.pair (inner root rhs) fun _ _ _ x y => by
    have pair := intPair free (by rfl) x y
    unfold Returns
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k,Expr.sp]
    rw [binaryAt.eq_def]
    dsimp only
    rw [defaultBinaryAt.eq_def]
    dsimp only
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rw [StateT.run_bind,pair,ok_bind]
    dsimp only
    rw [binaryValuesAt.eq_def]
    rfl

def implies {s k env d a b sp w}
    (lhs : Eval s k env d a (some .bool) .bool) (rhs : Eval s k env d b (some .bool) .bool) :
    Raw s k env (d+1) (.mk (.binary .implies a b) sp) w .bool :=
  lhs.pair rhs fun _ _ _ x y => by
    unfold Returns at *
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k,Expr.sp]
    rw [binaryAt.eq_def]
    dsimp only
    rw [StateT.run_bind,x,ok_bind,StateT.run_bind,y]
    rfl

run_cmd Induction.audit ``increment
run_cmd Induction.audit ``length
run_cmd Induction.audit ``equalsMethod
run_cmd Induction.audit ``implies
end F0029.Instance.Numeric
