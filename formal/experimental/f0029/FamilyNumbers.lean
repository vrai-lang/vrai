import FamilyLiteral
import FamilyCompare

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check

set_option maxHeartbeats 650000

namespace Replay

def literalInt {s k env d} (r : Root s) (n : Int) (p : Span) (lo hi : String) :
    Evidence k (Returns s env (exprInnerAt (d+2) (boundLit n p) (some (.range lo hi)))
      {ty := .int,lit := some n}) :=
  inner r (Evidence.pure fun l => int_body (atEnv s env l) n p d _ rfl)

def endpoints : Ty → String × String
  | .range l h => (l,h)
  | _ => ("","")

def interval (t : Ty) := Ty.range (endpoints t).1 (endpoints t).2

def assignInt {s k env d fs n p} {ds : List Check.Field} {seen : List String} {x : Ident}
    (r : Root s)
    (found : (ds.find? (·.name == x.text)).isSome = true)
    (range : let t := ((ds.find? (·.name == x.text)).get found).ty
             t = interval t)
    (fresh : seen.contains x.text = false)
    (tail : Evidence k (Writes s env (d+3) ds fs (x.text :: seen))) :
    Evidence k (Writes s env (d+3) ds ((x,some (.mk (.int n) p))::fs) seen) := by
  refine field (out := {ty := .int,lit := some n}) _ (Option.some_get found).symm fresh ?_ tail
  dsimp only at range
  rw [range]
  unfold interval
  generalize endpoints _ = z
  refine (literalInt (env := env) (d := d) r n p z.1 z.2).map ?_
  intro l u h
  unfold Returns at *
  change (exprAt _ (boundLit n p) _).run _ = _
  rw [exprAt,StateT.run_bind,h,ok_bind]
  unfold expectedV
  dsimp only [Expr.k,boundLit,Expr.sp]
  simp only [expectTy,show ∀ l h, compatible .int (.range l h) = true from fun _ _ => rfl,
    ↓reduceIte,pure_bind,atEnv,putLog,r.record,r.mono,r.synthetic]
  rfl

def equalInt {s k env d a sp w n p} (r : Root s) (free : direct a = true)
    (lo hi : String) (lhs : Eval s k env (d+3) a none (.range lo hi)) :
    Raw s k env (d+6) (.mk (.binary .eq a (.mk (.int n) p)) sp) w .bool :=
  lhs.pair (literalInt r n p lo hi) fun l u v x y => by
    have pair : (pairAt (d+4) a (boundLit n p)).run (atEnv s env l) =
        .ok (({ty := .range lo hi},{ty := .int,lit := some n}),atEnv s env v) := by
      obtain ⟨no,ctx⟩ := unhinted free (atEnv s env l)
      rw [pairAt.eq_def]
      dsimp only
      rw [no]
      have rhs : (needsContext (boundLit n p)).run (atEnv s env l) = .ok (false,atEnv s env l) := rfl
      simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
      rw [StateT.run_bind,rhs,ok_bind,StateT.run_bind,ctx,ok_bind,StateT.run_bind,rhs,ok_bind]
      simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
      rw [StateT.run_bind,x,ok_bind]
      dsimp only
      rw [pairRhsAt]
      dsimp only
      rw [StateT.run_bind,siblingTy.eq_def,y,ok_bind]
      simp [pairCheckedV,expectTy,siblingTy.eq_def,show compatible .int (.range lo hi) = true by rfl,
        show needsCoerce .int (.range lo hi) = false by rfl,
        show needsCoerce (.range lo hi) .int = false by rfl]
      rfl
    unfold boundLit at pair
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

run_cmd Induction.audit ``assignInt
run_cmd Induction.audit ``equalInt

end Replay

end F0029.Family.Decl
