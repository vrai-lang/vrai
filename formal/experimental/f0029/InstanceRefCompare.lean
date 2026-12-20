import InstanceRefPaths

namespace F0029.Instance.Ref
open _root_.Surface _root_.Surface.Check Family.Decl
open Family.Decl.Replay (ok_bind)
open Schedule (Notes types)
set_option maxHeartbeats 1800000
set_option Elab.async false

structure Test where
  left : Use
  right : Use
  op : BinaryOp
  pos : Span
  block : Span

def Test.tail (a : Test) := Expr.mk (.binary a.op a.left.expr a.right.expr) a.pos
def Test.syntaxTree (a : Test) := Block.mk [] a.tail a.block
def Test.before (a : Test) (t : Ty) (ws : Notes) := a.left.write t :: ws
def Test.operands (a : Test) (t : Ty) (ws : Notes) := a.right.write t :: a.before t ws
def Test.after (a : Test) (t : Ty) (ws : Notes) : Notes :=
  ⟨a.pos,.bool,none⟩ :: a.operands t ws

structure Ready (s : St) (env : Env) (ws : Notes) (a : Test) (t : Ty) : Prop where
  left : Bound s env a.left t
  right : Bound s env a.right t
  eq : a.op = .eq ∨ a.op = .ne
  same : siblingTy t = t
  lhs : (types ws).lookup (slot a.left.pos) = none
  rhs : (types (a.before t ws)).lookup (slot a.right.pos) = none
  outer : (types (a.operands t ws)).lookup (slot a.pos) = none

variable {s : St} {env : Env} {ws : Notes} {a : Test} {t : Ty}

-- pairAt re-enters the right operand through pairRhsAt and exprInnerAt.
theorem Ready.pair (h : Ready s env ws a t) (r : Root s) (empty : s.tyAt = {}) (d : Nat) :
    (pairAt (d+6) a.left.expr a.right.expr).run (atEnv s env (Schedule.record s ws)) =
      .ok (({ty := t},{ty := t}),atEnv s env (Schedule.record s (a.operands t ws))) := by
  have first := save_expr (e := a.left.expr) (t := t) (d := d+2)
    (u := uses (Schedule.record s ws) a.left.path (.const a.left.name.text))
    r ((Schedule.recordedTypes empty ws _).trans h.lhs) (.inl rfl)
    (h.left.body r (Schedule.record s ws) d none)
  have second := save_inner (e := a.right.expr) (t := t) (d := d+2)
    (u := uses (Schedule.record s (a.before t ws)) a.right.path (.const a.right.name.text))
    r ((Schedule.recordedTypes empty (a.before t ws) _).trans h.rhs)
    (h.right.body r (Schedule.record s (a.before t ws)) d (some (siblingTy t)))
  unfold Save at first
  rw [pairAt.eq_def]
  dsimp only
  rw [show untypedLiteral a.left.expr = false by rfl]
  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rw [StateT.run_bind,h.right.direct r,ok_bind,StateT.run_bind,h.left.direct r,ok_bind,
    StateT.run_bind,h.right.direct r,ok_bind]
  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rw [StateT.run_bind,first,ok_bind]
  dsimp only
  rw [pairRhsAt]
  dsimp only
  erw [StateT.run_bind,second,ok_bind]
  have compat : compatible t t = true := by rw [compatible.eq_def,ite_eq_left (beq_self_eq_true _)]
  have no : needsCoerce t t = false := by rw [needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
  simp [pairCheckedV,expectTy,h.same,compat,no]
  rfl

theorem Ready.test {k v} (h : Ready s env ws a (.map k v)) (r : Root s)
    (empty : s.tyAt = {}) (d : Nat) :
    Save s env (Schedule.record s ws) (Schedule.record s (a.after (.map k v) ws))
      (d+11) a.tail (some .bool) .bool := by
  refine save_expr (d := d+8) (u := Schedule.record s (a.operands (.map k v) ws))
    r ((Schedule.recordedTypes empty _ _).trans h.outer) (.inr rfl) ?_
  rw [exprBodyAt.eq_def]
  dsimp only [Test.tail,Expr.k,Expr.sp]
  rcases h.eq with op | op <;> (
    rw [op,binaryAt.eq_def]
    dsimp only
    rw [defaultBinaryAt.eq_def]
    dsimp only
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rw [StateT.run_bind,h.pair r empty d,ok_bind]
    dsimp only
    rw [binaryValuesAt.eq_def]
    rfl)

run_cmd Induction.audit ``Ready.test
end F0029.Instance.Ref
