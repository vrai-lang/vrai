import LocalList
import LocalExamples

namespace B1.V1.Receiver.Nested.Lets
open Surface F0029 Strict Routes

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 80

def letAt (i : Nat) (name : String) (e : Expr) :=
  localLet ⟨name,⟨i,i+name.length⟩⟩ default default default e

def sub (a b : Expr) := Expr.mk (.binary .sub a b) default
def add (a b : Expr) := Expr.mk (.binary .add a b) default
def second (e : Expr) :=
  Expr.mk (.call (ref "second") [.mk none (num 0),.mk none e]) default

-- The first x sees 7. saved sees the new 5. The later actual sees 9
-- for x and 8 for self.x, even after staging second's first parameter.
def sequence (arg : Expr) :=
  [letAt 10 "x" (sub localX (num 2)),letAt 20 "saved" localX,
   letAt 30 "x" (num 9),letAt 40 "answer" (second (add (ref "saved") arg))]
def resultExpr := sub (ref "answer") receiverX
def expr (ss : List Stmt) := Locals.blockExpr ss resultExpr default default

def burn := add (num 9223372036854775807) (num 1)
def unused (e : Expr) := letAt 5 "unused" e :: sequence localX
def controlled :=
  letAt 3 "open" Routes.live :: unused (choose (ref "open") burn (num 0))

-- Use the frozen compiler only on the direct children, where its old
-- coverage test holds. No expression tree or target term is supplied.
def Project (e : Expr) (enabled : Bool) (src : SourceSem.Res SourceSem.Val)
    (tgt : TypedTLA.EvalRes) :=
  SourceSem.eval (2*(charge e).expanded) d.ctx (boundState enabled) e = src ∧
  ∃ t, Emitted d.cs d.ctx caller [x] e .int (charge e) (charge e).height none t ∧
    ∀ xs depth δ, t.evalIn depth δ (stage (Routes.target enabled) xs) = tgt

private theorem test {ss enabled src tgt}
    (lex : Lex.resolve 126 env false (expr ss) = some ⟨.int,refs [x] 126 (expr ss)⟩)
    (fee : measure table 240 false true (expr ss) = some (charge (expr ss)))
    (inputs : (Locals.children ss resultExpr).all (supported 125) = true)
    (value : SourceSem.eval (2*(charge (expr ss)).expanded) d.ctx (boundState enabled) (expr ss) = src)
    (expect : ∀ z, Related .int src z → z = tgt) :
    Project (expr ss) enabled src tgt := by
  obtain ⟨⟨pre,_,_,_,_,lib⟩,all⟩ := aligned
  have parts : Locals.Children d.cs d.ctx table pre 125 239 true ss resultExpr := by
    intro e mem l innerEnv prefixOK
    exact recursive prefixOK (List.all_eq_true.mp inputs e mem)
  obtain ⟨t,out⟩ := ReadAt.emit (Locals.blockStep (p := default) (sp := default) lib parts)
    rfl lex fee (all enabled) (Nat.le_refl _) (w := none) (by decide)
  refine ⟨value,t,out,?_⟩
  intro xs depth δ
  apply expect
  rw [← value]
  exact (out.uniform (all enabled)).run xs _ (Nat.le_refl _) depth δ

theorem examples :
    Project (expr (sequence localX)) false (.ok (.int 6)) (.ok (.int 6)) ∧
    Project (expr (sequence receiverX)) false (.ok (.int 5)) (.ok (.int 5)) ∧
    Project (expr (unused burn)) false .fault .err ∧
    Project (expr controlled) false (.ok (.int 6)) (.ok (.int 6)) ∧
    Project (expr controlled) true .fault .err := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    apply test (by rfl') (by rfl') (by rfl') (by rfl')
    intro z same
    cases same <;> first | rfl | rename_i v; cases v; rfl

end B1.V1.Receiver.Nested.Lets
