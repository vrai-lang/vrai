import InstanceRefTerms
import Pipeline.Surface.Tr.Model

namespace F0029.Instance.Ref
open _root_.Surface Pipeline.Surface.Tr
open Family.Decl (slot)
open Collection (View Code)
open Schedule (Notes)
set_option maxHeartbeats 180000
set_option Elab.async false

abbrev MapCode := Code (.map .atom .int)
def compareMaps (op : BinaryOp) (l r : MapCode) : Code .bool := fun Φ Γ =>
  let b := Tm.eq (l Φ Γ) (r Φ Γ)
  if op == .eq then b else Tm.not b

variable {s : Check.St} {ws : Notes} {a : Test} {d : Nat} {cx : Cx}

theorem blockRun (view : View s ws)
    (op : a.op = .eq ∨ a.op = .ne)
    (l : Reads s d a.left (.map .atom .int)) (r : Reads s d a.right (.map .atom .int))
    (same : cx.st = s) (root : cx.unit = 0) (free : cx.consts = []) (f Φ Γ) :
    trBlockAt (f+d+5) Φ Γ cx .bool [] a.tail = .ok (compareMaps a.op l.code r.code Φ Γ) := by
  have rhs : trAt (f+d+1) Φ Γ cx (.map .atom .int) a.right.expr = .ok (r.code Φ Γ) := by
    rw [trAt]
    simp only [r.run same root free,Bind.bind,Except.bind,STm.at,Tm.at?,Tm.cast]
    simp
    rfl
    all_goals simp
  have lhs := l.run same root free (f+1) Φ Γ
  rw [Nat.add_right_comm f 1 d] at lhs
  have plainL : bvAt cx a.left.expr.sp = none := l.ordinary same root
  have plainR : bvAt cx a.right.expr.sp = none := r.ordinary same root
  have run : trBinary (f+d+2) Φ Γ cx a.op a.left.expr a.right.expr =
      .ok ⟨.bool,compareMaps a.op l.code r.code Φ Γ⟩ := by
    rcases op with eq | eq <;> (
      rw [eq,trBinary,plainL,plainR]
      simp only [Bind.bind,Except.bind,lhs,rhs]
      rfl)
  have plain : cx.wantAtRec cx.unit a.pos = none := by rw [root,(view.reads same _).2.2]
  rw [trBlockAt,trBlock]
  simp only [Test.tail,tr,plain,run,Bind.bind,Except.bind]
  rfl

def answer (st : Check.St) (p : Frame.Assumption) :=
  (Pipeline.Surface.Tr.assumption st p.expr).map (fun t => Collection.eval t.e)

theorem selected {p : Frame.Assumption} {fn : FnItem}
    (unmarked : s.resAt.get? (slot p.pathSpan) = none)
    (found : s.fnDefs.get? p.id.text = some (fn,0)) :
    refFn s p.expr = .ok (fn,0,p.id.text) := by
  unfold slot at unmarked
  rw [Std.HashMap.get?_eq_getElem?] at unmarked found
  simp [refFn,Frame.Assumption.expr,refPath,pathKey,unmarked,Bind.bind,Except.bind,
    Pure.pure,Except.pure,found]

theorem run {p : Frame.Assumption} {fn : FnItem} (view : View s ws)
    (pick : refFn s p.expr = .ok (fn,0,p.id.text))
    (closed : fn.selfParam = none) (noArgs : fn.params = [])
    (body : fn.body = a.syntaxTree) (op : a.op = .eq ∨ a.op = .ne)
    (l : Reads s 19 a.left (.map .atom .int)) (r : Reads s 19 a.right (.map .atom .int)) :
    Pipeline.Surface.Tr.assumption s p.expr =
      .ok (compareMaps a.op l.code r.code .empty (fun _ => none)) := by
  let context : Cx := { st := s, unit := 0, key := p.id.text, fn := fn.name.text,
                        stack := [fn.name.text] }
  -- 976 plus 19 for the operand and five for the wrappers gives the production fuel of 1000.
  have step := blockRun view op l r (cx := context) rfl rfl rfl 976 .empty (fun _ => none)
  simp only [Pipeline.Surface.Tr.assumption,pick,Bind.bind,Except.bind,
    closed,noArgs,body,Test.syntaxTree,Option.isSome_none,List.isEmpty_nil,Bool.not_true,
    Bool.false_or,Bool.false_eq_true,↓reduceIte]
  exact step

run_cmd Induction.audit ``selected
run_cmd Induction.audit ``run
end F0029.Instance.Ref
