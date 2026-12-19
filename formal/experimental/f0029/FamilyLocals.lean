import FamilyBodies

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

abbrev Env := List (List (String × Ty × Check.Opaque))

def atEnv (s : St) (env : Env) (l : Log) : St :=
  {putLog s l with body := {s.body with scopes := env}}

def slot (sp : Span) := (0,sp.lo,sp.hi)

def uses (l : Log) (sp : Span) (r : Res) : Log :=
  {l with
    resolutions := l.resolutions.insert (slot sp) r
    clashes := if (l.resolutions.get? (slot sp)).any (· != r)
               then l.clashes.insert (none,slot sp) else l.clashes}

def saves (s : St) (l : Log) (sp : Span) (t : Ty) : Log :=
  {l with typed := l.typed.push (s.units[0]!.path,sp,t), types := l.types.insert (slot sp) t}

def Save (s : St) (env : Env) (l u : Log) (d : Nat) (e : Expr) (w : Option Ty) (t : Ty) :=
  (exprAt d e w).run (atEnv s env l) = .ok ({ty := t},atEnv s env u)

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem note {s env l} (r : Root s) (sp : Span) (v : Res) :
    (noteRes sp v).run (atEnv s env l) = .ok ((),atEnv s env (uses l sp v)) := by
  simp [noteRes,atEnv,putLog,StateT.run_bind,r.cur,r.record,r.mono,r.synthetic,uses,slot,St.afterRes]
  rfl

theorem expect_same (st : St) (e : Expr) (t : Ty) :
    (expectedV e {ty := t} (some t)).run st = .ok ({ty := t}, st) := by
  have no : needsCoerce t t = false := by rw [needsCoerce.eq_def, ite_eq_left (beq_self_eq_true t)]
  have self : compatible t t = true := by rw [compatible.eq_def, ite_eq_left (beq_self_eq_true t)]
  unfold expectedV
  dsimp only
  split <;>
    simp only [expectTy, self, no, coerce, V.negative, Bool.not_true, Bool.false_and,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, pure_bind, Option.map_none, Option.getD_none,
      Bool.and_false, ite_self]
  all_goals split <;> first | rfl | split <;> first | rfl | split <;> rfl

theorem save_inner {s env l u d e w t} (r : Root s)
    (slotFree : u.types.get? (slot e.sp) = none)
    (run : (exprBodyAt (d+1) e w).run (atEnv s env l) = .ok ({ty := t},atEnv s env u)) :
    (exprInnerAt (d+2) e w).run (atEnv s env l) =
    .ok ({ty := t},atEnv s env (saves s u e.sp t)) := by
  rw [exprInnerAt]
  dsimp only
  rw [StateT.run_bind,run,ok_bind]
  unfold slot at slotFree
  simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set, pure_bind,
    atEnv,putLog,r.cur,r.record,r.mono,r.synthetic,Bool.false_or,Bool.true_and,
    Bool.not_false,Bool.false_eq_true,↓reduceIte,Check.unit,slotFree]
  rfl

theorem save_expr {s env l u d e w t} (r : Root s)
    (slotFree : u.types.get? (slot e.sp) = none)
    (want : w = none ∨ w = some t)
    (run : (exprBodyAt (d+1) e w).run (atEnv s env l) = .ok ({ty := t},atEnv s env u)) :
    Save s env l (saves s u e.sp t) (d+3) e w t := by
  have inner := save_inner r slotFree run
  unfold Save
  rw [exprAt,StateT.run_bind,inner,ok_bind]
  rcases want with rfl | rfl
  · rfl
  · exact expect_same _ _ _

def localExpr (x : Ident) (p sp : Span) := Expr.mk (.path ⟨[x],p⟩) sp

theorem local_read {s env l t w} (r : Root s) (x : Ident) (p sp : Span) (d : Nat)
    (bound : env.findSome? (fun scope => scope.lookup x.text) = some (t,Check.Opaque.none))
    (fresh : l.types.get? (slot sp) = none) (want : w = none ∨ w = some t) :
    Save s env l (saves s (uses l p (.local_ x.text)) sp t) (d+4) (localExpr x p sp) w t := by
  apply save_expr r fresh want
  rw [exprBodyAt.eq_def]
  dsimp only [localExpr, Expr.k]
  rw [pathExprAt]
  have get : (Check.lookup x.text).run (atEnv s env l) =
      .ok (some (t,Check.Opaque.none),atEnv s env l) := by
    unfold Check.lookup
    rw [StateT.run_bind,StateT.run_get,pure_bind]
    dsimp only [atEnv]
    rw [bound]
    rfl
  simp only [StateT.run_bind, get, ok_bind, note r]
  rfl

theorem self_read {s env l w} (r : Root s) (sp : Span) (d : Nat)
    (hasSelf : s.body.hasSelf = true)
    (fresh : l.types.get? (slot sp) = none) (want : w = none ∨ w = some s.body.selfTy) :
    Save s env l (saves s l sp s.body.selfTy) (d+3) (.mk .selfValue sp) w s.body.selfTy := by
  apply save_expr r fresh want
  rw [exprBodyAt.eq_def]
  dsimp only [Expr.k]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,atEnv,putLog,hasSelf]
  rfl

run_cmd Induction.audit ``local_read
run_cmd Induction.audit ``self_read

end F0029.Family.Decl
