import FamilyLiteral

/- One-field variant values. Shorthand fields use a path read, without a
separate expression site. Explicit values follow the expression checker. -/

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

namespace Replay

def argument (d : Nat) (x : Ident) (v : Option Expr) (t : Ty) : Check.M V := do
  match v with
  | some e => exprAt d e (some t)
  | none =>
    let pv ← pathExprAt d ⟨[x], x.span⟩ (some t)
    expectTy pv.ty t x.span
    return coerce pv t

def shorthand {s k d t} {env : Env} {x : Ident} (r : Root s)
    (bound : env.findSome? (fun scope => scope.lookup x.text) = some (t,Check.Opaque.none)) :
    Evidence k (Returns s env (argument (d+1) x none t) {ty := t}) where
  sites := []
  calls := []
  summary := some (fun a => a.use x.span (.local_ x.text))
  run := by
    intro l _ _
    refine ⟨uses l x.span (.local_ x.text),?_,notes_use l _ _,fun _ _ => rfl,fun _ => by simp [uses]⟩
    have hit : (Check.lookup x.text).run (atEnv s env l) =
        .ok (some (t,Check.Opaque.none),atEnv s env l) := by
      unfold Check.lookup
      rw [StateT.run_bind,StateT.run_get,pure_bind]
      dsimp only [atEnv]
      rw [bound]
      rfl
    have no : needsCoerce t t = false := by rw [needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
    have yes : compatible t t = true := by rw [compatible.eq_def,ite_eq_left (beq_self_eq_true _)]
    unfold Returns argument
    dsimp only
    rw [pathExprAt]
    simp only [StateT.run_bind,hit,ok_bind,StateT.run_pure,pure_bind,note r,expectTy,yes,coerce,no,
      ↓reduceIte]
    rfl

def flag {s k env d x sp b t} (r : Root s) (ty : t = Ty.bool) :
    Evidence k (Returns s env (argument (d+3) x (some (.mk (.bool b) sp)) t) {ty := t}) := by
  subst t
  exact record r (.inr rfl) (Evidence.pure fun _ => by unfold Returns; rw [exprBodyAt.eq_def]; rfl)

def payload {s k env d id name cs ns p sp v i t} {x f : Ident}
    (r : Root s) (a : Scope ns s)
    (layout : s.types[id]? = some ⟨name,.variant cs⟩)
    (idx : cs.findIdx? (·.name == x.text) = some i)
    (tag : cs[i]!.fields = [⟨f.text,t⟩])
    (own : (x.text == "Self") = false) (miss : ns.lookup x.text = none)
    (value : Evidence k (Returns s env (argument (d+1) f v t) {ty := t})) :
    Raw s k env (d+2) (stateExpr x p [(f,v)] none sp) (some (.def_ id)) (.def_ id) :=
  value.map fun l u hit => by
    have absent : (atEnv s env l).names.get? x.text = none := by
      change s.names.get? x.text = _
      rw [a.names,miss]; rfl
    have empty : (atEnv s env l).genericStructs.contains x.text = false := by
      simp [atEnv,putLog,a.structs]
    unfold Returns at *
    rw [exprBodyAt.eq_def]
    dsimp only [stateExpr,Expr.k,Expr.sp]
    rw [structExprAt.eq_def]
    dsimp only
    rw [own,ite_eq_right (by decide : ¬ false = true)]
    dsimp only
    rw [pure_bind]
    dsimp only
    rw [StateT.run_bind,onePath r,ok_bind]
    dsimp only
    rw [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_bind,StateT.run_get,pure_bind,
      show (atEnv s env l).units[0]!.pre = "" from r.root, String.empty_append,empty,
      ite_eq_right (by decide : ¬ false = true)]
    simp only [List.isEmpty_nil,↓reduceIte]
    rw [StateT.run_bind,StateT.run_get,pure_bind,absent]
    dsimp only
    rw [pure_bind]
    dsimp only
    rw [StateT.run_bind,findCtor r x p d layout idx,ok_bind]
    dsimp only
    erw [StateT.run_bind,variant layout,ok_bind]
    dsimp only [Option.getD_some]
    simp only [tag,List.forIn_cons,List.find?_cons,beq_self_eq_true,↓reduceIte,List.contains_nil,
      Bool.false_eq_true]
    erw [StateT.run_bind,StateT.run_bind,StateT.run_bind,hit]
    simp
    rfl

run_cmd Induction.audit ``payload
run_cmd Induction.audit ``shorthand

end Replay
end F0029.Family.Decl
