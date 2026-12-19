import FamilyEvidence

/- A path can get its variant from the expected type or from the constructor
table. Both paths use the production resolver and record the constructor. -/

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

namespace Replay

theorem onePath {s env l} (r : Root s) (x : Ident) (p : Span) :
    (scopedPath ⟨[x],p⟩).run (atEnv s env l) = .ok ((0,[x]),atEnv s env l) := by
  unfold scopedPath
  rw [StateT.run_bind,StateT.run_get,pure_bind]
  rw [show (atEnv s env l).cur = 0 from r.cur,scopedPath.go]
  · rfl
  · simp

theorem readDef {s : St} {id defn} (h : s.types[id]? = some defn) {env l} :
    (defOf id).run (atEnv s env l) = .ok (defn,atEnv s env l) := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp h
  simp [defOf,atEnv,putLog,getElem!_pos s.types id lt,eq]
  rfl

theorem variant {s : St} {id name cs} (h : s.types[id]? = some ⟨name,.variant cs⟩) {env l} :
    (variantCtors (.def_ id)).run (atEnv s env l) = .ok (some cs,atEnv s env l) := by
  simp only [variantCtors,StateT.run_bind,readDef h,ok_bind]
  rfl

theorem findCtor {s env l id name cs i} (r : Root s) (x : Ident) (p : Span) (d : Nat)
    (h : s.types[id]? = some ⟨name,.variant cs⟩)
    (idx : cs.findIdx? (·.name == x.text) = some i) :
    (resolveCtorAt (d+1) ⟨[x],p⟩ (some (.def_ id))).run (atEnv s env l) =
      .ok (some (.def_ id,i),atEnv s env l) := by
  rw [resolveCtorAt]
  simp only [StateT.run_bind,onePath r,ok_bind,StateT.run_get,pure_bind,variant h,idx]
  rfl

def resolvedTag {w s k id name cs i d p sp} {x : Ident} {env : Env} (r : Root s)
    (ctx : ctxIsModelConst s.body.ctx = false) (empty : s.consts = {})
    (h : s.types[id]? = some ⟨name,.variant cs⟩)
    (find : ∀ l, (resolveCtorAt (d+1) ⟨[x],p⟩ w).run (atEnv s env l) =
      .ok (some (.def_ id,i),atEnv s env l)) (bare : cs[i]!.fields = [])
    (free : env.findSome? (fun scope => scope.lookup x.text) = none) :
    Raw s k env (d+2) (localExpr x p sp) w (.def_ id) where
  sites := []
  calls := []
  summary := some (fun a => a.use p (.ctor (.def_ id) i))
  run := by
    intro l _ _
    refine ⟨uses l p (.ctor (.def_ id) i),?_,notes_use l _ _,fun _ _ => rfl,fun _ => by simp [uses]⟩
    have miss : (Check.lookup x.text).run (atEnv s env l) = .ok (none,atEnv s env l) := by
      unfold Check.lookup
      rw [StateT.run_bind,StateT.run_get,pure_bind]
      dsimp only [atEnv]
      rw [free]
      rfl
    have no : (atEnv s env l).consts.contains ((atEnv s env l).units[0]!.pre ++ x.text) = false := by
      simp [atEnv,putLog,empty]
    unfold Returns
    rw [exprBodyAt.eq_def]
    dsimp only [localExpr, Expr.k]
    rw [pathExprAt]
    dsimp only
    rw [StateT.run_bind,miss,ok_bind]
    dsimp only
    rw [StateT.run_bind,onePath r,ok_bind]
    dsimp only
    rw [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_bind,StateT.run_get,pure_bind,no]
    rw [ite_eq_right (by decide : ¬ false = true)]
    rw [StateT.run_bind,StateT.run_get,pure_bind,show ctxIsModelConst (atEnv s env l).body.ctx = false from ctx]
    rw [ite_eq_right (by decide : ¬ false = true)]
    rw [StateT.run_bind,find l,ok_bind]
    dsimp only
    rw [StateT.run_bind,variant h,ok_bind]
    dsimp only [Option.getD_some]
    rw [ite_eq_left (show cs[i]!.fields.isEmpty = true by rw [bare]; rfl)]
    rw [StateT.run_bind,note r]
    rfl

def ctor {s k id name cs i d p sp} {x : Ident} {env : Env} (r : Root s)
    (ctx : ctxIsModelConst s.body.ctx = false) (empty : s.consts = {})
    (h : s.types[id]? = some ⟨name,.variant cs⟩)
    (idx : cs.findIdx? (·.name == x.text) = some i) (bare : cs[i]!.fields = [])
    (free : env.findSome? (fun scope => scope.lookup x.text) = none) :
    Raw s k env (d+2) (localExpr x p sp) (some (.def_ id)) (.def_ id) :=
  resolvedTag r ctx empty h (fun _ => findCtor r x p d h idx) bare free

def emptySet {s env k d sp t} :
    Raw s k env d (.mk (.set []) sp) (some (.set t)) (.set t) :=
  Evidence.pure fun _ => by unfold Returns; rw [exprBodyAt.eq_def]; rfl

run_cmd Induction.audit ``ctor

theorem rootAt {s ns id} {h : Header} (r : Root s) (ordinary : lawCopy h.1 h.2 = false) :
    Root (enterBody ns id h s) :=
  ⟨r.cur,r.root,r.uses,r.record,r.mono,ordinary,r.dispatch⟩

theorem staticAt {s t ns id h} {hs : List Header} (a : Typed ns s t)
    (consts : s.consts = {}) (plain : s.plainFields = {}) :
    let st := enterBody ns id h (hs.foldl (Methods.install ns id) t)
    st.types = t.types ∧ st.consts = {} ∧ st.plainFields = {} := by
  rw [Methods.frame]
  refine ⟨rfl,?_,?_⟩
  · rw [a.frame]; exact consts
  · rw [a.frame]; exact plain

def fromTable {s ns id h env k i d p sp name cs} {x : Ident}
    (r : Root (enterBody ns id h s))
    (ctx : ctxIsModelConst (context ns id h).ctx = false)
    (empty : (enterBody ns id h s).consts = {})
    (variant : (enterBody ns id h s).types[i]? = some ⟨name,.variant cs⟩)
    (idx : (cs.findIdx? (·.name == x.text)).isSome = true)
    (bare : cs[(cs.findIdx? (·.name == x.text)).get idx]!.fields = [])
    (free : List.findSome? (fun scope => List.lookup x.text scope) (env : Env) = none) :
    Raw (enterBody ns id h s) k env (d+2) (localExpr x p sp) (some (.def_ i)) (.def_ i) :=
  ctor r ctx empty variant (Option.some_get idx).symm bare free

end Replay
end F0029.Family.Decl
