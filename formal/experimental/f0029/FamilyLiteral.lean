import FamilyCtor

/- Map comprehensions and record literals. The field loop checks duplicates
and completeness unless an explicit base expression supplies the rest. -/

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

namespace Replay

def mapInit {ns s k env d te name labels id t} {x b : Ident} {p sp v bp pat z outer}
    (a : Scope ns s) (r : Root s)
    (atoms : s.types[id]? = some ⟨name,.atoms labels⟩)
    (ty : scalar ns te = some (.def_ id)) (same : x.text = b.text)
    (body : Eval s k ([(x.text,.def_ id,.none)] :: env) (d+4) v (some t) t) :
    Raw s k env (d+5) (.mk (.mapOf (localExpr x p sp) v [varBinder b bp pat te z]) outer)
      (some (.map (.def_ id) t)) (.map (.def_ id) t) :=
  body.pre (fun l => l.pattern pat (.def_ id)) (fun a => a.bind pat (.def_ id))
    (fun l => notes_bind l _ _) (fun _ => rfl) (fun _ => rfl) <| by
    intro l u hit
    unfold Returns at *
    have scope : Scope ns (atEnv s ([] :: env) l) :=
      ⟨⟨a.cur,a.root,a.subs,a.structs,a.types⟩,a.names⟩
    have dom : (domainWantAt (d+4) (.type te) (some (.def_ id))).run (atEnv s ([] :: env) l) =
        .ok (.def_ id, atEnv s ([] :: env) l) := by
      rw [domainWantAt]
      have h := domain scope d ty (name := name) (labels := labels) atoms
      rw [domainWantAt] at h
      exact h
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k,Expr.sp]
    rw [mapOfAt.eq_def]
    dsimp only [varBinder,localExpr,Expr.k]
    have path (n : Ident) (q : Span) : pathText ⟨[n],q⟩ = n.text := by simp [pathText]
    rw [ite_eq_left (by simp [path,same])]
    rw [scope_run,StateT.run_bind]
    erw [dom,ok_bind]
    have bindRun : (do notePat pat (.def_ id); Check.bind x.text (.def_ id) : Check.M Unit).run
        (atEnv s ([] :: env) l) =
        .ok ((), atEnv s ([(x.text,.def_ id,.none)] :: env) (l.pattern pat (.def_ id))) := by
      simp [notePat,StateT.run_bind,atEnv,putLog,r.record,r.mono,r.synthetic,r.cur]
      rfl
    rw [path,← bind_assoc,StateT.run_bind,bindRun,ok_bind,StateT.run_bind,hit]
    rfl

run_cmd Induction.audit ``mapInit

abbrev Assignment := Ident × Option Expr
abbrev Assign := Assignment → List String → Check.M (ForInStep (List String))

def given (fs : List Assignment) (seen : List String) :=
  fs.foldl (fun acc f => f.1.text :: acc) seen

def Writes (s : St) (env : Env) (d : Nat) (ds : List Check.Field)
    (fs : List Assignment) (seen : List String) (l u : Log) :=
  ∀ step : Assign, (∀ (x : Ident) (v : Expr) (f : Check.Field) (acc : List String) (a b : Log) (out : V),
    ds.find? (·.name == x.text) = some f → acc.contains x.text = false →
    Returns s env (exprAt d v (some f.ty)) out a b →
    Returns s env (step (x,some v) acc) (.yield (x.text :: acc)) a b) →
    Returns s env (forIn fs seen step) (given fs seen) l u

def noFields {s k env d ds seen} : Evidence k (Writes s env d ds [] seen) :=
  Evidence.pure fun _ _ _ => rfl

def field {s k env d fs v out} {ds : List Check.Field} {seen : List String} {x : Ident}
    (f : Check.Field)
    (found : ds.find? (·.name == x.text) = some f)
    (fresh : seen.contains x.text = false)
    (value : Evidence k (Returns s env (exprAt d v (some f.ty)) out))
    (tail : Evidence k (Writes s env d ds fs (x.text :: seen))) :
    Evidence k (Writes s env d ds ((x,some v)::fs) seen) :=
  value.pair tail fun _ _ _ h rest step run => by
    have first := run x v f seen _ _ _ found fresh h
    unfold Returns at first ⊢
    rw [List.forIn_cons,StateT.run_bind,first,ok_bind]
    exact rest step run

def BaseOK (s : St) (env : Env) (d id : Nat) (ds : List Check.Field)
    (fs : List Assignment) (base : Option Expr) (l u : Log) :=
  match base with
  | some b => Returns s env (exprAt d b (some (.def_ id))) {ty := .def_ id} l u
  | none => ds.find? (fun f : Check.Field => !((given fs []).contains f.name)) = none ∧ l = u

def complete {s k env d id ds fs}
    (all : List.find? (fun f : Check.Field => !(given fs []).contains f.name) ds = none) :
    Evidence k (BaseOK s env d id ds fs none) :=
  Evidence.pure fun _ => ⟨all,rfl⟩

def spread {s k env d id ds fs b}
    (v : Eval s k env d b (some (.def_ id)) (.def_ id)) :
    Evidence k (BaseOK s env d id ds fs (some b)) := v

run_cmd Induction.audit ``field

def stateExpr (x : Ident) (p : Span) (fs : List Assignment) (base : Option Expr) (sp : Span) :=
  Expr.mk (.struct ⟨[x],p⟩ [] fs base) sp

def literal {s k env d id name ds fs base p sp ns} {x : Ident}
    (r : Root s) (a : Scope ns s)
    (layout : s.types[id]? = some ⟨name,.struct ds⟩)
    (owner : if x.text == "Self" then s.body.owner = some (.def_ id)
      else ns.lookup x.text = some id)
    (fields : Evidence k (Writes s env d ds fs []))
    (finish : Evidence k (BaseOK s env d id ds fs base)) :
    Raw s k env (d+1) (stateExpr x p fs base sp) (some (.def_ id)) (.def_ id) :=
  fields.pair finish <| by
    intro l m u check tail
    unfold Returns
    rw [exprBodyAt.eq_def]
    dsimp only [stateExpr,Expr.k,Expr.sp]
    rw [structExprAt.eq_def]
    dsimp only
    cases eq : x.text == "Self"
    case' false =>
      rw [eq,ite_eq_right (by decide : ¬ false = true)] at owner
      have hit : (atEnv s env l).names.get? x.text = some (.def_ id) := by
        change s.names.get? x.text = _
        rw [a.names,owner]; rfl
      have empty : (atEnv s env l).genericStructs.contains x.text = false := by
        simp [atEnv,putLog,a.structs]
      rw [ite_eq_right (by decide : ¬ false = true)]
      dsimp only
      rw [pure_bind]
      dsimp only
      rw [StateT.run_bind,onePath r,ok_bind]
      dsimp only
      rw [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_bind,StateT.run_get,pure_bind,
        show (atEnv s env l).units[0]!.pre = "" from r.root, String.empty_append,empty,
        ite_eq_right (by decide : ¬ false = true)]
      simp only [List.isEmpty_nil,↓reduceIte]
      rw [StateT.run_bind,StateT.run_get,pure_bind,hit]
      dsimp only
      rw [pure_bind]
      dsimp only
    case' true =>
      rw [eq,ite_eq_left rfl] at owner
      rw [ite_eq_left rfl]
      dsimp only
      rw [StateT.run_bind,StateT.run_get,pure_bind,
        show (atEnv s env l).body.owner = some (.def_ id) from owner]
      dsimp only
      rw [pure_bind]
      dsimp only
      rw [pure_bind]
      dsimp only
    all_goals
      rw [StateT.run_bind,readDef layout,ok_bind]
      dsimp only
      generalize stepEq : (fun (i : Ident × Option Expr) (_ : List String) => _) = step
      have run := check step (by
        intro y v f acc b c _ found fresh hit
        unfold Returns at *
        rw [← stepEq]
        dsimp only
        rw [found]
        dsimp only
        rw [fresh,ite_eq_right (by decide : ¬ false = true),StateT.run_bind,hit]
        rfl)
      unfold Returns at run
      rw [StateT.run_bind,run,ok_bind]
      cases base with
      | none =>
        obtain ⟨all,rfl⟩ := tail
        dsimp only
        rw [all]
        rfl
      | some e =>
        change Returns _ _ _ _ _ _ at tail
        unfold Returns at tail
        dsimp only
        rw [StateT.run_bind,tail]
        rfl

def stateStep {s k env d id x p fs base sp}
    (e : Eval s k env (d+1) (stateExpr x p fs base sp) (some (.def_ id)) (.def_ id)) :
    Step s k env id (d+2) (stateExpr x p fs base sp) :=
  unit <| e.map fun l _ run => by
    unfold Returns at *
    have miss : (actionCallAt (d+1) (stateExpr x p fs base sp)).run (atEnv s env l) =
        .ok (none,atEnv s env l) := by rw [actionCallAt.eq_def]; rfl
    rw [stepAt.eq_def]
    dsimp only [stateExpr,Expr.k]
    rw [StateT.run_bind]
    erw [miss,ok_bind]
    dsimp only
    rw [StateT.run_bind]
    erw [run]
    rfl

def receiver {s k env d id sp w} (r : Root s) (has : s.body.hasSelf = true)
    (ty : s.body.selfTy = .def_ id) (expected : w = none ∨ w = some (.def_ id)) :
    Eval s k env (d+3) (.mk .selfValue sp) w (.def_ id) where
  sites := [slot sp]
  calls := []
  summary := some (fun a => a.save sp (.def_ id))
  run := by
    intro l _ fresh
    rw [← ty] at expected ⊢
    refine ⟨saves s l sp _,self_read r sp d has (fresh _ (.head _)) expected,
      notes_save _ _ _ _,?_,fun _ => by simp [saves]⟩
    intro z hz
    simp only [List.mem_singleton] at hz
    simp [saves,Std.HashMap.getElem?_insert,Ne.symm hz]

def assign {s k env d fs v} {ds : List Check.Field} {seen : List String} {x : Ident}
    (found : (ds.find? (·.name == x.text)).isSome = true)
    (fresh : seen.contains x.text = false)
    (value : let t := ((ds.find? (·.name == x.text)).get found).ty
             Eval s k env d v (some t) t)
    (tail : Evidence k (Writes s env d ds fs (x.text :: seen))) :
    Evidence k (Writes s env d ds ((x,some v)::fs) seen) :=
  field _ (Option.some_get found).symm fresh value tail

run_cmd Induction.audit ``literal
run_cmd Induction.audit ``stateStep

end Replay
end F0029.Family.Decl
