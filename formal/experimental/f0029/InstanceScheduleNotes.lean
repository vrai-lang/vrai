import InstanceScheduleAtoms
import InstanceLiteral
import FamilyEvidence

namespace F0029.Instance.Schedule
open _root_.Surface _root_.Surface.Check Family.Decl
set_option maxHeartbeats 1600000
set_option Elab.async false

structure Write where
  pos : Span
  type : Ty
  use : Option (Span × Res) := none

-- The newest expression is at the head. A path resolution uses the
-- path span, which need not be the span of the enclosing expression.
abbrev Notes := List Write

def record (s : St) : Notes → Log
  | [] => capture s
  | w::ws =>
    let l := record s ws
    let u := match w.use with
      | none => l
      | some (p,r) => uses l p r
    saves s u w.pos w.type

def types (ws : Notes) := ws.map fun w => (slot w.pos,w.type)
def names (ws : Notes) := ws.filterMap fun w => w.use.map fun (p,r) => (slot p,r)

theorem recordedTypes {s : St} (empty : s.tyAt = {}) (ws : Notes) (p : Nat × Nat × Nat) :
    (record s ws).types.get? p = (types ws).lookup p := by
  induction ws with
  | nil => simp [record,capture,empty,types]
  | cons w ws ih =>
    have step : (record s (w::ws)).types =
        (record s ws).types.insert (slot w.pos) w.type := by
      rw [record]
      cases w.use <;> rfl
    rw [step,Std.HashMap.get?_insert,ih,show types (w::ws) = _ :: types ws from rfl,
      List.lookup_cons,BEq.comm]
    cases p == slot w.pos <;> rfl

theorem recordedNames {s : St} (empty : s.resAt = {}) (ws : Notes) (p : Nat × Nat × Nat) :
    (record s ws).resolutions.get? p = (names ws).lookup p := by
  induction ws with
  | nil => simp [record,capture,empty,names]
  | cons w ws ih =>
    rw [record]
    cases h : w.use with
    | none => simpa [saves,names,h] using ih
    | some pair =>
      obtain ⟨q,r⟩ := pair
      simp only [saves,Family.Decl.uses,Std.HashMap.get?_insert,ih,names,List.filterMap_cons,h,
        Option.map_some,List.lookup_cons]
      rw [BEq.comm]
      cases p == slot q <;> rfl

def body (s : St) := {s with body := freshBody (.const true)}
def startAt (s : St) (ws : Notes) := atEnv (body s) [[]] (record s ws)

structure Ready (s : St) (gs : List Group) (rs : List Constants.Row) : Prop where
  root : Root s
  empty : s.tyAt = {}
  atoms : s.atoms = gs.foldl add {}
  lookup : ∀ k, s.consts.get? k = rs.reverse.lookup k

structure Value (s : St) (ws : Notes) (d : Nat) (e : Expr) (t : Ty) where
  after : Notes
  result : V
  run : (exprAt d e (some t)).run (startAt s ws) = .ok (result,startAt s after)

variable {s : St} {gs : List Group} {rs : List Constants.Row} {ws : Notes} {d : Nat}

theorem Ready.active (a : Ready s gs rs) : Root (body s) := by
  have r := a.root
  exact ⟨r.cur,r.root,r.uses,r.record,r.mono,r.synthetic,r.dispatch⟩

def number {n p} (a : Ready s gs rs)
    (fresh : (types ws).lookup (slot p) = none) :
    Value s ws (d+3) (.mk (.int n) p) .int where
  after := ⟨p,.int,none⟩ :: ws
  result := {ty := .int,lit := some n}
  run := by
    have root := a.root
    have hit := Literal.intAt (input := startAt s ws) d n p root.record root.mono
      root.synthetic root.cur ((recordedTypes a.empty ws _).trans fresh)
    rw [hit]
    simp only [Literal.recorded,startAt,atEnv,putLog,body,record,saves,slot,root.cur]

def index (gs : List Group) (x : String) (id : Nat) :=
  ((selected gs x id).getD (id,0)).2

def label {x : Ident} {id p sp} (a : Ready s gs rs)
    (free : rs.reverse.lookup x.text = none)
    (hit : selected gs x.text id = some (id,index gs x.text id))
    (fresh : (types ws).lookup (slot sp) = none) :
    Value s ws (d+4) (localExpr x p sp) (.def_ id) where
  after := ⟨sp,.def_ id,some (p,.atom id (index gs x.text id))⟩ :: ws
  result := {ty := .def_ id}
  run := by
    obtain ⟨xs,found,labelled⟩ := find a.atoms hit
    have no : s.consts.contains x.text = false := by
      rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,a.lookup,free]
      rfl
    refine save_expr (env := [[]]) (d := d+1) (l := record s ws)
      (u := Family.Decl.uses (record s ws) p (.atom id (index gs x.text id)))
      (e := localExpr x p sp) (t := .def_ id) a.active
      ((recordedTypes a.empty ws (slot sp)).trans fresh) (.inr rfl) ?_
    rw [exprBodyAt.eq_def]
    dsimp only [localExpr,Expr.k]
    rw [pathExprAt]
    have localMiss : (Check.lookup x.text).run (startAt s ws) = .ok (none,startAt s ws) := rfl
    have path : (scopedPath ⟨[x],p⟩).run (startAt s ws) = .ok ((0,[x]),startAt s ws) := by
      simp [scopedPath,scopedPath.go,startAt,atEnv,putLog,body,a.root.cur]
      rfl
    unfold startAt at localMiss path
    have logged := note (env := [[]]) (l := record s ws) a.active p (.atom id (index gs x.text id))
    let st := atEnv (body s) [[]] (record s ws)
    have prefixOK : st.units[0]!.pre = "" := a.root.root
    have model : ctxIsModelConst st.body.ctx = true := rfl
    have skip : st.consts.contains x.text = false := no
    have here : st.atoms.get? x.text = some xs := found
    unfold st at prefixOK model skip here
    simp only [StateT.run_bind,localMiss,path,StateT.run_get,pure_bind,Replay.ok_bind,
      prefixOK,String.empty_append,skip,here,labelled,model,Bool.false_eq_true,↓reduceIte]
    rw [logged]
    rfl

run_cmd Induction.audit ``number
run_cmd Induction.audit ``label
end F0029.Instance.Schedule
