import FamilyReturnTr

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

variable {Γ : TyEnv} {S : TypedTLA.Ty} {cx : Cx} {d : Nat}

def Act (cx : Cx) (d : Nat) (e : SExpr) (v : Ta .empty Γ S) :=
  trA d .empty Γ cx (fun Δ => Ta .empty Δ S) (Alg.act .empty S) (Out.top S) e = Except.ok v

def BlockAct (cx : Cx) (d : Nat) (b : _root_.Surface.Block) (v : Ta .empty Γ S) :=
  match b with
  | .mk stmts tail _ =>
    trBlockA d .empty Γ cx (fun Δ => Ta .empty Δ S) (Alg.act .empty S) (Out.top S) stmts tail = Except.ok v

theorem alternatives {e f p} {a b : Ta .empty Γ S} (l : Act cx d e a) (r : Act cx d f b) :
    Act cx (d+2) (.mk (.any [] (.arms [e,f])) p) (Ta.any [a,b]) := by
  unfold Act at *
  rw [trA.eq_def]
  dsimp only
  rw [trAny.eq_def]
  simp only [List.mapM_cons,List.mapM_nil,l,r]
  rfl

theorem as_block {b p} {v : Ta .empty Γ S} (h : BlockAct cx d b v) :
    Act cx (d+1) (.mk (.block b) p) v := by
  cases b
  unfold Act
  rw [trA.eq_def]
  exact h

theorem tail_block {e p} {v : Ta .empty Γ S} (h : Act cx d e v) :
    BlockAct cx (d+1) (.mk [] e p) v := by
  unfold BlockAct
  dsimp only
  rw [trBlockA.eq_def]
  exact h

theorem actor_call {k f id i} {a : Invocation} {x : Ident} {ty sp b}
    (hit : ActionLookup cx a k f id i S)
    (no : Ordinary cx.st) (unit : cx.unit = 0)
    (arg : cx.resAtRec cx.unit a.q = some (.local_ a.x.text))
    (self : cx.self = some "self") (state : Γ "self" = some S)
    {v} (loc : cx.locals.lookup a.x.text = some v) (var : Γ v = some .atom)
    (params : f.params = [.mk x ty sp]) (body : f.body = b)
    (u : Ta .empty (Γ.extend ((inside cx k f.name.text "self").name x.text) .atom) S)
    (step : BlockAct ((inside cx k f.name.text "self").bind x.text) (d+3) b u) :
    Act cx (d+7) a.expr (Ta.letAct ((inside cx k f.name.text "self").name x.text)
      (variableAt var) u) := by
  cases b with
  | mk stmts tail outer =>
    have wants (p) : cx.wantAtRec cx.unit p = none := by
      rw [unit]
      exact (ordinary_reads (cx := cx) no rfl p).2.2.2
    unfold Act
    rw [invoke_action hit (Alg.act .empty S) (Out.top S) (d+4) (wants _) self state body,params]
    rw [bind_actor (callee := inside cx k f.name.text "self") (i := i) a
      (Alg.act .empty S) (Out.top S) d (wants _) arg loc var x ty sp stmts tail]
    unfold BlockAct at step
    dsimp only at step
    rw [step]
    rfl

run_cmd Induction.audit ``alternatives
run_cmd Induction.audit ``as_block
run_cmd Induction.audit ``tail_block
run_cmd Induction.audit ``actor_call
end F0029.Family.Decl
