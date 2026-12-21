import FamilyInline

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

structure Guarded where
  x : Ident
  ty : _root_.Surface.TypeExpr
  sp : Span
  guard : _root_.Surface.Expr
  test : Span
  value : _root_.Surface.Expr
  outer : Span

def Guarded.params (g : Guarded) := [_root_.Surface.Param.mk g.x g.ty g.sp]
def Guarded.stmts (g : Guarded) := [_root_.Surface.Stmt.require g.guard g.test]
def Guarded.body (g : Guarded) := _root_.Surface.Block.mk g.stmts g.value g.outer

def guarded? (f : _root_.Surface.FnItem) : Option Guarded :=
  match f.params,f.body with
  | [.mk x t p],.mk [.require guard test] value outer => some ⟨x,t,p,guard,test,value,outer⟩
  | _,_ => none

theorem same_layout {cx : Cx} {t c τ} (tables : TranslationState cx.st t)
    (lay : Front.lay t Front.layDepth c = some τ) : cx.lay c = .ok τ := by
  unfold Cx.lay
  rw [(layout_eq tables.types tables.opaqueEq _).1, lay]
  rfl

theorem arm_call {a : Arm} {s k name} {Γ : TyEnv} {S : TypedTLA.Ty} {m id i} {f : _root_.Surface.FnItem}
    (call : Invocation) (g : Guarded)
    (tail : a.tail = call.expr)
    (params : f.params = g.params) (body : f.body = g.body)
    (hit : ActionLookup ((nextCx s k name).bind a.x.text) call m f id i S)
    (no : Ordinary s)
    (arg : (nextCx s k name).resAtRec 0 call.q = some (.local_ call.x.text))
    (localName : call.x.text = a.x.text)
    (state : (Γ.extend ((nextCx s k name).name a.x.text) .atom) "self" = some S)
    (var : (Γ.extend ((nextCx s k name).name a.x.text) .atom)
      ((nextCx s k name).name a.x.text) = some .atom) :
    let cx := nextCx s k name
    let target := inside (cx.bind a.x.text) m f.name.text "self"
    let x := target.name g.x.text
    let Δ := (Γ.extend (cx.name a.x.text) .atom).extend x .atom
    armTail S Γ cx a = (do
      let b ← trBlockA 991 .empty Δ (target.bind g.x.text) (fun γ => Ta .empty γ S)
        (Alg.act .empty S) (Out.top S) g.stmts g.value
      return Ta.letAct x (variableAt var) b) := by
  let cx := (nextCx s k name).bind a.x.text
  have wants (p) : cx.wantAtRec cx.unit p = none :=
    (ordinary_reads (cx := cx) no rfl p).2.2.2
  have loc : cx.locals.lookup call.x.text = some ((nextCx s k name).name a.x.text) := by
    rw [localName]
    simp [cx,Cx.bind,Cx.bindVar]
  unfold armTail
  rw [tail]
  refine (invoke_action hit (Alg.act .empty S) (Out.top S) 992 (wants _) rfl state
    (show f.body = .mk g.stmts g.value g.outer from body)).trans ?_
  rw [params]
  exact bind_actor (callee := inside cx m f.name.text "self") (i := i) call
    (Alg.act .empty S) (Out.top S) 988 (wants _) arg loc var g.x g.ty g.sp g.stmts g.value

run_cmd Induction.audit ``arm_call
end F0029.Family.Decl
