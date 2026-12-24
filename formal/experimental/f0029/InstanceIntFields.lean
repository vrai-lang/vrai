import FamilyLiteral

/- Preserve the full result of a literal read. The checker passes its
signed value to expectedV even when the destination already says Int. -/
namespace F0029.Instance.Numeric
open _root_.Surface _root_.Surface.Check Family.Decl Family.Decl.Replay
set_option maxHeartbeats 750000
set_option Elab.async false

def numeral {s k env d} (r : Root s) (n : Int) (p : Span) :
    Replay.Evidence k (Returns s env (exprInnerAt (d+2) (boundLit n p) (some .int))
      {ty := .int,lit := some n}) :=
  inner r (Replay.Evidence.pure fun l => int_body (atEnv s env l) n p d _ rfl)

def integer {s k env d} (r : Root s) (n : Int) (p : Span) :
    Replay.Evidence k (Returns s env (exprAt (d+3) (boundLit n p) (some .int))
      {ty := .int,lit := some n}) :=
  (numeral (d := d) r n p).map fun _ _ h => by
    unfold Returns at *
    rw [exprAt,StateT.run_bind,h,ok_bind]
    unfold expectedV
    dsimp only [Expr.k,boundLit,Expr.sp]
    simp only [expectTy,show compatible .int .int = true from rfl,
      ↓reduceIte,pure_bind,atEnv,putLog,r.record,r.mono,r.synthetic]
    rfl

def assignInteger {s k env d fs n p} {ds : List Check.Field} {seen : List String} {x : Ident}
    (r : Root s)
    (found : ds.find? (·.name == x.text) = some ⟨x.text,.int⟩)
    (fresh : seen.contains x.text = false)
    (tail : Replay.Evidence k (Writes s env (d+3) ds fs (x.text :: seen))) :
    Replay.Evidence k (Writes s env (d+3) ds ((x,some (.mk (.int n) p))::fs) seen) :=
  field _ found fresh (integer r n p) tail

/-- The FamilyLiteral map rule with the full result V, so the value
expression can carry a numeric literal. Preserve the binder recording. -/
def mapValue {ns s k env d te name labels id} {x b : Ident} {p sp v bp pat z outer}
    {out : V} (a : Family.Decl.Scope ns s) (r : Root s)
    (atoms : s.types[id]? = some ⟨name,.atoms labels⟩)
    (ty : scalar ns te = some (.def_ id)) (same : x.text = b.text)
    (body : Replay.Evidence k (Returns s ([(x.text,.def_ id,.none)] :: env)
      (exprAt (d+4) v (some out.ty)) out)) :
    Raw s k env (d+5) (.mk (.mapOf (localExpr x p sp) v [varBinder b bp pat te z]) outer)
      (some (.map (.def_ id) out.ty)) (.map (.def_ id) out.ty) :=
  body.pre (fun l => l.pattern pat (.def_ id)) (fun a => a.bind pat (.def_ id))
    (fun l => notes_bind l _ _) (fun _ => rfl) (fun _ => rfl) <| by
    intro l u hit
    unfold Returns at *
    have scope : Family.Decl.Scope ns (atEnv s ([] :: env) l) :=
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

def integerMap {ns s k env d te name labels id} {x b : Ident} {p sp n q bp pat z outer}
    (a : Family.Decl.Scope ns s) (r : Root s) (atoms : s.types[id]? = some ⟨name,.atoms labels⟩)
    (ty : scalar ns te = some (.def_ id)) (same : x.text = b.text) :
    Raw s k env (d+5) (.mk (.mapOf (localExpr x p sp) (.mk (.int n) q)
      [varBinder b bp pat te z]) outer) (some (.map (.def_ id) .int)) (.map (.def_ id) .int) :=
  mapValue (out := {ty := .int,lit := some n}) a r atoms ty same (integer (d := d+1) r n q)

run_cmd Induction.audit ``assignInteger
run_cmd Induction.audit ``integerMap
end F0029.Instance.Numeric
