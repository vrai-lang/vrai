import InstanceRangeFields
import FamilyNumbers

/- The comprehension's key is the binder. The production rule records
the pattern type and evaluates the value in the extended scope. -/
namespace F0029.Instance.Ranges
open _root_.Surface _root_.Surface.Check Family.Decl Family.Decl.Replay
open Pipeline.Surface.Tr.Fragment (PlainScope)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option Elab.async false

/-- Unlike declaration checking, reading an alias in a body must work
over an arbitrary recording log, including prior non-integer writes. -/
structure Cached (a : Alias) (s : St) : Prop where
  plain : PlainScope s
  legal : a.legal
  lookup : s.names.get? a.name.text = some (.alias a.target.expr 0)
  memo : s.aliasTys.get? a.name.text = some a.target.type

def keyExpr (x : Ident) (p t : Span) := TypeExpr.mk (.path ⟨[x],p⟩ []) t

theorem domainAt {s a env l} (c : Cached a s) (r : Root s)
    (x : Ident) (same : x.text = a.name.text) (p t : Span) (d : Nat) (want : Option Ty) :
    (domainWantAt (d+4) (.type (keyExpr x p t)) want).run (atEnv s env l) =
      .ok (a.target.type, atEnv s env l) := by
  have decl : a.name.text ∈ (atEnv s env l).names := by
    have hit := c.lookup
    rw [Std.HashMap.get?_eq_getElem?] at hit
    exact (Std.HashMap.getElem?_eq_some_iff.mp hit).1
  have name : (namedTypeAt (d+2) x).run (atEnv s env l) = .ok (a.target.type,atEnv s env l) := by
    rw [namedTypeAt]
    simp [q,Check.unit,StateT.run_bind,show (atEnv s env l).cur = 0 from r.cur,
      show (atEnv s env l).units[0]!.pre = "" from r.root,same]
    exact a.target.cached _ x d c.lookup c.memo
  have key : (tyAt (d+3) (keyExpr x p t)).run (atEnv s env l) = .ok (a.target.type,atEnv s env l) := by
    rw [keyExpr,tyAt]
    dsimp only
    rw [StateT.run_bind,onePath r,Replay.ok_bind]
    have plain : PlainScope (atEnv s env l) :=
      ⟨r.cur,r.root,c.plain.subs,c.plain.structs,c.plain.types⟩
    simp [List.head!,StateT.run_bind,plain.cur,plain.root,plain.subs,plain.structs,
      plain.types,same,c.legal.1,c.legal.2.2,decl]
    have ordinary := c.legal.2.1
    split <;> simp_all [builtinTypes]
  rw [domainWantAt]
  dsimp only
  rw [StateT.run_bind,key,Replay.ok_bind]
  rfl

/-- Preserve the synthesized value type. An integer literal under a
range hint still synthesizes Int. -/
def binder {s a k env d t v} {out : V} {x b alias : Ident} {p sp bp pat z outer tp ts}
    (c : Cached a s) (r : Root s) (key : alias.text = a.name.text)
    (same : x.text = b.text)
    (body : Replay.Evidence k (Returns s ([(x.text,a.target.type,.none)] :: env)
      (exprAt (d+4) v (some t)) out)) :
    Raw s k env (d+5)
      (.mk (.mapOf (localExpr x p sp) v [varBinder b bp pat (keyExpr alias tp ts) z]) outer)
      (some (.map a.target.type t)) (.map a.target.type out.ty) :=
  body.pre (fun l => l.pattern pat a.target.type) (fun ns => ns.bind pat a.target.type)
    (fun l => notes_bind l _ _) (fun _ => rfl) (fun _ => rfl) <| by
    intro l u hit
    unfold Returns at *
    rw [exprBodyAt.eq_def]
    dsimp only [Expr.k,Expr.sp]
    rw [mapOfAt.eq_def]
    dsimp only [varBinder,localExpr,Expr.k]
    have path (n : Ident) (q : Span) : pathText ⟨[n],q⟩ = n.text := by simp [pathText]
    rw [ite_eq_left (by simp [path,same]),scope_run,StateT.run_bind]
    erw [domainAt (env := [] :: env) (l := l) c r alias key tp ts d,Replay.ok_bind]
    have bound : (do notePat pat a.target.type; Check.bind x.text a.target.type :
        Check.M Unit).run (atEnv s ([] :: env) l) =
        .ok ((),atEnv s ([(x.text,a.target.type,.none)] :: env) (l.pattern pat a.target.type)) := by
      simp [notePat,StateT.run_bind,atEnv,putLog,r.record,r.mono,r.synthetic,r.cur]
      rfl
    rw [path,← bind_assoc,StateT.run_bind,bound,Replay.ok_bind,StateT.run_bind,hit]
    rfl

def integer {s k env d} (r : Root s) (n : Int) (p : Span) (lo hi : String) :
    Replay.Evidence k (Returns s env (exprAt (d+3) (boundLit n p) (some (.range lo hi)))
      {ty := .int,lit := some n}) :=
  (literalInt (d := d) (env := env) r n p lo hi).map fun _ _ hit => by
    unfold Returns at *
    rw [exprAt,StateT.run_bind,hit,Replay.ok_bind]
    unfold expectedV
    dsimp only [Expr.k,boundLit,Expr.sp]
    simp only [expectTy,show ∀ l h, compatible .int (.range l h) = true from fun _ _ => rfl,
      ↓reduceIte,pure_bind,atEnv,putLog,r.record,r.mono,r.synthetic]
    rfl

def mapValue {s k env d e key lo hi} (r : Root s)
    (value : Raw s k env d e (some (.map key (.range lo hi))) (.map key .int)) :
    Eval s k env (d+3) e (some (.map key (.range lo hi))) (.map key .int) :=
  (inner r value).map fun _ _ hit => by
    have no : needsCoerce key key = false := by
      rw [needsCoerce.eq_def,ite_eq_left (beq_self_eq_true _)]
    have fit : compatible (.map key .int) (.map key (.range lo hi)) = true := by
      have same : compatible key key = true := by rw [compatible.eq_def,ite_eq_left (beq_self_eq_true _)]
      rw [compatible.eq_def]
      split
      · rfl
      · simp [isInt,same,no,show compatible .int (.range lo hi) = true by rfl]
    have keep : needsCoerce (.map key .int) (.map key (.range lo hi)) = false := by
      rw [needsCoerce.eq_def]
      split
      · rfl
      · simp [narrowsToNat,no,show needsCoerce .int (.range lo hi) = false by rfl]
    unfold Returns at *
    rw [exprAt,StateT.run_bind,hit,Replay.ok_bind]
    unfold expectedV
    dsimp only
    split <;> simp only [expectTy,fit,keep,coerce,Bool.not_true,Bool.false_and,
      Bool.not_false,Bool.false_eq_true,↓reduceIte,pure_bind,Option.map_none,Option.getD_none,
      Bool.and_false,atEnv,putLog,r.record,r.mono,r.synthetic] <;> rfl

#print axioms mapValue
run_cmd Induction.audit ``mapValue
#print axioms binder
run_cmd Induction.audit ``binder
#print axioms domainAt
run_cmd Induction.audit ``domainAt
end F0029.Instance.Ranges
