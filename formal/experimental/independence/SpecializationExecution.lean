import SpecializationTrace

namespace Independence.Body
open Surface Cases F0029.Raw.Provider.Controls

set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option cbv.warning false
set_option pp.maxSteps 260

/-- A body can affect only these six fields. -/
def carry (s t : Check.St) : Check.St :=
  {s with typed := t.typed, monoTy := t.monoTy, monoClash := t.monoClash,
          monoRes := t.monoRes, resClash := t.resClash, monoWant := t.monoWant}

theorem Event.frame (e : Event) (s : Check.St) (k : String) :
    carry s (e.apply k s) = e.apply k s := by
  cases e with
  | read => rfl
  | suffix sp t =>
    dsimp only [apply,stamp]
    cases s.monoTy.get? (k,s.cur,sp.lo,sp.hi) with
    | none => rfl
    | some old =>
      dsimp only
      cases (old != t) <;> rfl
  | value sp t w =>
    cases w <;> dsimp only [apply,adjust,narrow,visit,stamp] <;>
      cases s.monoTy.get? (k,s.cur,sp.lo,sp.hi)
    all_goals try (dsimp only; rename_i old; cases (old != t))
    all_goals rfl

theorem frame (k : String) (s : Check.St) (xs : List Event) :
    carry s (run k s xs) = run k s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have e := x.frame s k
    have h := ih (x.apply k s)
    exact (show carry (carry s (x.apply k s)) (run k (x.apply k s) xs) = _ by rw [e,h]; rfl)

def scopes (r : Row) : Scopes :=
  [[("x",r.x,.none),("n",r.n,.none),("q",.bool,.none),("p",.bool,.none)]]

def active (s : Check.St) (r : Row) (p : Check.Pending) :=
  {s with cur := 1, tySubst := p.subst, selfTy? := some p.owner,
          body := {ctx := .fn, owner := some p.owner, scopes := scopes r}}

variable {r : Row} {e : Expr} {t : Check.Ty} {xs : List Event}

/-- This source condition refers only to the method parameters and body,
the instantiation and the checker's fixed expression recursion budget. -/
def Valid (r : Row) (e : Expr) (t : Check.Ty) (xs : List Event) :=
  Derives ([] :: scopes r) (checkDepth-1) e r.ret t xs

theorem Valid.fn (h : Valid r e t xs) (s : Check.St) :
    (Check.fnBlock (.mk [] e default) r.ret).run (live r.key (scopes r) s) =
    .ok ({ty := t},live r.key (scopes r) (carry s (run r.key s xs))) := by
  rw [frame]
  have fn : Check.fnBlock (.mk [] e default) r.ret =
      Check.block (.mk [] e default) (some r.ret) := by
    generalize hr : r.ret = ty
    have g := hr ▸ r.gr
    cases g <;> rfl
  rw [fn]
  exact inBlock (Derives.check h (by decide) r.key s) default

def lower (p : Check.Pending) :=
  Check.collect (Check.inUnit p.unit (Check.withSubst p.subst (Check.defineMono p)))

def item (r : Row) (e : Expr) := {r.fn with body := .mk [] e default}

def entry (r : Row) (e : Expr) (owner : Check.Ty) (subst : List (String × Check.Ty)) :
    Check.Pending := ⟨1,owner,r.key,item r e,subst⟩

def resultState (s : Check.St) (r : Row) (p : Check.Pending) (xs : List Event) :=
  carry {s with within := none,inMono := false,synthetic := false}
    (run r.key (active s r p) xs)

attribute [local cbv_opaque] Check.fnBlock run Std.HashMap.get? Check.Opaque.ofType resultState

theorem Valid.lower (h : Valid r e t xs) (owner sub) (s : Check.St)
    (sig : s.callables.get? r.key = some (.fn [.bool,.bool,r.n,r.x] r.ret))
    (recOn : s.record = true)
    (a : Check.Opaque.ofType r.first = .none) (b : Check.Opaque.ofType r.second = .none) :
    (Body.lower (entry r e owner sub)).run s =
      .ok (none,resultState s r (entry r e owner sub) xs) := by
  have runFn := h.fn (active s r (entry r e owner sub))
  unfold StateT.run at runFn
  have reset : s = {s with record := true} := by rw [← recOn]
  rw [reset] at runFn ⊢
  cbv
  rw [sig]
  cbv
  rw [a,b]
  erw [runFn]
  rfl

end Independence.Body
