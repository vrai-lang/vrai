import SpecializationChainIndependence

/-! The shared bound tables are first-write tables. For literal endpoints
the read is the integer after applying the stored exclusive-upper flag.
Its spelling, unit and span are allowed to differ. -/
namespace Independence.General
open Surface Check

set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.maxSteps 250
set_option cbv.warning false

structure Endpoint where
  literal : Int
  span : Span
  exclusive : Bool

def Endpoint.expr (b : Endpoint) : Expr := .mk (.int b.literal) b.span

def Endpoint.number (b : Endpoint) := if b.exclusive then b.literal - 1 else b.literal

def Endpoint.key (b : Endpoint) := toString b.number

def Endpoint.Fits (b : Endpoint) :=
  b.exclusive = true → boundPred? b.literal = some (b.literal - 1)

abbrev Entry := Expr × Nat × Bool

def effective : Entry → Option Int
  | (.mk (.int n) _,_,exclusive) => some (if exclusive then n-1 else n)
  | _ => none

def write (s : St) (b : Endpoint) : St :=
  { s with
    typed := s.typed.push (s.units[s.cur]!.path,b.span,.int)
    tyAt := s.tyAt.insert (s.cur,b.span.lo,b.span.hi) .int
    boundNames := if s.boundNames.contains b.key then s.boundNames else s.boundNames.insert b.key b.key
    boundExprs := if s.boundExprs.contains b.key then s.boundExprs
                  else s.boundExprs.insert b.key (b.expr,s.cur,b.exclusive) }

structure Ordinary (s : St) : Prop where
  record : s.record = true
  plain : s.inMono = false
  synthetic : s.synthetic = false
  literals : ∀ k v, s.tyAt.get? k = some v → v = .int

theorem Ordinary.write (h : Ordinary s) (b : Endpoint) : Ordinary (General.write s b) := by
  refine ⟨h.record,h.plain,h.synthetic,?_⟩
  intro k v
  simp only [General.write,Std.HashMap.get?_insert]
  split
  · exact fun e => (Option.some.inj e).symm
  · exact h.literals k v

def visitInt (s : St) (sp : Span) : St :=
  {s with typed := s.typed.push (s.units[s.cur]!.path,sp,.int)
          tyAt := s.tyAt.insert (s.cur,sp.lo,sp.hi) .int}

private theorem lit (h : Ordinary s) (n : Int) (sp : Span) (d : Nat) :
    (exprAt (d+3) (.mk (.int n) sp) (some .int)).run s =
      .ok ({ty := .int, lit := some n},visitInt s sp) := by
  rw [exprAt.eq_def]
  refine Chain.afterRun (v := {ty := .int, lit := some n}) (z := visitInt s sp) ?_ ?_
  · rw [exprInnerAt.eq_def]
    refine Chain.afterRun (v := {ty := .int, lit := some n}) (z := s) rfl ?_
    simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind,h.record,h.plain,h.synthetic,
      Bool.false_or,Bool.true_and,Bool.not_false,Expr.sp,↓reduceIte,Bool.false_eq_true,unit,visitInt]
    cases eq : s.tyAt.get? (s.cur,sp.lo,sp.hi) with
    | none => rfl
    | some v => obtain rfl := h.literals _ _ eq; rfl
  · simp only [expectedV,visitInt,h.record,
      h.plain,h.synthetic]
    rfl

theorem catch_ok {α} {m : Check.M α} {s t : Check.St} {a : α} (handler : Check.Diag → Check.M α)
    (ok : m.run s = .ok (a,t)) : (tryCatch m handler).run s = .ok (a,t) := by
  change tryCatchThe Check.Diag (m.run s) (fun d => (handler d).run s) = _
  rw [ok]
  rfl

theorem endpoint (h : Ordinary s) (b : Endpoint) (safe : b.Fits) (d : Nat) :
    (boundConstAt (d+4) b.expr b.exclusive).run s = .ok (b.key,write s b) := by
  rw [boundConstAt.eq_def]
  have inner : (withBody (freshBody (.const false)) (exprAt (d+3) b.expr (some .int))).run s =
      .ok ({ty := .int, lit := some b.literal},visitInt s b.span) := by
    simp only [withBody,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_modify]
    have h' : Ordinary {s with body := freshBody (.const false)} :=
      ⟨h.record,h.plain,h.synthetic,h.literals⟩
    unfold Endpoint.expr
    rw [catch_ok _ (lit h' b.literal b.span d)]
    rfl
  refine Chain.afterRun inner ?_
  refine Chain.afterRun (v := toString b.literal) (z := visitInt s b.span) rfl ?_
  rcases b with ⟨n,sp,exc⟩
  cases exc
  · rfl
  · have e : boundPred? n = some (n-1) := safe rfl
    dsimp only [Option.bind,↓reduceIte]
    rw [e]
    rfl

end Independence.General
