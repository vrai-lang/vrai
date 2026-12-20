import FamilyBounds
import Induction

/- Production range entries keep the first expression at a canonical key.
For an exclusive upper bound the expression still denotes the original
endpoint, even when its key is the inclusive predecessor. -/
namespace F0029.Instance.Ranges
open _root_.Surface _root_.Surface.Check Family.Decl
set_option maxHeartbeats 600000
set_option Elab.async false

def previous (s : St) (n : Int) (p : Span) : St :=
  let k := toString (n - 1)
  {noteInt s p with
    boundNames := if s.boundNames.contains k then s.boundNames else s.boundNames.insert k k
    boundExprs := if s.boundExprs.contains k then s.boundExprs
                  else s.boundExprs.insert k (boundLit n p,0,true)}

theorem previous_ready {s} (a : BoundReady s) (n p) : BoundReady (previous s n p) :=
  ⟨a.cur,a.record,a.mono,a.synth,(a.remembered n p).types⟩

private theorem pass {α β : Type} {x : α} {k : α → Except Diag β} :
    (Except.ok x >>= k) = k x := rfl

theorem exclusive {s} (a : BoundReady s) (n : Int) (p : Span) (d : Nat)
    (fits : boundPred? n = some (n - 1)) :
    (boundConstAt (d+4) (boundLit n p) true).run s = .ok (toString (n-1),previous s n p) := by
  let b := freshBody (.const false)
  have act := bound_value (s := {s with body := b})
    ⟨a.cur,a.record,a.mono,a.synth,a.types⟩ n p d
  have run : (withBody b (exprAt (d+3) (boundLit n p) (some .int))).run s =
      .ok ({ty := .int,lit := some n},noteInt s p) := by
    have tr (f : Check.M V) k (t : St) :
        (tryCatch f k).run t = tryCatch (f.run t) (fun d => (k d).run t) := rfl
    simp only [withBody,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,tr,act]
    rfl
  have c : (canon (boundLit n p)).run (noteInt s p) = .ok (toString n,noteInt s p) := by
    unfold canon
    rw [show checkDepth = 99999 + 1 by rfl,canon.go.eq_def]
    rfl
  rw [boundConstAt,StateT.run_bind,run,pass,StateT.run_bind,c,pass]
  simp only [↓reduceIte,Option.bind_some, fits,StateT.run_bind,StateT.run_modify,
    pure_bind,previous,noteInt,a.cur]
  rfl

structure Literal where
  lo : Int
  hi : Int
  lower : Span
  upper : Span
  inclusive : Bool
  span : Span

namespace Literal
variable (r : Literal)

def expr : TypeExpr :=
  .mk (.range (boundLit r.lo r.lower) (boundLit r.hi r.upper) r.inclusive) r.span

def valid := r.inclusive = false → boundPred? r.hi = some (r.hi - 1)
def type := Ty.range (toString r.lo) (toString (if r.inclusive then r.hi else r.hi - 1))

def apply (s : St) :=
  let t := remember s r.lo r.lower
  if r.inclusive then remember t r.hi r.upper else previous t r.hi r.upper

theorem ready {s} (a : BoundReady s) : BoundReady (r.apply s) := by
  unfold apply
  split
  · exact (a.remembered _ _).remembered _ _
  · exact previous_ready (a.remembered _ _) _ _

theorem checked {s} (a : BoundReady s) (ok : r.valid) (d : Nat) :
    (tyAt (d+5) r.expr).run s = .ok (r.type,r.apply s) := by
  unfold expr type apply
  rw [tyAt]
  dsimp only
  rw [StateT.run_bind,bound_run a _ _ d,pass,StateT.run_bind]
  cases h : r.inclusive
  · rw [Bool.not_false,exclusive (a.remembered _ _) _ _ d (ok h)]
    rfl
  · rw [Bool.not_true,bound_run (a.remembered _ _) _ _ d]
    rfl

end Literal
#print axioms Literal.checked
run_cmd Induction.audit ``Literal.checked
end F0029.Instance.Ranges
