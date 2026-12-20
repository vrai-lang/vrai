import InstanceRangeKeys
import Pipeline.Surface.Tr.Model

/- Read the recorded source expression, not a numeral parsed from its
cache key. The exclusive flag is consumed exactly once by tyDom. -/
namespace F0029.Instance.Ranges
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false

structure LiteralAt (s : Check.St) (key : String) (n : Int) (exclusive : Bool) : Prop where
  hit : ∃ p, s.boundExprs.get? key = some (boundLit n p,0,exclusive) ∧
    s.tyAt.get? (0,p.lo,p.hi) = some .int ∧ s.wantAt.get? (0,p.lo,p.hi) = none
  ordinary : s.monoTy = {}
  noWant : s.monoWant = {}

variable {cx : Cx} {k : String} {n : Int} {b : Bool}

theorem term (h : LiteralAt cx.st k n b) (fuel : Nat) (Φ : FnTyEnv) (Γ : TyEnv) :
    trBound (fuel+3) Φ Γ cx k = .ok (Tm.intLit n,b) := by
  obtain ⟨⟨p,hit,ty,want⟩,mono,narrow⟩ := h
  let localCx := {cx with unit := 0,locals := [],self := none}
  have t : localCx.tyAtRec localCx.unit p = some .int := by
    simp only [localCx,Cx.tyAtRec,mono,ty]
    simp
  have w : localCx.wantAtRec localCx.unit p = none := by
    simp only [localCx,Cx.wantAtRec,narrow,want]
    simp
  have plain : bvAt localCx p = none := by rw [bvAt,t]; rfl
  have simple : tr (fuel+1) Φ Γ localCx (.mk (.int n) p) = .ok ⟨.int,Tm.intLit n⟩ := by
    rw [tr,w]
    simp only [plain]
    rfl
  have value : trAt (fuel+2) Φ Γ localCx .int (boundLit n p) = .ok (Tm.intLit n) := by
    unfold boundLit
    rw [trAt]
    dsimp only
    rw [simple]
    rfl
    all_goals simp
  rw [trBound,hit]
  dsimp only
  rw [value]
  rfl

def interval {Φ : FnTyEnv} {Γ : TyEnv} (lo hi : Int) (exclusive : Bool) :
    Tm Φ Γ (.set .int) :=
  let left := Tm.intLit (Φ := Φ) (Γ := Γ) lo
  let right := Tm.intLit (Φ := Φ) (Γ := Γ) hi
  let pair := if exclusive then exclBounds left right else (left,right)
  Tm.rangeSet pair.1 pair.2

structure Domain (s : Check.St) (l u : String) (lo hi : Int) (exclusive : Bool) : Prop where
  left : LiteralAt s l lo false
  right : LiteralAt s u hi exclusive

variable {l u : String} {lo hi : Int}

theorem domain (d : Domain cx.st l u lo hi b) (fuel : Nat) (Φ : FnTyEnv) (Γ : TyEnv) :
    tyDom (fuel+4) Φ Γ cx (.range l u) = .ok ⟨.set .int,interval lo hi b⟩ := by
  rw [tyDom]
  dsimp only
  rw [term (cx := cx) d.left]
  cases b <;> simp only [bind,Except.bind,term (cx := cx) d.right] <;> rfl

#print axioms domain
run_cmd Induction.audit ``domain
end F0029.Instance.Ranges
