import SpecializationGeneralAgreement

/-! Construct source typing evidence from raw selector expressions. The
scanner does not call the production checker or read its tables. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

namespace Infer
open Independence.Body Chain

/-- Evidence obtained while following the raw else spine. The ending
block is transparent to the production checker. -/
structure Spine (e : Expr) where
  arms : List Chain.Arm
  last : Expr
  tail : Expr
  terminal : End last tail
  source : e = chain arms last

def spine : Nat → (e : Expr) → Option (Spine e)
  | 0, _ => none
  | _+1, .mk (.path p) sp => some ⟨[],.mk (.path p) sp,.mk (.path p) sp,.path,rfl⟩
  | _+1, .mk (.bool b) sp => some ⟨[],.mk (.bool b) sp,.mk (.bool b) sp,.bool,rfl⟩
  | _+1, .mk (.block (.mk [] b bs)) sp => some ⟨[],.mk (.block (.mk [] b bs)) sp,b,.block,rfl⟩
  | n+1, .mk (.if_ g (.mk [] b bs) (some rest)) sp => do
    let tail ← spine n rest
    let a : Chain.Arm := ⟨g,b,bs,sp⟩
    return ⟨a :: tail.arms,tail.last,tail.tail,tail.terminal,congrArg a.wrap tail.source⟩
  | _, _ => none

def probe : (n : Nat) → (e : Expr) → Option (PLift (Probe n e))
  | 0, _ => none
  | _+1, .mk (.path ⟨[_],_⟩) _ => some ⟨.path⟩
  | _+1, .mk (.bool _) _ => some ⟨.flag⟩
  | n+1, .mk (.block (.mk [] b _)) _ => do
    let p ← probe n b
    return ⟨.block p.down⟩
  | n+1, .mk (.if_ _ (.mk [] b _) (some rest)) _ => do
    let p ← probe n b
    let q ← probe n rest
    return ⟨.branch p.down q.down⟩
  | _, _ => none

structure Result (Γ : Scopes) (d : Nat) (w : Selector.Arg) (e : Expr) where
  ty : Ty
  events : List Event
  sound : Types Γ d e w.type ty events

structure Coercion (t : Ty) (w : Selector.Arg) where
  ty : Ty
  wanted : Option Ty
  sound : Accept t w.type ty wanted

def convert (t : Ty) (w : Selector.Arg) : Option (Coercion t w) :=
  if h : t == w.type then
    some ⟨t,none,by rw [beq_iff_eq.mp h]; exact .same w.ground⟩
  else
    match t,w with
    | .nat,.int => some ⟨.nat,none,.wider⟩
    | .int,.nat => some ⟨.nat,some .nat,.number⟩
    | .set .int,.setNat => some ⟨.set .nat,some (.set .nat),.elements⟩
    | _,_ => none

def path (Γ : Scopes) (d : Nat) (w : Selector.Arg) (x : Ident) (p sp : Span) :
    Option (Result Γ (d+4) w (.mk (.path ⟨[x],p⟩) sp)) := do
  match h : bound Γ x.text with
  | some (t,.none) =>
    let c ← convert t w
    return ⟨c.ty,[.read p x.text,.value sp t c.wanted],.base (.path x p sp h c.sound)⟩
  | _ => none

end Infer

end Independence.General
