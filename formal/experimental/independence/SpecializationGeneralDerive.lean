import SpecializationGeneralSyntax

/-! Search for a selector derivation. Branch types are collected across
the full guard chain before checking the join and recording suffixes. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

namespace Infer
open Independence.Body Chain

abbrev Search := (Γ : Scopes) → (d : Nat) → (w : Selector.Arg) → (e : Expr) →
  Option (Result Γ d w e)

structure Arms (Γ : Scopes) (d : Nat) (w : Selector.Arg) (as_ : List Chain.Arm) where
  types : List Ty
  events : List Event
  sound : Branches Γ d w.type as_ types events

def arms (go : Search) (Γ : Scopes) (d : Nat) (w : Selector.Arg) :
    (as_ : List Chain.Arm) → Option (Arms Γ d w as_)
  | [] => some ⟨[],[],.nil⟩
  | a :: rest => do
    let g ← go Γ (d+1) .bool a.guard
    if h : g.ty == .bool then
      let b ← go ([] :: Γ) d w a.body
      let more ← arms go Γ d w rest
      let typed : Types Γ (d+1) a.guard .bool .bool g.events :=
        by have ok := g.sound; rw [beq_iff_eq.mp h] at ok; exact ok
      return ⟨b.ty :: more.types,g.events ++ b.events ++ more.events,
        .cons typed b.sound more.sound⟩
    else none

def group (go : Search) (Γ : Scopes) (d : Nat) (w : Selector.Arg)
    (a : Chain.Arm) (e : Expr) : Option (Result Γ (d+5) w (a.wrap e)) := do
  let rest ← spine checkDepth e
  if room : rest.arms.length + 2 ≤ checkDepth then
    let p ← probe checkDepth a.body
    let list ← arms go Γ d w (a :: rest.arms)
    let fin ← go Γ (d+1) w rest.tail
    match shape : list.types with
    | [] => none
    | t :: ts =>
      if join : joined t ts fin.ty == w.type then
        let bs : Branches Γ d w.type (a :: rest.arms) (t :: ts) list.events :=
          shape ▸ list.sound
        return ⟨w.type,list.events ++ fin.events ++ suffixes (rest.arms.map Chain.Arm.span) w.type
          ++ [.value a.span w.type none],by
            rw (occs := .pos [1]) [rest.source]
            exact Types.group rest.terminal room p.down bs fin.sound w.ground (beq_iff_eq.mp join)⟩
      else none
  else none

def noConversion (t : Ty) (w : Selector.Arg) : Option (PLift (Accept t w.type t none)) :=
  if h : t == w.type then
    some ⟨by rw [beq_iff_eq.mp h]; exact .same w.ground⟩
  else
    match t,w with
    | .nat,.int => some ⟨.wider⟩
    | _,_ => none

/-- The search budget decreases independently of the production expression
depth. Every successful branch also proves the precise production bound. -/
def derive : Nat → Search
  | 0 => fun _ _ _ _ => none
  | n+1 => fun Γ d w e =>
    match d,w,e with
    | d+4,w,.mk (.path ⟨[x],p⟩) sp => path Γ d w x p sp
    | _+3,.bool,.mk (.bool b) sp => some ⟨.bool,[.value sp .bool none],.base (.flag b sp)⟩
    | d+4,w,.mk (.block (.mk [] b bs)) sp => do
      let child ← derive n ([] :: Γ) d w b
      let ok ← noConversion child.ty w
      return ⟨child.ty,child.events ++ [.value sp child.ty none],
        .block bs sp ok.down child.sound⟩
    | d+5,w,.mk (.if_ g (.mk [] b bs) (some rest)) sp =>
      group (derive n) Γ d w ⟨g,b,bs,sp⟩ rest
    | _,_,_ => none

theorem derives {Γ d w e} (h : (derive n Γ d w e).isSome = true) :
    ∃ t xs, Types Γ d e w.type t xs := by
  obtain ⟨v,_⟩ := Option.isSome_iff_exists.mp h
  exact ⟨v.ty,v.events,v.sound⟩

end Infer

end Independence.General
