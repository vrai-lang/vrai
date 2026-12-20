import Surface.Syntax

/-!
# Source identities

Names for the occurrences a finite safety request is about, taken from the parsed input
before any selection, resolution or translation. The independent source semantics and the
scope classifier both speak in these terms, so a result about one occurrence can be
checked against the other without consulting translator output.

Only source identities, occurrences and physical slots live here. Observation types belong
to the semantics. Positions are zero based. An entry position counts every entry of the model, whatever its
kind. A request index counts the elements of one list entry, so two equal requests in one
list have different indices.
-/

namespace Scope
open Surface

/-- Equality of spans, for observation types that decide equality. -/
instance decEqSpan : DecidableEq Span := fun a b =>
  if h : a.lo = b.lo ∧ a.hi = b.hi then isTrue (by cases a; cases b; simp_all)
  else isFalse (by intro e; subst e; simp at h)

/-- A source unit. The fragment has one: the entry file. -/
structure UnitId where
  path : String
  deriving Repr, BEq

/-- One model of a unit, named as the command line names it. -/
structure ModelId where
  unit : UnitId
  name : String
  deriving Repr, BEq

inductive RequestList where
  | assumptions
  | invariants
  deriving Repr, BEq, DecidableEq

/-- One requested occurrence: the list it is in, its zero-based index there, the position of
the list entry, and the written expression. Duplicates are separate occurrences. -/
structure RequestOcc where
  list : RequestList
  entry : Nat
  index : Nat
  expr : Expr

/-- `owner::member` for a two-segment path, the bare name for a one-segment path. -/
def RequestOcc.key (r : RequestOcc) : List String :=
  match r.expr with
  | .mk (.path p) _ => p.segments.map (·.text)
  | _ => []

def RequestOcc.span (r : RequestOcc) : Span :=
  match r.expr with
  | .mk _ s => s

/-- A model `const` binding, by entry position. Unused bindings are kept. -/
structure BindingOcc where
  entry : Nat
  name : Ident
  value : Expr

/-- An atom domain entry, by entry position. -/
structure DomainOcc where
  entry : Nat
  name : Ident
  labels : List Ident
  span : Span

/-- The deadlock policy. Absence is the default, true, and has no source span. -/
inductive DeadlockPolicy where
  | absent
  | explicit (entry : Nat) (value : Bool) (span : Span)

def DeadlockPolicy.enabled : DeadlockPolicy → Bool
  | .absent => true
  | .explicit _ b _ => b

/-- A generated range check: a bounded type written in a state field, or in the payload of
a variant the field names, by field position and its position among that field's bounds. All generated checks share physical slot 0. -/
structure GeneratedOcc where
  field : Nat
  name : Ident
  site : Nat
  span : Span

/-- Any other entry, kept explicit so that a setting is never discarded silently. -/
structure OtherOcc where
  entry : Nat
  item : ModelEntry

/-- A predicate slot by source identity: the generated range check, or one invariant
occurrence by its index in the `invariants` list. -/
inductive Slot where
  | generated
  | request (index : Nat)
  deriving Repr, BEq, DecidableEq

/-- Physical slots. Every generated check shares slot 0, which exists when the state
struct writes any bound. Invariant occurrence `i` is slot `i`, shifted by one when slot 0
exists. Duplicates keep separate slots. -/
def Slot.physical (bounded : Bool) : Slot → Nat
  | .generated => 0
  | .request i => (if bounded then 1 else 0) + i

/-- Every slot of one selection, in physical order. -/
def slots (generated : List GeneratedOcc) (invariants : List RequestOcc) : List Slot :=
  (if generated.isEmpty then [] else [.generated]) ++ invariants.map (.request ·.index)

end Scope
