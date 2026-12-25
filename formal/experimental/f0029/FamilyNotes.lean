import FamilyInvoke

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check

abbrev Site := Nat × Nat × Nat

/-- Extensional view of the three annotation tables used by the translator. -/
structure Notes where
  ty : Site → Option Ty
  res : Site → Option Res
  pat : Site → Option Ty

def notes (l : Log) : Notes := ⟨l.types.get?,l.resolutions.get?,l.patterns.get?⟩

def writeAt {α : Type} (m : Site → Option α) (p : Span) (v : α) (x : Site) :=
  if slot p == x then some v else m x

def Notes.save (a : Notes) (p : Span) (t : Ty) := {a with ty := writeAt a.ty p t}
def Notes.use (a : Notes) (p : Span) (r : Res) := {a with res := writeAt a.res p r}
def Notes.bind (a : Notes) (p : Span) (t : Ty) := {a with pat := writeAt a.pat p t}

theorem notes_save (s l p t) : notes (saves s l p t) = (notes l).save p t := by
  simp [notes,saves,Notes.save,funext_iff,writeAt,Std.HashMap.getElem?_insert]

theorem notes_use (l p r) : notes (uses l p r) = (notes l).use p r := by
  simp [notes,uses,Notes.use,funext_iff,writeAt,Std.HashMap.getElem?_insert]

theorem notes_bind (l : Log) (p t) : notes (l.pattern p t) = (notes l).bind p t := by
  simp [notes,Log.pattern,Notes.bind,funext_iff,writeAt,Std.HashMap.getElem?_insert]

theorem notes_edge (l : Log) (k m b) : notes (l.edge k m b) = notes l := rfl

theorem notes_ensure (l : Log) (i) : notes (l.ensure i) = notes l := by
  unfold Log.ensure
  split <;> rfl

theorem notes_sent (l : Log) (k o m) :
    notes (l.sent k o m) = (notes l).use m.span (.fn (methodName o m)) := by
  rw [Log.sent,notes_edge,notes_use]

/-- A derivation without a summary still proves checker acceptance. It
cannot supply annotations to a downstream translation proof. -/
abbrev Summary := Option (Notes → Notes)

def sequence (a b : Summary) : Summary := do
  let f ← a
  let g ← b
  return g ∘ f

def Tracks (a : Summary) (l u : Log) : Prop :=
  ∀ f, a = some f → notes u = f (notes l)

theorem Tracks.thenDo {a b l m u} (x : Tracks a l m) (y : Tracks b m u) :
    Tracks (sequence a b) l u := by
  intro f eq
  cases a <;> cases b <;> simp [sequence] at eq
  subst f
  rw [y _ rfl,x _ rfl]
  rfl

theorem tracked {l u} {f : Notes → Notes} (eq : notes u = f (notes l)) :
    Tracks (some f) l u := by
  intro g h
  cases h
  exact eq

/-- Keep the unannotated constructor available to other instance proofs. -/
def WithNotes (a : Summary) (l u : Log) (P : Prop) : Prop :=
  match a with
  | none => P
  | some f => notes u = f (notes l) ∧ P

theorem withNotes {a l u P} : WithNotes a l u P ↔ Tracks a l u ∧ P := by
  cases a <;> simp [WithNotes,Tracks]

run_cmd Induction.audit ``Tracks.thenDo
end F0029.Family.Decl
