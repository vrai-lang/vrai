import B0Evidence
import Surface.Check.Model

/-! Structural B0 translation for the source contract. The executable
    runs the ordinary checker only. The independent grammar determines
    exclusions, even if type checking would subsequently fail. -/
namespace F0029.B0.V1
open Surface
set_option Elab.async false

def ordinary (g : Graph) (m : String) : Prop :=
  ∃ st, Check.checkModel g m false = .ok st

inductive Translation (g : Graph) (m : String) where
  | excluded (reason : Reason)
  | rejected
  | translated (reading : Reading) (core : Machine.Checked g m)

def translate (g : Graph) (m : String) : Translation g m :=
  match classify installed g m with
  | .excluded reason => .excluded reason
  | .ok q =>
    match Check.checkModel g m false, Machine.produce g m with
    | .ok _, some c => .translated q c
    | _, _ => .rejected

variable {g : Graph} {m : String} {q : Reading} {c : Machine.Checked g m}

/-- All evidence is indexed by the *same* input and executable result.
    The column layout, declarations, occurrences and slots are retained
    by the structural derivation, including repeated targets. -/
structure Derived (q : Reading) (c : Machine.Checked g m) : Prop where
  accepted : ordinary g m
  spec : SpecB0 g m q
  bounded : Within installed q
  produced : Machine.produce g m = some c
  origin : OriginAgreement q c.source
  requests : RequestAgreement q c.source
  typed : c.model.Typed c.source.plan.state.core

theorem derive (plain : ordinary g m) (spec : SpecB0 g m q) (room : Within installed q) :
    ∃ c : Machine.Checked g m, Derived q c := by
  obtain ⟨c,ok,origin,requests⟩ := produce_complete_of_source spec (installed_language room)
  exact ⟨c,plain,spec,room,ok,origin,requests,c.typed⟩

theorem translate_iff : translate g m = .translated q c ↔ Derived q c := by
  constructor
  · unfold translate
    intro hit
    split at hit <;> try contradiction
    rename_i r ok
    split at hit <;> try contradiction
    rename_i st d plain prod
    cases hit
    obtain ⟨spec,room⟩ := classify_ok.mp ok
    obtain ⟨a,proof⟩ := derive ⟨_,plain⟩ spec room
    cases Option.some.inj (prod.symm.trans proof.produced)
    exact proof
  · intro h
    obtain ⟨_,ok⟩ := h.accepted
    rw [translate,classify_ok.mpr ⟨h.spec,h.bounded⟩,ok,h.produced]

theorem complete (plain : ordinary g m) (spec : SpecB0 g m q) (room : Within installed q) :
    ∃ c, translate g m = .translated q c := by
  obtain ⟨c,h⟩ := derive plain spec room
  exact ⟨c,translate_iff.mpr h⟩

theorem excluded (reason : Reason) :
    translate g m = .excluded reason ↔ FirstExclusion installed g m reason := by
  rw [← classify_excluded]
  unfold translate
  cases classify installed g m <;> cases Check.checkModel g m false <;>
    cases Machine.produce g m <;> simp

/-- A failure inside the budget is exactly an ordinary checker rejection. -/
theorem rejected (eligible : Eligible installed g m) :
    translate g m = .rejected ↔ ¬ ordinary g m := by
  obtain ⟨q,spec,room⟩ := eligible
  constructor
  · intro fail ok
    obtain ⟨_,hit⟩ := complete ok spec room
    rw [hit] at fail
    contradiction
  · intro bad
    rw [translate,classify_ok.mpr ⟨spec,room⟩]
    cases ok : Check.checkModel g m false with
    | error => rfl
    | ok st => exact (bad ⟨st,ok⟩).elim

run_cmd Induction.audit ``translate_iff
run_cmd Induction.audit ``complete
run_cmd Induction.audit ``excluded
run_cmd Induction.audit ``rejected
#print axioms translate_iff
#print axioms complete
#print axioms rejected
end F0029.B0.V1
