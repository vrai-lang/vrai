import ComposeStatementV11

/-!
# A claim without the test expectation

Unsigned. A model may say what a test run of it should find: `expect = ok`, `deadlock` or `empty_init`. That sets
nothing that a check reads, so `admit` leaves it unjudged and another v1.1 statement may claim the rest of the
model. Such a claim is this one. It names the graph, the model, each setting that was dropped unjudged with its
place in the source and the reason, and the statement about everything else. The scope of that statement lists the
setting, so the claim is projected, never full.

Nothing here says that a test run finds what was expected.
-/

namespace OmissionStatementV11
open Surface F0.V11
open SourceDraft (Setting Scope)

inductive Reason where
  /-- The setting only says what a test run should find. -/
  | testExpectation (expected : Expectation)
  deriving DecidableEq, Repr

structure Omission where
  /-- The name, and the position after linking. -/
  setting : Setting
  reason : Reason
  deriving DecidableEq, Repr

/-- The test expectation of model `m` of the graph that a statement reads, at its place there. -/
def unjudged (read : Graph) (m : String) : List Omission :=
  match canonical read m with
  | .ok (_, _, _, es) => (F0.V11.testExpectation es).toList.map fun (i, x) => ⟨("expect", i), .testExpectation x⟩
  | .error _ => []

/-- The graph that a statement about `g` reads, and where a place of it is in the source. -/
inductive Reads (g : Graph) (m : String) : Graph → (Setting → Option Setting) → Prop
  | source : Reads g m g some
  | composed {n} (h : Compose.compose g m = .ok n) : Reads g m n.graph (ComposeStatementV11.omissionAt n)
  | imported {f n} (h : Import.flatten g m = .ok f) (k : Compose.compose f.graph m = .ok n) :
      Reads g m n.graph (ComposeStatementV11.omissionAt n)

/-- Every unjudged setting of `read`, at its place in the source. -/
def placed (read : Graph) (m : String) (place : Setting → Option Setting) : Option (List Omission) :=
  (unjudged read m).mapM fun o => (place o.setting).map fun s => { o with setting := s }

structure Claim (g : Graph) (m : String) (omissions : List Omission) (scope : Scope) (statement : Prop) : Prop where
  source : ∃ read place, Reads g m read place ∧ placed read m place = some omissions
  nonempty : omissions ≠ []
  listed : ∀ o ∈ omissions, o.setting ∈ scope.omitted
  holds : statement

/-- What the source must be asked before a statement is such a claim. The kernel evaluates it. -/
def describes (read : Graph) (m : String) (place : Setting → Option Setting) (omissions : List Omission)
    (scope : Scope) : Bool :=
  decide (placed read m place = .some omissions) && !omissions.isEmpty &&
    omissions.all fun o => decide (o.setting ∈ scope.omitted)

theorem claim {g m omissions scope statement read place} (r : Reads g m read place)
    (d : describes read m place omissions scope = true) (v : statement) : Claim g m omissions scope statement := by
  simp only [describes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at d
  obtain ⟨⟨found, nonempty⟩, listed⟩ := d
  refine ⟨⟨read, place, r, found⟩, ?_, listed, v⟩
  rintro rfl
  cases nonempty

/-- Such a claim is never full. -/
theorem never_full {g m omissions scope statement} (h : Claim g m omissions scope statement) : scope ≠ .Full := by
  rintro rfl
  obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ h.nonempty
  exact absurd (h.listed o ho) (by simp [SourceDraft.Scope.omitted])

end OmissionStatementV11
