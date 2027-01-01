import NativeFair

/-! A counterexample to one source-selected fair refinement. No search,
file access or parser. The claim already distinguishes a refuted clause
from an illegal mapped step and from global safety. -/
namespace F0.V11.Compiled.FairViolation

open Surface (Graph)
open FairRefineStatementV11 (Claim Outcome Fairs describes pendingOf claim)

structure Evidence where
  binding : RefinementBinding
  source : List Instance
  target : List Instance
  clause : Nat
  broken : Instance
  path : Loop V

def listings (e : Evidence) : Fairs := ⟨[(e.binding.slot, .selected e.target)], e.source, []⟩

def outcome (e : Evidence) : Outcome := .refuted e.binding.slot e.clause e.path

/-- A refutation decides no temporal property. A shared source fairness
setting also stays open when it still governs undecided properties. -/
def omitted (asked : List (Occurrence × AskedT)) (e : Evidence) : List SourceDraft.Setting :=
  match asked with
  | [] => []
  | (k, _) :: _ =>
    let fs := e.source.head?.toList.map fun x => ("fairness", x.at_.position)
    SourceDraft.orderedOmissions [("properties", k.position)] fs

def scope (asked : List (Occurrence × AskedT)) (e : Evidence) :=
  StepStatementV11.scopeOf (omitted asked e)

def check {g : Graph} {m} (r : NativeFair.Reading g m) (e : Evidence) : Except FairMap.Reason Unit :=
  if decide (r.binding = e.binding) = false then .error .binding
  else if decide (e.target[e.clause]? = some e.broken) = false then .error .clauses
  else if describes g m (scope r.time.standings e) [] none [(e.binding.slot, .fair)]
      (listings e) r.time.standings r.context.program.scope (outcome e) = false then .error .scope
  else if (pendingOf g m (outcome e)).isEmpty = false then .error .pending
  else if brokenF r.context e.binding.slot e.clause e.path = false then .error .fairProof
  else .ok ()

theorem check_sound {g m} {r : NativeFair.Reading g m} {e : Evidence}
    (ok : check r e = .ok ()) :
    FairMap.binding g m = .ok e.binding ∧ e.target[e.clause]? = some e.broken ∧
    Claim g m (scope r.time.standings e) [] none [(e.binding.slot, .fair)]
      (listings e) [] r.time.standings (.refuted e.binding.slot e.clause e.path) := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i link
  split at ok <;> try contradiction
  rename_i clause
  split at ok <;> try contradiction
  rename_i desc
  split at ok <;> try contradiction
  rename_i pending
  split at ok <;> try contradiction
  rename_i bad
  simp only [Bool.not_eq_false, decide_eq_true_eq] at link clause
  simp only [Bool.not_eq_false] at desc pending bad
  have witness : ViolationF g m r.context.program.scope e.binding.slot e.clause e.path :=
    violationF ⟨r.loaded, rfl⟩ bad
  have result := claim desc witness
  rw [List.isEmpty_iff.mp pending] at result
  exact ⟨r.linked.trans (congrArg Except.ok link), clause, result⟩

end F0.V11.Compiled.FairViolation
