import RenameStatement
import V11RefineCert

/-!
# Replay the selected refinement requests with whole quantifiers

The state check starts from the compiled actions of the model. A selected
request has its own table for the map and the two actions of the spec.
Check each of these tables against the same raw starts and edges.
-/

namespace F0.V11.Rename.Eager

def request (r : Refined) : Refined := { r with table := compiled r.table }

def requestsOf (c : RefineContext) : RefineContext :=
  { c with refined := c.refined.map request }

/-- Keep the source route, selected requests and their original proofs.
For each selected request also require the eager refinement judgment. -/
def Mapped (g : Surface.Graph) (m : String) (s : SourceDraft.Scope)
    (ps : Option Listing) (rs : List (Occurrence × Standing))
    (names : List Grouping) (rest : List SourceDraft.Setting) : Prop :=
  Statement.Claim g m s (.refinement .finite ps rs) names rest ∧
    ∃ c, readR g m .finite = .ok c ∧
      ∀ r ∈ c.refined, (request r).Holds c.steps

theorem mapped {g m s ps rs names rest c scope} {all : Tree}
    (old : Statement.Claim g m s (.refinement .finite ps rs) names rest)
    (bound : BoundR g m .finite scope c)
    (starts : c.steps.context.base.starts.all all.has = true)
    (body : Clean c.steps.context.base all all)
    (first : opensAll (requestsOf c) = true)
    (proof : Refines (requestsOf c) all all) : Mapped g m s ps rs names rest := by
  refine ⟨old, c, bound.1, fun r m => ?_⟩
  exact holds_tree (c := requestsOf c) (inside starts body) first proof (request r)
    (List.mem_map.mpr ⟨r, m, rfl⟩)

/-- At a raw start a failed opening refutes the stronger statement.
A failure elsewhere in a closure need not be reachable. -/
theorem failedStart {g m c scope} (bound : BoundR g m .finite scope c)
    (bad : opensAll (requestsOf c) = false) {s ps rs names rest} :
    ¬ Mapped g m s ps rs names rest := by
  rintro ⟨_, d, e, holds⟩
  cases bound.1.symm.trans e
  have ok : opensAll (requestsOf c) = true := by
    apply List.all_eq_true.mpr
    intro r h
    obtain ⟨a, ma, rfl⟩ := List.mem_map.mp h
    exact List.all_eq_true.mpr fun v hv => Refined.opened_iff.mpr ((holds a ma).starts v hv)
  rw [bad] at ok
  cases ok

end F0.V11.Rename.Eager
