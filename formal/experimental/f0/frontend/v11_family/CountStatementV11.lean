import NumberStatementV11
import StepStatementV11

/-!
# Steps, states and deadlock for every value of one constant

Unsigned and experimental. `StepStatementV11.Claim` covers the step properties of a model, for the one value that the source gives to a
constant. `CountClaim g m o x lo hi` says the same of every graph that differs from `g` only in the number that model `o` gives to `x`: each
integer from `lo` to `hi`. The constant may be the end of a range type, so this can be a claim about any number of processes.

It is a claim beside the others and changes none. The graphs are those of `NumberStatementV11.withNumber`, and the reader is `readS` with
its limits. The reader requires named ranges to be inhabited and refuses to enumerate a range
with more than `mostValues` = 16,777,216 values.
The claim names both ends of a nonempty interval of parameter values. It also says whether deadlock is checked, as
`FamilyStatementV11.FamilyClaim` does.
-/

namespace CountStatementV11
open Surface F0.V11 NumberStatementV11 StepStatementV11
open F0.Loading (Pending)
open SourceDraft (Setting Scope)

/-- The model loads, it checks deadlock or not as stated, no reachable state fails or has a gap, and every step satisfies the properties. -/
def SafeWith (g : Graph) (m : String) (scope : F0.Canonical.Coverage) (deadlock : Bool) : Prop :=
  ∃ s, BoundS g m scope s ∧ s.context.base.deadlock = deadlock ∧ s.Safe

/-- The safe claim of `StepStatementV11`, and whether deadlock is checked. -/
def ClaimWith (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (properties : Option Listing)
    (pending : List Pending) (deadlock : Bool) : Prop :=
  ∃ plan filters, Describes g m scope constraints properties pending plan filters ∧ SafeWith g m (coverageOf plan) deadlock

/-- For each number from `lo` to `hi`, model `m` is safe, steps included. The source gives `x` its value once, in model `o`. -/
structure CountClaim (g : Graph) (m o x : String) (lo hi : Int) (scope : Scope) (constraints : List Setting)
    (properties : Option Listing) (pending : List Pending) (deadlock : Bool) : Prop where
  natural : 0 ≤ lo
  inhabited : lo ≤ hi
  owned : ownerOf g m x = some o
  once : ∃ v, values g o x = [v]
  every : ∀ n, lo ≤ n → n ≤ hi → ClaimWith (withNumber g o x n) m scope constraints properties pending deadlock

theorem claim_of {g m scope ks ps pending dl} (h : ClaimWith g m scope ks ps pending dl) :
    StepStatementV11.Claim g m scope ks ps pending .safe := by
  obtain ⟨plan, fs, d, s, bound, _, safe⟩ := h
  exact ⟨plan, fs, d, s, bound, safe⟩

section
variable {g : Graph} {m o x : String} {lo hi : Int} {scope : Scope} {ks : List Setting} {ps : Option Listing} {pending : List Pending}
  {dl : Bool} {n : Int}

/-- For any number of the domain, today's claim. -/
theorem at_number (h : CountClaim g m o x lo hi scope ks ps pending dl) (low : lo ≤ n) (high : n ≤ hi) :
    StepStatementV11.Claim (withNumber g o x n) m scope ks ps pending .safe := claim_of (h.every n low high)

/-- Today's claim about the source as it is written, if its own number is in the domain. -/
theorem at_source {s} (h : CountClaim g m o x lo hi scope ks ps pending dl) (is : values g o x = [.mk (.int n) s])
    (low : lo ≤ n) (high : n ≤ hi) : StepStatementV11.Claim g m scope ks ps pending .safe := by
  have := at_number h low high
  rwa [withNumber_self is] at this

/-- No number of the domain has a failing state or a failing step, under any description. -/
theorem no_failure {scope' ks' ps' pending' out} (h : CountClaim g m o x lo hi scope ks ps pending dl) (low : lo ≤ n) (high : n ≤ hi)
    (other : StepStatementV11.Claim (withNumber g o x n) m scope' ks' ps' pending' out) : out = .safe :=
  claim_exclusive (at_number h low high) other

end

def fails : StepStatementV11.Outcome → Bool
  | .safe => false
  | _ => true

/-- If the source as it is written fails, then no claim holds about a domain with its number, however the source is described. -/
theorem refuted {g : Graph} {m o x : String} {lo hi n : Int} {s : Span} {scope : Scope} {ks : List Setting} {ps : Option Listing}
    {pending : List Pending} {out : StepStatementV11.Outcome} (is : values g o x = [.mk (.int n) s]) (low : lo ≤ n) (high : n ≤ hi)
    (bad : StepStatementV11.Claim g m scope ks ps pending out) (no : fails out = true) (scope' : Scope) (ks' : List Setting)
    (ps' : Option Listing) (pending' : List Pending) (dl : Bool) : ¬ CountClaim g m o x lo hi scope' ks' ps' pending' dl := fun h => by
  cases claim_exclusive (at_source h is low high) bad
  cases no

end CountStatementV11
