import RenameEntry
import RefineStatementV11

/-!
# Experimental source claim with a symbolic symmetry proof

Keep the original claim, including its route, step listing and outstanding
requests. The additional evidence covers one setting, in its exact position.
There is no claim here about the size of the state space or a Rust run.
-/

namespace F0.V11.Rename.Statement
open SourceDraft (Scope Setting)
open Surface (Graph)

inductive Basis where
  | states
  | steps (properties : Option Listing)
  | refinement (route : Route) (properties : Option Listing)
      (requests : List (Occurrence × Standing))

/-- No constraints in this experiment. The pending lists are computed by
the previous statements, including on a route that selects no requests. -/
def Original (g : Graph) (m : String) (s : Scope) : Basis → Prop
  | .states => SourceStatementV11.Claim g m s [] (SourceStatementV11.pendingOf g m) .safe
  | .steps ps => StepStatementV11.Claim g m s [] ps (SourceStatementV11.pendingOf g m) .safe
  | .refinement r ps rs => RefineStatementV11.Claim g m r s [] ps rs
      (RefineStatementV11.pendingOf g m r .safe) .safe

structure Prior (g : Graph) (m : String) where
  scope : Scope
  basis : Basis
  proof : Original g m scope basis

variable {g : Graph} {m : String} {s : Scope} {ps : Option Listing} {r : Route}
  {rs : List (Occurrence × Standing)} {names : List Grouping} {rest : List Setting}

def states (h : SourceStatementV11.Claim g m s [] (SourceStatementV11.pendingOf g m) .safe) :
    Prior g m := ⟨s, .states, h⟩

def steps (h : StepStatementV11.Claim g m s [] ps (SourceStatementV11.pendingOf g m) .safe) :
    Prior g m := ⟨s, .steps ps, h⟩

def refinement (h : RefineStatementV11.Claim g m r s [] ps rs
    (RefineStatementV11.pendingOf g m r .safe) .safe) : Prior g m :=
  ⟨s, .refinement r ps rs, h⟩

def selected (g : Graph) (m : String) : List (Occurrence × Standing) :=
  match placed g m .finite with
  | .ok xs => xs.map (RefineStatementV11.Obligation.brief ·.1)
  | .error _ => []

def finiteScope (g : Graph) (m : String) : Scope :=
  let retained := match prepare g m with
    | .ok (plan, _) => RefineStatementV11.retained plan (selected g m)
        (RefineStatementV11.pendingOf g m .finite .safe)
    | .error _ => []
  StepStatementV11.scopeOf retained

def properties (g : Graph) (m : String) : Option Listing := do
  let (plan, _) ← (prepare g m).toOption
  (listing plan m).toOption.join

/-- Use the original source statement's own check for all the proposed
fields. A default on a failed read can never discharge this premise. -/
def finite {coverage}
    (ok : RefineStatementV11.describes g m .finite (finiteScope g m) []
      (properties g m) (selected g m) coverage .safe = true)
    (h : SafeR g m .finite coverage) : Prior g m :=
  refinement (RefineStatementV11.claim ok h)

def remaining (s : Scope) : List Setting :=
  s.omitted.filter (·.1 != "symmetry")

/-- A single setting can name several types. All of them must name the
same position, and that position must appear exactly once in the old scope. -/
def positions (s : Scope) : List Grouping → Bool
  | [] => false
  | a :: more =>
    decide (s.omitted.filter (·.1 == "symmetry") = [("symmetry", a.position)]) &&
      more.all (·.position == a.position)

structure Claim (g : Graph) (m : String) (s : Scope) (route : Basis)
    (names : List Grouping) (rest : List Setting) : Prop where
  original : Original g m s route
  startup : Eager.Startup g m
  symmetry : Eager.Checked g m names
  setting : positions s names = true
  other : rest = remaining s

theorem cover (old : Prior g m)
    (h : Eager.Checked g m names ∧ Eager.Startup g m)
    (atSource : positions old.scope names = true) :
    Claim g m old.scope old.basis names (remaining old.scope) :=
  ⟨old.proof, h.2, h.1, atSource, rfl⟩

theorem accounted {basis} (h : Claim g m s basis names rest) (x : Setting) :
    x ∈ s.omitted ↔ x ∈ rest ∨ ∃ a ∈ names, x = ("symmetry", a.position) := by
  have pos := h.setting
  cases names with
  | nil => cases pos
  | cons a more =>
    simp only [positions, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at pos
    have one : x ∈ s.omitted ∧ x.1 = "symmetry" ↔ x = ("symmetry", a.position) := by
      have e := congrArg (x ∈ ·) pos.1
      simpa using e
    rw [h.other, remaining, List.mem_filter]
    constructor
    · intro m
      by_cases e : x.1 = "symmetry"
      · exact .inr ⟨a, List.mem_cons_self, one.mp ⟨m, e⟩⟩
      · exact .inl ⟨m, by simp [e]⟩
    · rintro (⟨m, _⟩ | ⟨b, m, eq⟩)
      · exact m
      apply (one.mpr _).1
      rcases List.mem_cons.mp m with rfl | member
      · exact eq
      · rw [eq, pos.2 b member]

/-- There is only one setting list and one answer about what remains for
this original scope. A reordered or truncated list cannot certify it. -/
theorem fixed {b names' rest'} (h : Claim g m s b names rest) (k : Claim g m s b names' rest') :
    names = names' ∧ rest = rest' := by
  obtain ⟨_, _, e, a, _⟩ := h.symmetry
  obtain ⟨_, _, f, c, _⟩ := k.symmetry
  cases e.symm.trans f
  exact ⟨a.symm.trans c, h.other.trans k.other.symm⟩

end F0.V11.Rename.Statement
