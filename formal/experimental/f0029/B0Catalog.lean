import B0Language
import ScopeFirst

/-! The B0 source rules generate an ordered catalog, in dependency order.
    Scope.FirstRefusal is a logical split of the list with no earlier refusal.
    The executable interpreter below instead walks the rules directly. -/
namespace F0029.B0
open Surface

inductive Budget where
  | layout | resolver | block | inspection | evaluation | translation | typeCheck | packet
  deriving DecidableEq, Repr

inductive Cause where
  | entry | declarations | selection | inlineModel | record | implementation
  | name (text : String) | duplicate (text : String) | fieldType | settings
  | reference | missingMethod (name : String) | signature | body | assignment
  | unknownField (name : String) | missingField (name : String)
  | literalRequired | expression | requests | deadlock | recordingConflict
  | limit (resource : Budget) (required available : Nat)
  deriving DecidableEq, Repr

/-- None denotes the graph boundary. All other sites are in the single entry file. -/
structure Reason where
  cause : Cause
  site : Option Span
  deriving BEq, Repr

structure Test where
  pass : Bool
  reason : Reason

/-- A malformed production can stop before a subtree exists. Otherwise the
    guards on that production and the child productions must all hold. -/
inductive Rules (α : Type) where
  | done (value : α)
  | stop (why : Reason)
  | check (test : Test) (rest : Rules α)

inductive Result (α : Type) where
  | ok (value : α)
  | excluded (why : Reason)

namespace Rules

def thenDo (f : α → Rules β) : Rules α → Rules β
  | .done a => f a
  | .stop r => .stop r
  | .check t rest => .check t (thenDo f rest)

instance : Monad Rules where
  pure := .done
  bind x f := thenDo f x

def ensure (b : Bool) (why : Reason) : Rules Unit :=
  .check ⟨b,why⟩ (.done ())

def demand (x : Option α) (why : Reason) : Rules α :=
  match x with
  | some a => .done a
  | none => .stop why

inductive Yields : Rules α → α → Prop where
  | done : Yields (.done x) x
  | check : t.pass = true → Yields tail x → Yields (.check t tail) x

def run : Rules α → Result α
  | .done x => .ok x
  | .stop r => .excluded r
  | .check t rest => if t.pass then run rest else .excluded t.reason

def tests : Rules α → List Test
  | .done _ => []
  | .stop r => [⟨false,r⟩]
  | .check t rest => t :: tests rest

def catalog (q : Rules α) : Scope.Catalog Test Reason where
  occs := q.tests
  test t := if t.pass then none else some t.reason
  rank _ := 0
  ranks := 1
  bounded _ := Nat.zero_lt_one

theorem ok_iff {q : Rules α} : q.run = .ok x ↔ q.Yields x := by
  induction q with
  | done a => constructor <;> intro h <;> cases h <;> constructor
  | stop => constructor <;> intro h <;> cases h
  | check t q ih =>
    constructor
    · rw [run]
      split
      · exact fun h => .check (by assumption) (ih.mp h)
      · intro h; cases h
    · intro proof
      cases proof with | check ht h =>
        simp [run, ht, ih.mpr h]

theorem bind_iff {q : Rules α} {f : α → Rules β} :
    (q >>= f).Yields y ↔ ∃ x, q.Yields x ∧ (f x).Yields y := by
  change (thenDo f q).Yields y ↔ _
  induction q with
  | done a =>
    constructor
    · exact fun h => ⟨a,.done,h⟩
    · rintro ⟨_,ok,h⟩; cases ok; exact h
  | stop =>
    simp only [thenDo]
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | check t q ih =>
    rw [thenDo]
    constructor
    · intro proof
      cases proof with | check ht h =>
        obtain ⟨x,hx,hf⟩ := ih.mp h
        exact ⟨x,.check ht hx,hf⟩
    · rintro ⟨x,h,hf⟩
      cases h with | check ht hx => exact .check ht (ih.mpr ⟨x,hx,hf⟩)

theorem excluded_iff {q : Rules α} :
    q.run = .excluded r ↔ Scope.FirstRefusal q.catalog r := by
  rw [← Scope.first_iff]
  have first (p : Rules α) : Scope.first p.catalog =
      p.tests.findSome? (fun t => if t.pass then none else some t.reason) := by
    have rank : Scope.atRank p.catalog 0 =
        fun t => if t.pass then none else some t.reason := by
      funext t
      cases h : t.pass <;> simp [Scope.atRank, catalog, h]
    unfold Scope.first
    change Scope.scanFrom p.catalog 0 (0+1) = _
    rw [Scope.scanFrom, rank]
    rw [show p.catalog.occs = p.tests from rfl]
    cases p.tests.findSome? (fun t => if t.pass then none else some t.reason) <;> rfl
  rw [first]
  induction q with
  | done => simp [run, tests]
  | stop => simp [run, tests]
  | check t q ih =>
    cases h : t.pass <;> simp [run, tests, h, ih]

end Rules
end F0029.B0
