import Surface.Syntax

/-! Experimental F0029. The only dependency here is the unresolved Surface AST.
    No checker results, layouts, recording tables, packet limits or target terms. -/
namespace F0029.B0
open Surface

inductive Term (n : Nat) where
  | lit (value : Bool)
  | read (column : Fin n)
  | neg (arg : Term n)
  | conj (left right : Term n)
  deriving Repr, DecidableEq

abbrev State (n : Nat) := Fin n → Bool

def eval (σ : State n) : Term n → Bool
  | .lit b => b
  | .read i => σ i
  | .neg a => !(eval σ a)
  | .conj a b => eval σ a && eval σ b

inductive Expected | boolean | unspecified
  deriving Repr, DecidableEq

/-- A direct field read gives its sibling an expected type. A Boolean literal,
    negation or conjunction does not. This is a source rule, before lookup. -/
def sibling : Expr → Expected
  | .mk (.field (.mk .selfValue _) _) _ => .boolean
  | _ => .unspecified

def position (fields : List Ident) (name : String) : Option (Fin fields.length) :=
  (List.finRange fields.length).find? fun i => (fields.get i).text == name

theorem position_name {fs x i} (h : position fs x = some i) :
    (fs.get i).text = x := by
  have hit := List.find?_some (p := fun j => (fs.get j).text == x) h
  exact eq_of_beq hit

/-- Every position, including the final element and a singleton, is addressable. -/
theorem position_get (fs : List Ident) (distinct : (fs.map Ident.text).Nodup)
    (i : Fin fs.length) : position fs (fs.get i).text = some i := by
  cases h : position fs (fs.get i).text with
  | none =>
    unfold position at h
    exact False.elim ((List.find?_eq_none.mp h i (List.mem_finRange i)) (by simp))
  | some j =>
    have names := position_name h
    congr 1
    apply Fin.ext
    apply distinct.eq_of_getElem_eq (i := j.val) (j := i.val)
      (by simp) (by simp)
    simpa using names

/-- The live expression judgment. Only the next action and predicate bodies
    have a receiver. The initializer has a separate literal-only rule. -/
inductive Reads (fs : List Ident) : Expected → Expr → Term fs.length → Prop where
  | lit : Reads fs w (.mk (.bool b) s) (.lit b)
  | field {f : Ident} : position fs f.text = some i →
      Reads fs w (.mk (.field (.mk .selfValue r) f) s) (.read i)
  | neg : Reads fs .unspecified a x →
      Reads fs w (.mk (.unary .not a) s) (.neg x)
  | conj : Reads fs (sibling b) a x → Reads fs (sibling a) b y →
      Reads fs w (.mk (.binary .and a b) s) (.conj x y)

theorem Reads.changeExpected {fs w a x} (h : Reads fs w a x) (w' : Expected) :
    Reads fs w' a x := by
  cases h with
  | lit => exact .lit
  | field h => exact .field h
  | neg h => exact .neg h
  | conj l r => exact .conj l r

structure Decl where
  name : Ident
  site : Span

structure Reference where
  owner : Ident
  member : Ident
  path : Span
  expr : Span

structure Predicate (n : Nat) where
  decl : Decl
  body : Term n

structure Request (count : Nat) where
  written : Reference
  target : Fin count

/-- Declaration order determines the state and predicate indices. Written
    occurrences are a list, including repetitions. No generated prefix in B0. -/
structure Program where
  fields : List Ident
  initial : State fields.length
  next : Fin fields.length → Term fields.length
  predicates : List (Predicate fields.length)
  requests : List (Request predicates.length)

def advance (p : Program) (σ : State p.fields.length) : State p.fields.length :=
  fun i => eval σ (p.next i)

theorem simultaneous (p : Program) (σ : State p.fields.length) (i j : Fin p.fields.length)
    (read : p.next i = .read j) : advance p σ i = σ j := by
  rw [advance, read, eval]

def observations (p : Program) (σ : State p.fields.length) : List Bool :=
  p.requests.map fun r => eval σ (p.predicates.get r.target).body

theorem observations_length (p : Program) (σ : State p.fields.length) :
    (observations p σ).length = p.requests.length := List.length_map _

/-- Occurrence and physical slot both start at zero. Entry 2 is the
    invariants list, after init and next. -/
structure Occurrence where
  entry : Nat
  index : Nat
  written : Reference
  declaration : Decl

def inventory (p : Program) : List Occurrence :=
  p.requests.zipIdx.map fun (r, i) =>
    ⟨2, i, r.written, (p.predicates.get r.target).decl⟩

/-- Keep the original file, item and method schedule separate from meaning. -/
structure Source where
  file : SourceFile
  record : StructItem
  methods : ImplItem
  model : ModelItem
  initial : Reference
  step : Reference

structure Reading where
  source : Source
  program : Program

end F0029.B0
