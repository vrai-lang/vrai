import RenameCheck
import V11Refine

/-!
# A supplementary symmetry proof for v1.1

The old statements, including the finite orbit statement and its count, are
unchanged. The new theorem takes safety of the same source as a premise.
It does not certify that premise, interpret an omitted setting, judge a
refinement or validate any execution of a Rust binary.
-/

namespace F0.V11.Rename

abbrev Factor := Grouping × Nat × Shape

/-- The graph, checked entries, type environment and model are unchanged.
Ask the existing orbit reader about each component of the *one* setting.
Keep all other exclusions, in particular the refusal of liveness. -/
def factors (plan : F0.Loading.Plan) (m : String) (c : Context) : Except String (List Factor) := do
  let excluded := plan.view.metadata.excluded
  let [(.set k (.mk (.seq xs) span) loc, pos)] := excluded.filter (isSymmetry ·.1)
    | throw "expected one symmetry list"
  if xs.isEmpty then throw "empty symmetry"
  let fs ← xs.mapM fun x => do
    let one : Surface.ModelEntry := .set k (.mk (.seq [x]) span) loc
    let rest := excluded.filter (!isSymmetry ·.1)
    let metadata := { plan.view.metadata with excluded := (one, pos) :: rest }
    symmetryOf { plan with view := { plan.view with metadata } } m c
  unless distinct (fs.map (·.1.type)) do throw "duplicate symmetry type"
  unless fs.all (fun f => f.2.1 != 0) do throw "empty symmetry type"
  -- Preserve the orbit reader's bound on the number of permutations.
  unless (fs.map fun f => (perms f.2.1).length).prod ≤ (perms maxAtoms).length do
    throw "too many renamings"
  return fs

def read (g : Surface.Graph) (m : String) : Except String (Program × List Factor) :=
  match readC g m with
  | .error _ => .error "state reader"
  | .ok c =>
    match c.constraints, prepare g m with
    | [], .ok (plan, []) =>
      match factors plan m c with
      | .ok fs => .ok (c.base, fs)
      | .error why => .error why
    | _, _ => .error "constrained or unreadable"

/-- The same graph and model supply both the safety verdict and the program. -/
theorem bound {g m q fs scope} (r : read g m = .ok (q, fs)) (h : SafeC g m scope) : q.Safe := by
  obtain ⟨c, ⟨e, _⟩, safe⟩ := h
  simp only [read, e] at r
  split at r <;> try contradiction
  rename_i plan empty _
  split at r <;> try contradiction
  cases r
  simpa only [Context.Safe, empty] using safe

/-- One permutation on one of the types named by the source. -/
def Move (fs : List Factor) (f : V → V) : Prop :=
  ∃ a ∈ fs, ∃ σ : List Nat, σ.Perm (List.range a.2.1) ∧ f = a.2.2.ren (act σ)

/-- Finite compositions include every combination of the per-type permutations. -/
inductive Product (fs : List Factor) : (V → V) → Prop where
  | identity : Product fs id
  | apply : Product fs f → Move fs g → Product fs (g ∘ f)

structure Preserves (q : Program) (f : V → V) : Prop where
  starts : ∀ v ∈ q.starts, f v ∈ q.starts
  reached : ∀ v, Reached q v → Reached q (f v)
  edges : ∀ v, Reached q v → ∀ w, w ∈ q.edges (f v) ↔ ∃ u ∈ q.edges v, f u = w
  failure : ∀ v, Reached q v → q.diagnostic (f v) = q.diagnostic v

def Laws (q : Program) (fs : List Factor) : Prop :=
  ∀ a ∈ fs, Symmetric q a.2.1 a.2.2

theorem product {q fs f} (laws : Laws q fs) (moves : Product fs f) : Preserves q f := by
  induction moves with
  | identity => exact ⟨fun _ h => h, fun _ h => h, fun _ _ _ => by simp, fun _ _ => rfl⟩
  | apply prev move ih =>
    obtain ⟨a, m, σ, h, rfl⟩ := move
    have l := laws a m
    refine ⟨fun v e => l.starts σ h _ (ih.starts v e),
      fun v e => l.reached σ h _ (ih.reached v e), fun v e w => ?_,
      fun v e => (l.failure σ h _ (ih.reached v e)).trans (ih.failure v e)⟩
    rw [Function.comp_apply, l.steps σ h _ (ih.reached v e)]
    constructor
    · rintro ⟨x, mx, rfl⟩
      obtain ⟨u, mu, rfl⟩ := (ih.edges v e x).mp mx
      exact ⟨u, mu, rfl⟩
    · rintro ⟨u, mu, rfl⟩
      exact ⟨_, (ih.edges v e _).mpr ⟨u, mu, rfl⟩, rfl⟩

/-- A positive answer names the complete list of groupings and gives a
conditional theorem. No state count or unconditional safety verdict. -/
def Supplement (g : Surface.Graph) (m : String) (names : List Grouping) : Prop :=
  ∃ q fs, read g m = .ok (q, fs) ∧ fs.map Prod.fst = names ∧
    ∀ scope, SafeC g m scope → Laws q fs

theorem applySafe {g m names scope} (h : Supplement g m names) (ok : SafeC g m scope) :
    ∃ q fs, read g m = .ok (q, fs) ∧ fs.map Prod.fst = names ∧
      q.Safe ∧ Laws q fs ∧ ∀ f, Product fs f → Preserves q f := by
  obtain ⟨q, fs, e, r, laws⟩ := h
  exact ⟨q, fs, e, r, bound e ok, laws scope ok, fun _ => product (laws scope ok)⟩

def Combined (g : Surface.Graph) (m : String) (names : List Grouping) (route : Route)
    (scope : F0.Canonical.Coverage) : Prop :=
  SafeR g m route scope ∧ ∃ q fs, read g m = .ok (q, fs) ∧ fs.map Prod.fst = names ∧
    q.Safe ∧ Laws q fs ∧ ∀ f, Product fs f → Preserves q f

theorem applyRefinement {g m names route scope} (h : Supplement g m names)
    (ok : SafeR g m route scope) : Combined g m names route scope :=
  ⟨ok, applySafe h (safeC_of_safeS (safeS_of_safeR ok))⟩

def parts : Nat → Shape → List Shape
  | 0, _ => []
  | k+1, s =>
    let go := parts k
    match s with
    | .con rows => s :: rows.flatten.flatMap go
    | .seq t | .set t => s :: go t
    | .map a b => s :: (go a ++ go b)
    | _ => [s]

def choices (s : Shape) : List Shape :=
  ([Shape.plain, .set .atom, .set (.set .atom)] ++ parts depth s).foldr
    (fun a xs => if xs.any (Shape.same a) then xs else a :: xs) []

def checkOne (q : Program) (a : Factor) : Proof (Rule q a.2.1 a.2.2) :=
  let n := a.2.1
  let s := a.2.2
  let go := infer (choices s) n q.prog depth
  -- Also refuse unsupported predicates. For instance an ambiguous choice
  -- hidden in a true invariant can still be an error in the Rust engine.
  let predicate := fun (j : Nat) => match nth q.prog.funcs j with
    | none => false
    | some b => (pick (go [s] b) .plain).isSome
  if !(q.invariants ++ q.terminal.toList).all predicate then none else
  if start : closedStarts (.of n) q s then
    match e : nth q.prog.acts q.next with
    | none => none
    | some body => (checkAction go s depth [s] body).map fun derivation =>
      ⟨⟨start, body, e, derivation.down⟩⟩
  else none

def check (g : Surface.Graph) (m : String) (names : List Grouping) : Proof (Supplement g m names) :=
  match e : read g m with
  | .error _ => none
  | .ok (q, fs) =>
    if label : fs.map Prod.fst = names then
      (every (P := fun a : Factor => Rule q a.2.1 a.2.2) (checkOne q) fs).map fun rules =>
        ⟨⟨q, fs, e, label, fun _ ok a ma => symmetric (rules.down a ma) (bound e ok)⟩⟩
    else none

def candidate (g : Surface.Graph) (m : String) : Bool :=
  match read g m with
  | .error _ => false
  | .ok (_, fs) => (check g m (fs.map Prod.fst)).isSome

theorem checked {g m names} (h : (check g m names).isSome = true) : Supplement g m names := by
  cases e : check g m names with
  | none => rw [e] at h; cases h
  | some proof => exact proof.down

end F0.V11.Rename
