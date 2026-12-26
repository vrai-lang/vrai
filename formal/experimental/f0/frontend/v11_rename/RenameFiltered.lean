import RenameAdmission
import V11OrbitQuote

namespace F0.V11.Rename

/-- Use the orbit reader only for type, shape, constants and size checks.
The program, filter functions and safety premise all come from the original
readC, including every constraint. Never use unconstrained safety. -/
def readFiltered (g : Surface.Graph) (m : String) : Except String (Context × List Factor) :=
  match readC g m with
  | .error _ => .error "state reader"
  | .ok c =>
    match c.constraints, c.steps, prepare g m with
    | _ :: _, [], .ok (plan, _) =>
      match factors plan m ⟨c.base, []⟩ with
      | .ok fs => .ok (c, fs)
      | .error why => .error why
    | _, _, _ => .error "expected state constraints only"

theorem boundFiltered {g m c fs scope} (r : readFiltered g m = .ok (c, fs))
    (h : SafeC g m scope) : c.Filtered ∧ c.steps = [] := by
  obtain ⟨ctx, ⟨e, _⟩, safe⟩ := h
  simp only [readFiltered, e] at r
  split at r <;> try contradiction
  rename_i _ _ _ _ cs st _
  split at r <;> try contradiction
  cases r
  exact ⟨by simpa only [Context.Safe, cs] using safe, st⟩

def ruleFor (c : Context) (a : Factor) : Proof (Rule c.base a.2.1 a.2.2 ∧
    Predicates c.base a.2.1 a.2.2 c.filters) :=
  let p := c.base.prog
  let n := a.2.1
  let s := a.2.2
  let constraint := fun k : Constraint =>
    ∃ b, nth p.funcs k.pred = some b ∧ Expr n p [s] b .plain
  let test : (k : Constraint) → Proof (constraint k) := fun k =>
    match h : nth p.funcs k.pred with
    | none => none
    | some b => (pick (infer (choices s) n p depth [s] b) .plain).map fun law =>
      ⟨⟨b, h, law.down⟩⟩
  (every test c.filters).bind fun all =>
    (checkOne c.base a).map fun rule => ⟨⟨rule.down, all.down⟩⟩

def FilteredSupplement (g : Surface.Graph) (m : String) (names : List Grouping) : Prop :=
  ∃ c fs, readFiltered g m = .ok (c, fs) ∧ fs.map Prod.fst = names ∧
    ∀ scope, SafeC g m scope → ∀ a ∈ fs, FilterLaw c a.2.1 a.2.2

def checkFiltered (g : Surface.Graph) (m : String) (names : List Grouping) :
    Proof (FilteredSupplement g m names) :=
  match e : readFiltered g m with
  | .error _ => none
  | .ok (c, fs) =>
    if label : fs.map Prod.fst = names then
      (every (ruleFor c) fs).map fun rules =>
        ⟨⟨c, fs, e, label, fun _ ok a ma =>
          let safe := boundFiltered e ok
          let rule := rules.down a ma
          filteredSymmetry safe.1 safe.2 rule.1 rule.2⟩⟩
    else none

def filteredCandidate (g : Surface.Graph) (m : String) : Bool :=
  match readFiltered g m with
  | .error _ => false
  | .ok (_, fs) => (checkFiltered g m (fs.map Prod.fst)).isSome

theorem filteredChecked {g m names} (h : (checkFiltered g m names).isSome = true) :
    FilteredSupplement g m names := by
  cases e : checkFiltered g m names with
  | none => rw [e] at h; cases h
  | some proof => exact proof.down

theorem joined {g m names scope} (h : FilteredSupplement g m names) (ok : SafeC g m scope) :
    SafeC g m scope ∧ ∃ c fs, readFiltered g m = .ok (c, fs) ∧ fs.map Prod.fst = names ∧
      c.Filtered ∧ ∀ a ∈ fs, FilterLaw c a.2.1 a.2.2 := by
  obtain ⟨c, fs, e, r, laws⟩ := h
  exact ⟨ok, c, fs, e, r, (boundFiltered e ok).1, laws _ ok⟩

open Lean Elab Term

elab "filteredNames% " path:str model:str : term => do
  match readFiltered (← graphFile path.getString) model.getString with
  | .ok (_, fs) => return toExpr (fs.map Prod.fst)
  | .error e => throwError "{e}"

end F0.V11.Rename
