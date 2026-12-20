import SpecializationLowering

/-! SI-05 production theorem. Fix one of the four generic signatures and
vary the entire selector expression. The premises concern only its source.
They do not mention successful allocation, checking, recording or translation.

A derivation admits local paths, Boolean literals, empty blocks and nested
conditionals. Its indices track the remaining checker depth and each local
type. A flattened two-guard chain is checked in one group. Larger trees can
nest groups inside blocks. The queue budget follows from the two ground
arguments. Target translation is compared even when its own fuel runs out. -/
namespace Independence.Body
open Surface Cases Source

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def declaration (f : Family) (e : Expr) := {Selector.original f with tail := e}

def infer (f : Family) (e : Expr) (a : Bool) :=
  let t := Selector.args f a
  Selector.sites ((declaration f e).env t) checkDepth t e

/-- The pure rules have to type both specializations. At every used span,
the first predicted write must match the site inferred from the declaration.
No additional requirement is made for unused locations or the global log. -/
def Well (f : Family) (e : Expr) : Prop :=
  ∀ a : Bool, match infer f e a with
  | none => False
  | some sites => Good (f.row a) e sites

variable {f : Family} {e : Expr}

theorem source_batch (f : Family) (e : Expr) :
    (declaration f e).batch (Selector.args f) = batch f e := by
  unfold Selector.Decl.batch batch
  cases f <;> congr 1 <;> funext a <;> cases a <;> rfl

theorem source_profile {sites : Sites e} {a : Bool} (h : infer f e a = some sites) :
    (declaration f e).profile (Selector.args f a) = some (profile (f.row a) e sites) := by
  unfold Selector.Decl.profile
  unfold infer at h
  dsimp only [declaration] at h ⊢
  rw [h]
  cases f <;> cases a <;> rfl

theorem Well.derive (h : Well f e) :
    ∃ trees : Bool → Sites e, (∀ a, infer f e a = some (trees a)) ∧
      Rows (batch f e) (fun a => profile (f.row a) e (trees a)) targets := by
  have each (a : Bool) : ∃ tree, infer f e a = some tree ∧ Good (f.row a) e tree := by
    have hit := h a
    cases eq : infer f e a with
    | none => simp [eq] at hit
    | some tree =>
      rw [eq] at hit
      exact ⟨tree,rfl,hit⟩
  let trees (a : Bool) := (each a).choose
  exact ⟨trees,fun a => (each a).choose_spec.1,
    deriveRows (fun a => (each a).choose_spec.2)⟩

theorem Well.recorded (h : Well f e) : Selector.Recorded (declaration f e) (Selector.args f) := by
  intro xs fit
  obtain ⟨trees,eq,rows⟩ := h.derive
  obtain ⟨s,run,present⟩ := rows.recorded (inDomain xs) fit
  rw [source_batch]
  exact ⟨s,run,fun a m => ⟨_,source_profile (eq a),present a m⟩⟩

theorem Well.resources (h : Well f e) (xs : List Bool) :
    ∃ s, (batch f e).queue xs = .ok s ∧ s.pending.length = (distinct xs).length ∧
      s.pending.length < checkDepth := by
  obtain ⟨trees,_,rows⟩ := h.derive
  obtain ⟨s,log,_,run,count⟩ := rows.queued (inDomain xs) (fits xs)
  exact ⟨_,run,count,count.symm ▸ (fits xs : (distinct xs).length < checkDepth)⟩

theorem Well.stable (h : Well f e) {xs ys : List Bool} {a : Bool}
    (left : a ∈ xs) (right : a ∈ ys) (fuel : Nat) :
    (batch f e).code xs (f.row a).key fuel = (batch f e).code ys (f.row a).key fuel := by
  obtain ⟨trees,_,rows⟩ := h.derive
  exact rows.stable (inDomain xs) (inDomain ys) (fits xs) (fits ys) left right fuel

/-- The caller, environment and model constructor are fixed on the two sides.
Only the presence of the selected argument is required of either schedule. -/
theorem Well.observations (h : Well f e) {xs ys : List Bool} {a : Bool}
    (left : a ∈ xs) (right : a ∈ ys) (fuel : Nat) (ρ : TypedTLA.ValEnv)
    (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug ((batch f e).code xs (f.row a).key fuel) =
    observeCode ρ plug ((batch f e).code ys (f.row a).key fuel) :=
  congrArg (observeCode ρ plug) (h.stable left right fuel)

end Independence.Body
