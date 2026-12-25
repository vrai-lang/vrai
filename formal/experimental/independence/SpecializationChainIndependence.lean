import SpecializationChainLowering
import SpecializationInstances

/-! SI-05 for the four signatures and arbitrary flattened selector chains.

For g ≥ 1 guards the scan requires g + 1 ≤ Surface.checkDepth. Expression
checking starts at checkDepth - 1 after entry into the function block.
Each group spends five levels to reach a then-expression, four to reach a
guard or the final else. These costs do not accumulate across siblings.
The first-arm probe and site inference each start with checkDepth on the
raw syntax. Repetition adds no pending work. Translation may exhaust its
own fuel and the result is compared at every common fuel. -/
namespace Independence.Chain
open Surface Cases Source Body

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The only obligations concern the source syntax and the two arguments
of the signature. Site inference fixes the profiles independently of order. -/
def Well (f : Family) (e : Expr) : Prop :=
  ∃ trees : Bool → Sites e, (∀ a, infer f e a = some (trees a)) ∧
    ∀ a, Typed (f.row a) e (trees a)

variable {f : Family} {e : Expr}

theorem ofBody (h : Body.Well f e) : Well f e := by
  obtain ⟨trees,eq,_⟩ := h.derive
  refine ⟨trees,eq,fun a => ?_⟩
  have good := h a
  rw [eq] at good
  obtain ⟨t,xs,valid,cover⟩ := good
  exact ⟨t,xs,.base valid,cover⟩

theorem Well.recorded (h : Well f e) :
    Selector.Recorded (declaration f e) (Selector.args f) := by
  obtain ⟨trees,eq,typed⟩ := h
  intro xs fit
  obtain ⟨s,checked,present⟩ := (rows typed).recorded (inDomain xs) fit
  rw [source_batch]
  exact ⟨s,checked,fun a m => ⟨_,source_profile (eq a),present a m⟩⟩

theorem Well.resources (h : Well f e) (xs : List Bool) :
    ∃ s, (batch f e).queue xs = .ok s ∧ s.pending.length = (distinct xs).length ∧
      s.pending.length < checkDepth := by
  obtain ⟨_,_,typed⟩ := h
  obtain ⟨s,log,_,run,count⟩ := (rows typed).queued (inDomain xs) (fits xs)
  exact ⟨_,run,count,count.symm ▸ (fits xs : (distinct xs).length < checkDepth)⟩

variable {xs ys : List Bool} {a : Bool}

theorem Well.stable (h : Well f e) (l : a ∈ xs) (r : a ∈ ys) (fuel : Nat) :
    (batch f e).code xs (f.row a).key fuel = (batch f e).code ys (f.row a).key fuel := by
  obtain ⟨_,_,typed⟩ := h
  exact (rows typed).stable (inDomain xs) (inDomain ys) (fits xs) (fits ys) l r fuel

theorem Well.observations (h : Well f e) (l : a ∈ xs) (r : a ∈ ys)
    (fuel : Nat) (ρ : TypedTLA.ValEnv) (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug ((batch f e).code xs (f.row a).key fuel) =
    observeCode ρ plug ((batch f e).code ys (f.row a).key fuel) :=
  congrArg (observeCode ρ plug) (h.stable l r fuel)

theorem originals (f : Family) (l : a ∈ xs) (r : a ∈ ys)
    (fuel : Nat) (ρ : TypedTLA.ValEnv) (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug (f.batch.code xs (f.row a).key fuel) =
    observeCode ρ plug (f.batch.code ys (f.row a).key fuel) :=
  (ofBody (deepWell f)).observations l r fuel ρ plug

end Independence.Chain
