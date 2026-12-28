import SourceStatementV11

/-! A state-invariant counterexample at a pruning boundary. Only the prefix
is admitted. As in ViolationC the trace has its last state first. -/
namespace ExcludedStatementV11
open F0.V11

/-- The receipt indexes the invariant list, excluding the optional range slot. -/
def slot (p : Program) (i : Nat) := if p.bounded then i + 1 else i

def FirstFailure (p : Program) (w : V) (i : Nat) : Prop :=
  i < p.invariants.length ∧
  ((p.slots w).take (slot p i)).all (· == .verdict .holds) = true ∧
  (p.slots w)[slot p i]? = some (.verdict .fails)

def Witness (c : Context) (i : Nat) : List V → Prop
  | w :: v :: rest =>
    c.constraints ≠ [] ∧ c.base.path (v :: rest) ∧
    (∀ x ∈ v :: rest, c.base.diagnostic x = .ok none) ∧
    c.passes (v :: rest) = true ∧ w ∈ c.base.edges v ∧
    c.lets (some v) w = .ok false ∧ FirstFailure c.base w i
  | _ => False

theorem contradicts {g m c i tr} (bound : BoundC g m .full c)
    (bad : Witness c i tr) : ¬ SafeC g m .full := by
  match tr with
  | [] | [_] => cases bad
  | w :: v :: rest =>
    obtain ⟨limited, path, _, pass, edge, out, _, _, failed⟩ := bad
    have unsound : c.base.sound w = false := by
      apply Bool.eq_false_iff.mpr
      intro all
      have holds := List.all_eq_true.mp all _ (List.mem_of_getElem? failed)
      cases holds
    exact fun safe => hidden_step limited (path_within path pass) edge
      (by rw [out]; intro h; cases h) unsound ((safeC_iff bound).mp safe)

/-- No projection, no other duties discharged and no assertion of ViolationC. -/
def Claim (g : Surface.Graph) (m : String) (ks : List SourceDraft.Setting)
    (i : Nat) (tr : List V) : Prop :=
  SourceStatementV11.describes g m .Full ks .full = true ∧
  (∃ c, BoundC g m .full c ∧ Witness c i tr) ∧ ¬ SafeC g m .full

end ExcludedStatementV11
