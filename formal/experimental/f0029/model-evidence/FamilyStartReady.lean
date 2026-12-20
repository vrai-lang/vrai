import FamilyStartEvidence

/-! Optional existence proof for total initializers. The preservation
theorem also applies when initialization blocks or faults. -/
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

private def Defined (n : Nat) (ρ : ValEnv) (e : Machine.Term) : Prop :=
  ∃ v, e.eval n ρ = .ok v

private theorem tableDefined {n ρ x e}
    (h : ∀ v, Defined n (ValEnv.extend ρ x v) e) :
    Defined n ρ (.tabulate x .primary e) := by
  have allRows (xs : List Val) :
      ∃ kvs, rows (fun v => e.eval n (ρ.extend x v)) xs = some kvs := by
    induction xs with
    | nil => exact ⟨[],rfl⟩
    | cons k ks ih =>
      obtain ⟨v,hv⟩ := h k
      obtain ⟨tail,ht⟩ := ih
      refine ⟨(k,v)::tail,?_⟩
      rw [rows,hv,ht]
  obtain ⟨kvs,ok⟩ := allRows (canonSet (domain (List.range n)))
  refine ⟨.map (sortEntries kvs),?_⟩
  simp only [Machine.Term.eval,Machine.Term.evalIn] at ok ⊢
  rw [ok]

private theorem pairDefined {n ρ a b} (ha : Defined n ρ a) (hb : Defined n ρ b) :
    Defined n ρ (.join a b) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨.pair x y,?_⟩
  simp only [Machine.Term.eval,Machine.Term.evalIn] at hx hy ⊢
  rw [hx,hy]

private def Supplies (n : Nat) (a : Step) : Prop :=
  ∃ v vs, a.run n (fun _ => none) = (v::vs,false)

private theorem giveSupplies {n e} (h : Defined n (fun _ => none) e) :
    Supplies n (.give e) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v,[],by rw [Step.run,hv]⟩

private theorem choiceSupplies {n a b} (ha : Supplies n a) (hb : Supplies n b) :
    Supplies n (.either a b) := by
  obtain ⟨x,xs,hx⟩ := ha
  obtain ⟨y,ys,hy⟩ := hb
  refine ⟨x,xs ++ y::ys,?_⟩
  rw [Step.run,hx,hy]
  rfl

-- A sufficient condition only. Unsupported shapes leave the stronger
-- readiness goal open without changing the exact preservation result.
private def total : (e : Machine.Term) → Option (PLift (∀ n ρ, Defined n ρ e))
  | .piece (.inline (.mk (.bool b) _)) => some ⟨fun _ _ => ⟨.bool b,rfl⟩⟩
  | .piece (.inline (.mk (.int z) _)) =>
    if ok : Raw.literal z = .ok (.int z) then some ⟨fun _ _ => ⟨.int z,ok⟩⟩ else none
  | .emptySet _ => some ⟨fun _ _ => ⟨.set [],rfl⟩⟩
  | .inl _ e => do
    let ⟨proof⟩ ← total e
    return ⟨by
      intro n ρ
      obtain ⟨v,eq⟩ := proof n ρ
      refine ⟨.inl v,?_⟩
      simp only [Machine.Term.eval,Machine.Term.evalIn] at eq ⊢
      rw [eq]⟩
  | .inr _ e => do
    let ⟨proof⟩ ← total e
    return ⟨by
      intro n ρ
      obtain ⟨v,eq⟩ := proof n ρ
      refine ⟨.inr v,?_⟩
      simp only [Machine.Term.eval,Machine.Term.evalIn] at eq ⊢
      rw [eq]⟩
  | .brand _ e => do
    let ⟨proof⟩ ← total e
    return ⟨fun n ρ => proof n ρ⟩
  | .join a b => do
    let ⟨ha⟩ ← total a
    let ⟨hb⟩ ← total b
    return ⟨fun n ρ => pairDefined (ha n ρ) (hb n ρ)⟩
  | .tabulate _ .primary e => do
    let ⟨proof⟩ ← total e
    return ⟨fun n _ => tableDefined (fun _ => proof n _)⟩
  | _ => none

private def supply : (a : Step) → Option (PLift (∀ n, Supplies n a))
  | .give e => do
    let ⟨proof⟩ ← total e
    return ⟨fun n => giveSupplies (proof n _)⟩
  | .either a b => do
    let ⟨ha⟩ ← supply a
    let ⟨hb⟩ ← supply b
    return ⟨fun n => choiceSupplies (ha n) (hb n)⟩
  | _ => none

theorem initialReadyFromEvidence (n : Nat) (pos : 0 < n) :
    ∃ v vs, startOutcomes (emittedInit n) = (v::vs,false) := by
  rw [(evidenceInitial n pos).2.2.outcomes, Source.initial, instanceSize]
  exact ((supply checked.source.entry).get (by kernel_rfl)).down n

#print axioms initialReadyFromEvidence
run_cmd audit ``initialReadyFromEvidence
end F0029.Induction.Run
