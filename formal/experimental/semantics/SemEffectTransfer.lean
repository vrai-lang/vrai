import SemSystem
import Composed.System

/-!
# Effects pilot: from a Composed guarantee to source safety

`SemEffectLink` proves `tail_source_safe` by an argument that names one handler, one box of 256
worlds and one property. This module is that argument with those three removed. A handler
enters only through the Composed `Spec` that binds it, a box only as a finite list of worlds
`dom`, and the property only as a predicate `P` on worlds.

`transfer_safe` says: if

* **coverage**: every source start is the encoding of an initial world of `spec` in `dom`;
* **closure**: `dom` is closed under the steps of `spec`;
* **correspondence**: every source successor of an encoded world of `dom` is the encoding of a
  `spec` step from it;
* **diagnosis**: at an encoded world of `dom` where `P` holds, the source `diagnose` reports
  no failure;

and `P` holds in every state of every behaviour of `spec` (the Composed guarantee, proved
elsewhere and taken as a hypothesis), then the source model is `Safe`.

Nothing here states the source safety property: `Safe` is the conclusion, `P` is whatever the
Composed side proves, and the diagnosis premise is the only place the two are tied. It is one
implication, not an equivalence: the converse is what shows a violation is real, and the
transfer does not need it.
-/

namespace SourceSem.EffectTransfer

open Composed TypedTLA SourceSem

variable {σ ε : Type}

/-- A world on some behaviour of `spec`. -/
def OnBehaviour (spec : Spec σ ε) (w : σ) : Prop := ∃ b n, spec.IsBehavior b ∧ b n = w

theorem onBehaviour_init {spec : Spec σ ε} {w : σ} (h : spec.init w) : OnBehaviour spec w :=
  ⟨fun _ => w, 0, ⟨h, fun _ => Or.inr rfl⟩, rfl⟩

/-- A behaviour reaches `w`; one more step of `spec` extends it to `w'`. -/
theorem onBehaviour_step {spec : Spec σ ε} {w w' : σ} (h : OnBehaviour spec w)
    (hn : spec.next w w') : OnBehaviour spec w' := by
  obtain ⟨b, n, hb, rfl⟩ := h
  refine ⟨fun i => if i ≤ n then b i else w', n + 1, ⟨?_, fun i => ?_⟩, ?_⟩
  · show spec.init (if 0 ≤ n then b 0 else w')
    rw [ite_eq_left (Nat.zero_le n)]
    exact hb.1
  · show spec.next (if i ≤ n then b i else w') (if i + 1 ≤ n then b (i + 1) else w') ∨
      (if i + 1 ≤ n then b (i + 1) else w') = (if i ≤ n then b i else w')
    by_cases h1 : i + 1 ≤ n
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
      exact hb.2 i
    · rw [ite_eq_right h1]
      by_cases h2 : i ≤ n
      · rw [ite_eq_left h2]
        have : i = n := by omega
        subst this
        exact Or.inl hn
      · rw [ite_eq_right h2]
        exact Or.inr rfl
  · show (if n + 1 ≤ n then b (n + 1) else w') = w'
    rw [ite_eq_right (by omega)]

/-- **Coverage, closure and correspondence put every reachable source state on a behaviour**:
it is the encoding of a world of `dom` that ends a finite behaviour of `spec`. -/
theorem reachable_onBehaviour (spec : Spec σ ε) (dom : List σ) (enc : σ → Val)
    {ctx : Ctx} {starts : List Val}
    (hinit : ∀ v ∈ starts, ∃ w ∈ dom, spec.init w ∧ enc w = v)
    (hclosed : ∀ w ∈ dom, ∀ w', spec.next w w' → w' ∈ dom)
    (hsucc : ∀ w ∈ dom, ∀ u ∈ successors ctx (enc w), ∃ w', spec.next w w' ∧ enc w' = u)
    {v : Val} (hv : Reachable ctx starts v) :
    ∃ w ∈ dom, OnBehaviour spec w ∧ enc w = v := by
  induction hv with
  | start hv =>
    obtain ⟨w, hw, hi, he⟩ := hinit _ hv
    exact ⟨w, hw, onBehaviour_init hi, he⟩
  | step _ hf ih =>
    obtain ⟨w, hw, ho, rfl⟩ := ih
    obtain ⟨w', hn, he⟩ := hsucc w hw _ hf
    exact ⟨w', hclosed w hw w' hn, onBehaviour_step ho hn, he⟩

/-- **A Composed behavioural guarantee is source safety.** The premises are the four
obligations in the module comment; `hP` is the guarantee. -/
theorem transfer_safe (g : Surface.Graph) (m : String) (spec : Spec σ ε) (dom : List σ)
    (enc : σ → Val) (P : σ → Prop) {ctx : Ctx} {starts : List Val}
    (hload : load g m = .ready ctx starts)
    (hinit : ∀ v ∈ starts, ∃ w ∈ dom, spec.init w ∧ enc w = v)
    (hclosed : ∀ w ∈ dom, ∀ w', spec.next w w' → w' ∈ dom)
    (hsucc : ∀ w ∈ dom, ∀ u ∈ successors ctx (enc w), ∃ w', spec.next w w' ∧ enc w' = u)
    (hdiag : ∀ w ∈ dom, P w → diagnose ctx (enc w) = .ok none)
    (hP : ∀ b, spec.IsBehavior b → ∀ i, P (b i)) : Safe g m := by
  unfold Safe
  rw [hload]
  intro v hv
  obtain ⟨w, hw, ⟨b, n, hb, hbn⟩, rfl⟩ := reachable_onBehaviour spec dom enc hinit hclosed hsucc hv
  exact hdiag w hw (hbn ▸ hP b hb n)

end SourceSem.EffectTransfer

#print axioms SourceSem.EffectTransfer.reachable_onBehaviour
#print axioms SourceSem.EffectTransfer.transfer_safe
