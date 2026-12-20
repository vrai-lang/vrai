import ReadBackRows
import RustSearchReceipt
import SemEffectTransfer

/- #577 review input. A keyed admission has no result, receipt, or issuer.
   The installed Run.verified and its production dependencies are unchanged. -/
namespace F0029.RustSearch.ReadBack

def dispatch (p : Packet) : Option Route :=
  match route p.graph p.id.model with
  | some .plain => some .plain
  | some (.keyed i h) => if (admit p).isSome then some (.keyed i h) else none
  | none => none

theorem plain_iff {p : Packet} :
    dispatch p = some .plain ↔ route p.graph p.id.model = some .plain := by
  unfold dispatch
  split <;> simp [*]

theorem no_retry {p : Packet} (picked : route p.graph p.id.model = some (.keyed i h))
    (failed : admit p = none) : dispatch p = none := by
  simp [dispatch, picked, failed]

theorem keyed_iff {p : Packet} : dispatch p = some (.keyed i h) ↔
    ∃ a : Admission p, admit p = some a ∧ a.layout.iface = i ∧ a.layout.handler = h := by
  cases ha : admit p with
  | none =>
    unfold dispatch
    split <;> simp [ha]
  | some a =>
    simp [dispatch, (source_checked a.selected).1, ha]

/-- The result-bearing path carries the prior theorem literally. The
    alternative can return an admission only, even for a successful probe. -/
inductive Stage where
  | plain (result : Result)
  | keyed (iface handler : String)

def Boundary (p : Packet) : Stage → Prop
  | .plain r => dispatch p = some .plain ∧ Established p r
  | .keyed i h => dispatch p = some (.keyed i h)

theorem disjoint {p : Packet} (k : Boundary p (.keyed i h)) :
    ¬ Boundary p (.plain r) := by
  intro hp
  have wrong : some (Route.keyed i h) = some Route.plain :=
    Eq.trans (Eq.symm k) hp.1
  cases wrong

theorem preserve {p : Packet} (a : route p.graph p.id.model = some .plain) :
    Boundary p (.plain r) ↔ Established p r :=
  ⟨fun h => h.2, fun h => ⟨plain_iff.mpr a,h⟩⟩

theorem plain_receipt {p : Packet} (h : Boundary p (.plain r)) :
    (∃ s, ReceiptFor p r s) ∧
    ∃ a : Links p, Evidence p a p.answer r ∧ a.recorded.effects.isEmpty = true ∧
      a.translation.model.M.plain = true := by
  refine ⟨h.2.receipt, ?_⟩
  obtain ⟨a,e⟩ := h.2
  exact ⟨a,e,a.restrictions⟩

/-- Additional obligation for the later production proof. Read operation
    order from the interface, not from the handler implementation order. -/
def bindingOf (l : Layout) : List (String × String × List String) :=
  [(l.iface,l.handler,l.binding.iface.items.map (·.name.text))]

structure Recorded {p : Packet} (a : Admission p) where
  st : _root_.Surface.Check.St
  produced : Pipeline.Surface.Front.run p.graph p.id.model = .ok st
  exactTable : st.effects = bindingOf a.layout

theorem Recorded.excludes_links {p : Packet} {a : Admission p} (h : Recorded a) :
    ¬ Nonempty (Links p) := by
  rintro ⟨l⟩
  have eq := Except.ok.inj (l.front.symm.trans h.produced)
  have no := l.restrictions.1
  rw [eq,h.exactTable] at no
  contradiction

open SourceSem

/-- Conditional positive transfer for a cover only. CL-531's domain may
    strictly contain the observed states. The packet supplies the exact
    loaded context and initial value. The independent Composed proof must
    still supply the simulation and behavioural guarantee. -/
theorem Admission.transfer {p : Packet} (a : Admission p)
    (cover : p.answer = .closure xs)
    {σ ε : Type} (spec : Composed.Spec σ ε) (dom : List σ) (enc : σ → SourceSem.Val)
    (P : σ → Prop)
    (initial : ∃ w ∈ dom, spec.init w ∧ enc w = a.initial)
    (closed : ∀ w ∈ dom, ∀ w', spec.next w w' → w' ∈ dom)
    (steps : ∀ w ∈ dom, ∀ u ∈ successors a.ctx (enc w), ∃ w', spec.next w w' ∧ enc w' = u)
    (diag : ∀ w ∈ dom, P w → diagnose a.ctx (enc w) = .ok none)
    (guarantee : ∀ b, spec.IsBehavior b → ∀ i, P (b i)) :
    Safe p.graph p.id.model ∧ Aligned a xs (coreRows p.program xs) (a.initial :: a.more) := by
  refine ⟨EffectTransfer.transfer_safe _ _ spec dom enc P a.loaded ?_ closed steps diag guarantee,
    by simpa only [cover,raw] using a.aligned⟩
  intro v mem
  rw [List.mem_singleton.mp mem]
  exact initial

end F0029.RustSearch.ReadBack
