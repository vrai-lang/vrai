import ReceiptJoint
import FamilySafetyTransfer

/- Precisely which correspondence obligations follow from #585? No
   enumeration of reachable states is used for the three open equations. -/
namespace F0029.Bridge
open RustSearch Machine Pipeline Pipeline.Surface
set_option Elab.async false

theorem policies {p} (a : Links p) :
    a.translation.model.M.assumes = [] ∧ a.translation.model.M.deadlock = false := by
  have ok := a.inventory
  unfold align at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · rename_i guard
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at guard
    repeat cases ‹_ ∧ _›
    exact ⟨by assumption,by assumption⟩
  · contradiction

variable {g : _root_.Surface.Graph} {name : String}

structure Envelope (m : Model) (src : Source g name) : Prop where
  plain : m.plain = true
  assumptions : m.assumes.map (m.ev (fun _ => none)) = src.assumptions
  policy : m.deadlock = src.frame.header.deadlock

structure Computations (m : Model) (src : Source g name) : Prop where
  initial : m.evA (fun _ => none) m.init = src.initial
  successors : ∀ v, m.evA (Model.env v) m.next = src.successors v
  observations : ∀ v, m.invs.map (m.ev (Model.env v)) = src.observations v

theorem Envelope.remaining {m : Model} {src : Source g name} (h : Envelope m src) :
    Family.OutcomesAgree m src ↔ Computations m src :=
  ⟨fun a => ⟨a.initial,a.successors,a.observations⟩,
   fun a => ⟨h.plain,h.assumptions,a.initial,a.successors,a.observations,h.policy⟩⟩

theorem FiniteAt.translated {p r s opts} {c : Checked g name} (h : FiniteAt c opts p r s) :
    ∃ st t, Front.run g name = .ok st ∧ st.effects.isEmpty = true ∧
      Tr.trFull st = .ok t ∧ Tr.accept g name = .ok t ∧
      (Tr.Frontend.tr g).meaning name = .ok t.meaning ∧
      Envelope t.meaning.model c.source := by
  obtain ⟨a,_,_,_⟩ := h.receipt.checked
  have front := a.front
  have accepted := a.accepted
  rw [h.packet.graph,h.packet.model] at front accepted
  refine ⟨a.recorded,a.translation,front,a.restrictions.1,a.translated.1,accepted,
    Tr.tr_meaning_of_accept accepted,a.restrictions.2,?_,(policies a).2.trans
      (h.selected.disabled.symm.trans h.selected.policy)⟩
  have eq := c.source.closedOrigins
  rw [h.selected.assumptions.2] at eq
  have empty : [] = c.source.assumes := Option.some.inj eq
  change a.translation.model.M.assumes.map _ = _
  rw [(policies a).1, Source.assumptions, ← empty]
  rfl

#print axioms policies
#print axioms Envelope.remaining
#print axioms FiniteAt.translated
run_cmd Induction.audit ``policies
run_cmd Induction.audit ``Envelope.remaining
run_cmd Induction.audit ``FiniteAt.translated
end F0029.Bridge
