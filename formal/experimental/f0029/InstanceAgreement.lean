import InstanceSegments

namespace F0029.Instance.Run
open _root_.Surface Family.Decl
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Bind the production verdict and the translator's reads to the actual
experimental request, including duplicate occurrences and deadlock policy. -/
def Agrees : Prop :=
  (∀ claimed, Family.matchesKeys subject.1 subject.2 claimed = true ↔
    frame.invs.map Frame.Ref.key = claimed) ∧
  ∃ st, Check.checkModelInfo subject.1 subject.2 true false =
      .ok ({invariants := frame.invs.map key, deadlock := frame.deadlock},st) ∧
    Family.Reads st frame ∧
    ∀ p ∈ frame.init :: frame.next :: frame.invs,
      (linked st p ∧ ∃ m, source methods p = some m ∧
        Pipeline.Surface.Tr.refFn st p.expr = .ok (m.2,0,key p)) ∧
      ¬linked (corrupt st p "") p ∧ ¬linked (missing st p) p ∧
      (Pipeline.Surface.Tr.refFn (missing st p) p.expr).toOption = none

theorem agreement : Agrees := by
  have empty : declared.tyAt = {} ∧ declared.refs = {} := by
    unfold declared
    rw [Methods.frame,types.frame]
    exact ⟨rfl,rfl⟩
  have unique : allParts.sites.Nodup := of_decide_eq_true (by kernel_rfl)
  obtain ⟨last,visits,edges⟩ := allParts.replay empty unique
  have named : header.tail ≠ .plain := by
    let flag : Frame.Tail → Bool := fun | .plain => false | _ => true
    have yes : flag header.tail = true := by kernel_rfl
    intro eq
    rw [eq] at yes
    contradiction
  have proof := accept tables start targets (by kernel_rfl) (by kernel_rfl) named
    visits _ edges methods.length (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)
  let s := lowered idx (putLog declared last) header.init header.next header.invs
  let st := {s with effects := []}
  refine ⟨reader.matches_iff,st,?_,?_,?_⟩
  · rw [checker,show frame.invs = header.invs by kernel_rfl,
      show frame.deadlock = header.deadlock by kernel_rfl]
    unfold Family.finish
    rw [proof.success]
    rfl
  · apply Family.readFrame st frame ⟨header.carrier,header.labels,header.atomSpan⟩
      (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    exact (congrArg (·.entries) proof.model).trans (by kernel_rfl)
  · intro p mem
    rw [show frame.init :: frame.next :: frame.invs = refs header by kernel_rfl] at mem
    have hp : p ∈ refs header := mem
    refine ⟨proof.resolution.reference p hp,?_⟩
    suffices ne : "" ≠ key p from (mutations proof.resolution p hp "" ne).2
    intro eq
    have len := congrArg String.length eq
    simp [key,show "::".length = 2 by decide] at len
    omega

#print axioms agreement
run_cmd Induction.audit ``agreement
end F0029.Instance.Run
