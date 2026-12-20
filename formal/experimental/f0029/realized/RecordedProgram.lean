import FamilyAnnotations
import FamilyChoiceTr
import FamilyTerms

/- The generated checker derivation and the recording used by translation
   share the same log. No selection, action or expected expression is fixed. -/
namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface
open Pipeline.Surface.Tr.Fragment (Header checkBody)

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
set_option Elab.async false

abbrev Ready (cx : Tr.Cx) (xs : List Ident) := Recorded cx (declared xs) (annotations xs)
def stateShape := checked.source.plan.state.core

structure RecordedProgram (n : Nat) (last : Log) : Prop where
  visits : Visits schema.names stateId (declared (labels n)) methods
    (capture (declared (labels n))) last
  empty : (putLog (declared (labels n)) last).pending = []
  accepted : Accepted methods (specialized (labels n)) (initial (labels n))
    (declared (labels n)) (putLog (declared (labels n)) last)
    (lowered stateId (putLog (declared (labels n)) last) header.init header.next header.invs)
  run : Routed n last
  book : entriesAt (resultAt (labels n) last) = annotations (labels n)

theorem recordedProgram (n : Nat) (pos : 0 < n) : ∃ last, RecordedProgram n last := by
  let xs := labels n
  obtain ⟨last,blocks,out⟩ := (program xs).replay (noCalls xs)
    (unused (of_decide_eq_true (by kernel_rfl))) (distinctSites xs)
  rw [sourceOrder] at blocks
  have empty := (define_bodies (tablesAt xs) (startAt xs) blocks).2.empty
  obtain ⟨ok,run⟩ := acceptAt n pos last blocks _ out 16 (by decide) (safeGraph xs)
  obtain ⟨other,r,book⟩ := annotated n pos
  have same : resultAt xs last = resultAt xs other :=
    congrArg Prod.snd (Except.ok.inj (run.symm.trans r.1))
  refine ⟨last,blocks,empty,ok,⟨run,?_,?_⟩,?_⟩
  · rw [same]; exact r.2.1
  · rw [same]; exact r.2.2
  · rw [same]; exact book

theorem RecordedProgram.ready {n last} (p : RecordedProgram n last) {cx : Tr.Cx}
    (st : cx.st = resultAt (labels n) last) (unit : cx.unit = 0) : Ready cx (labels n) :=
  ⟨unit,st.symm ▸ ordinaryAt _ _,by rw [st]; exact p.book,
    by rw [st]; exact complete_tables _ _ _ header⟩

private theorem pendingAfter (s : Check.St) (i : Nat) (h : Frame.Header)
    (empty : s.pending = []) :
    (clearEffects (lowered i s h.init h.next h.invs)).pending = [] :=
  (unchanged (after i s h.init h.next) h.invs).2.1.trans empty

theorem RecordedProgram.drained {n last} (p : RecordedProgram n last) :
    (resultAt (labels n) last).pending = [] :=
  pendingAfter (putLog (declared (labels n)) last) stateId header p.empty

-- Expose the actual checker action after all preceding declarations.
-- Both residual segments are required, so a successful isolated body
-- cannot be substituted for the one checked in source order.
theorem actionBetween {ns id t l u} (pre post : List Header) (h : Header)
    (act : h.2.kind = .action) (all : Visits ns id t (pre ++ h :: post) l u) :
    ∃ a b, Visits ns id t pre l a ∧
      (Check.stepBlock h.2.body (.def_ id)).run (enterBody ns id h (putLog t a)) =
        .ok ((),putLog (enterBody ns id h t) b) ∧ Visits ns id t post b u := by
  induction pre generalizing l with
  | nil =>
    cases all with
    | cons body rest =>
      unfold checkBody at body
      rw [act] at body
      exact ⟨_,_,.nil _,body,rest⟩
  | cons x xs ih =>
    cases all with
    | cons body rest =>
      obtain ⟨a,b,before,step,afterwards⟩ := ih rest
      exact ⟨a,b,.cons body before,step,afterwards⟩

theorem generatedAction (n : Nat) (pos : 0 < n) (pre post : List Header) (h : Header)
    (order : methods = pre ++ h :: post) (act : h.2.kind = .action) :
    let t := declared (labels n)
    ∃ last a b, RecordedProgram n last ∧ Visits schema.names stateId t pre (capture t) a ∧
      (Check.stepBlock h.2.body (.def_ stateId)).run (enterBody schema.names stateId h (putLog t a)) =
        .ok ((),putLog (enterBody schema.names stateId h t) b) ∧
      Visits schema.names stateId t post b last := by
  obtain ⟨last,p⟩ := recordedProgram n pos
  obtain ⟨a,b,before,step,afterwards⟩ := actionBetween pre post h act (order ▸ p.visits)
  exact ⟨last,a,b,p,before,step,afterwards⟩

-- A non-vacuity check on the first move between init and next.
def selectedMove := remaining.head (of_decide_eq_true (by kernel_rfl))

theorem checkedMove (n : Nat) (pos : 0 < n) :
    let t := declared (labels n)
    let h := selectedMove
    ∃ last a b, RecordedProgram n last ∧
      Visits schema.names stateId t [initHeader] (capture t) a ∧
      (Check.stepBlock h.2.body (.def_ stateId)).run (enterBody schema.names stateId h (putLog t a)) =
        .ok ((),putLog (enterBody schema.names stateId h t) b) ∧
      Visits schema.names stateId t (remaining.tail ++ nextHeader :: afterNext) b last :=
  generatedAction n pos [initHeader] _ selectedMove (by kernel_rfl) (by kernel_rfl)

#print axioms recordedProgram
#print axioms generatedAction
#print axioms checkedMove
run_cmd audit ``recordedProgram
run_cmd audit ``RecordedProgram.ready
run_cmd audit ``RecordedProgram.drained
run_cmd audit ``generatedAction
run_cmd audit ``checkedMove
end F0029.Induction.Run
