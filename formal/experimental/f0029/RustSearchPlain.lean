import RustSearchFront

/- Consume a single production header at the head of a nonempty schedule.
   No second decoding, header selection or synthesis of the input state. -/
namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 1700000
set_option cbv.maxSteps 280000
attribute [local cbv_opaque] String.hash Std.HashMap.toList

def invoke (h : Header) : M Unit :=
  inUnit 0 (defineCallable h.1 h.2.1 h.2.2)

def Advance (record : Bool) (s : St) : Prop :=
  (invoke (firstHeader record)).run (atBodies record).2 = .ok ((),s)

theorem Advance.first {r s} (h : Advance r s) : First r := ⟨s,h⟩

theorem Advance.resume {r s t} (h : Advance r s)
    (rest : Bodies (atBodies r).1.tail s t) : Bodies (atBodies r).1 (atBodies r).2 t := by
  have eq : (firstHeader r) :: (atBodies r).1.tail = (atBodies r).1 :=
    List.cons_head_tail _
  rw [← eq]
  exact Bodies.next h rest

-- The stock recursive equations suffice here. Keep the lookup and
-- transition opaque until the caller has selected exactly one header.
attribute [local cbv_eval] exprBodyAt.eq_def mapOfAt.eq_def

theorem plainAdvance : Advance false (atBodies false).2 := by
  unfold Advance
  cbv

theorem firstPlain : First false := plainAdvance.first

theorem plainTail {t} (rest : Bodies (atBodies false).1.tail (atBodies false).2 t) :
    Bodies (atBodies false).1 (atBodies false).2 t :=
  plainAdvance.resume rest

#print axioms firstPlain
#print axioms plainTail
run_cmd do
  for decl in [``firstPlain, ``plainTail] do
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "unapproved dependency in {decl}"

end F0029.RustSearch.Kernel
