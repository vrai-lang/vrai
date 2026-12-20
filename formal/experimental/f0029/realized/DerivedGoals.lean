import DerivedPredicates
namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 800000
set_option Elab.async false

open Bridge.Generated

def goalTerms (n : Nat) : List TestTerm :=
  (candidate n).invs.attach.map fun e => ⟨e.val,by
    rcases e with ⟨e,mem⟩
    dsimp only
    obtain ⟨s,r⟩ := readyAt n
    rw [← testsShape n s r] at mem
    obtain ⟨t,_,eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact t.ok⟩

theorem goalShape (n : Nat) : (goalTerms n).map (·.e) = (candidate n).invs := by
  simp [goalTerms,Function.comp_def]

private theorem sameTests {xs ys : List TestTerm}
    (eq : xs.map (·.e) = ys.map (·.e)) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using eq.symm
  | cons a rest ih =>
    cases ys with
    | nil => simp at eq
    | cons b tail =>
      simp only [List.map_cons,List.cons.injEq] at eq
      have one : a = b := by
        have h := eq.1
        cases a; cases b; cases h; rfl
      rw [one,ih eq.2]

theorem translateGoals {n : Nat} {s : Check.St}
    (t : TranslationState s (declared (labels n))) (plain : Ordinary s)
    (book : entriesAt s = annotations (labels n)) :
    RequestList s stateShape header.invs (goalTerms n) := by
  have r : Ready (stepCx s) (labels n) := ⟨rfl,plain,book,t⟩
  rw [← sameTests ((testsShape n s r).trans (goalShape n).symm)]
  rw [show header.invs = syntaxHeader.invs by kernel_rfl]
  exact (derivedPredicates n s r).property

#print axioms goalShape
#print axioms translateGoals
run_cmd audit ``translateGoals
run_cmd audit ``goalShape
end F0029.Induction.Run
