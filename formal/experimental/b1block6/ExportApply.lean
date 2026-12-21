import ExportWalk

namespace B1.V1.Receiver.Batch.Exports
open Surface F0029 Tests

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 80

inductive Variant where
  | original | changed

def graph : Variant → Graph
  | .original => receiverGraph% "die_hard"
  | .changed => receiverGraph% "changed"

def cmd := invocation "die_hard"
def data (v : Variant) := (inputs (graph v) cmd.model).get (by cases v <;> decide +kernel)
def candidate (v : Variant) := (classify (graph v) cmd).get (by cases v <;> decide +kernel)

-- The only fixture-specific proof obligations outside the static readings
-- are the two range columns and a single covered helper declaration.
private theorem fields (v) : Schema (data v).cs (data v).ctx (data v).l := by
  cases v <;> refine ⟨by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl,rfl,?_⟩
  all_goals
    intro c mem
    rcases List.mem_cons.mp mem with rfl | last
    · exact ⟨rfl,.range _ _⟩
    cases List.mem_singleton.mp last
    exact ⟨rfl,.range _ _⟩

private theorem helpers (v) :
    ∀ f ∈ globals (data v).h.items, Leaf.Covered f.body := by
  cases v <;> intro f mem <;> cases List.mem_singleton.mp mem
  all_goals
    apply Leaf.Covered.tail
    repeat' first
      | exact Flat.Slice.path _ _ _
      | refine Flat.Slice.lt ?_ ?_
      | refine Flat.Slice.cond ?_ ?_ ?_

theorem input (v) : Inputs (graph v) cmd (data v) (candidate v) := by
  obtain ⟨⟨h,formed⟩,bound⟩ := classify_iff.mp
    (show classify (graph v) cmd = some (candidate v) by cases v <;> rfl')
  cases Option.some.inj (formed.original.symm.trans
    (show header (graph v) cmd = some (data v).h by cases v <;> rfl'))
  refine ⟨formed,bound,?_,?_,fields v,?_,?_,helpers v,?_⟩
  · cases v <;> exact ⟨_,by rfl'⟩
  · cases v <;> rfl'
  · cases v <;> exact ⟨rfl,rfl,rfl⟩
  · cases v <;> rfl
  · cases v <;> decide +kernel

-- No case split on the program, destination, helper or expression.
theorem all (v) : Verified (graph v) cmd (data v) (candidate v) := walk (input v)

theorem original : Verified (graph .original) cmd (data .original) (candidate .original) :=
  all .original

theorem changed : Verified (graph .changed) cmd (data .changed) (candidate .changed) :=
  all .changed

end B1.V1.Receiver.Batch.Exports
