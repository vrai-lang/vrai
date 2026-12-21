import ExportWalk

namespace B1.V1.Receiver.Batch.Meter
open Surface F0029 Strict Tests

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 80

def graph := receiverGraph% "blocks"
def cmd := invocation "meter"
def d := (inputs graph cmd.model).get (by decide +kernel)
def q := (classify graph cmd).get (by decide +kernel)

-- Static declaration facts for the export. The expression in the second
-- actual and all its bindings are opaque to the application proof.
theorem input : Inputs graph cmd d q := by
  obtain ⟨⟨h,formed⟩,bound⟩ := classify_iff.mp (show classify graph cmd = some q by rfl')
  cases Option.some.inj (formed.original.symm.trans (show header graph cmd = some d.h by rfl'))
  refine ⟨formed,bound,⟨_,by rfl'⟩,by rfl',?_,⟨rfl,rfl,rfl⟩,rfl,?_,by decide +kernel⟩
  · refine ⟨by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro c mem
    rcases List.mem_cons.mp mem with rfl | last
    · exact ⟨rfl,.range _ _⟩
    cases List.mem_singleton.mp last
    exact ⟨rfl,.range _ _⟩
  · intro f mem
    cases List.mem_singleton.mp mem
    apply Leaf.Covered.tail
    repeat' first
      | exact Flat.Slice.path _ _ _
      | refine Flat.Slice.lt ?_ ?_
      | refine Flat.Slice.cond ?_ ?_ ?_

theorem verified : Verified graph cmd d q := walk input

def site := (pairs d).head (by decide +kernel)

-- Project the whole call at its original site. No input fixes an emitted
-- term or a value for any child. The same code works across states.
theorem call :
    pairs d = [site] ∧
    ∃ last, Pass.first d.l (globals d.h.items) = .ok (last,[]) ∧
      ∀ methods, let l := actionLayout last methods
        ∃ t, Machine.expression l true [] none site.init = some t ∧
          (∀ Φ, ∃ ev : Machine.ValueIn Φ (Machine.Context.receiver (packed d.cs)) t .int,
            Machine.inferIn Φ (Machine.Context.receiver (packed d.cs)) t = some ⟨_,ev⟩) ∧
          ∀ σ : State d.cs, Matches σ → ∀ xs depth δ,
            Related .int (SourceSem.eval 509 d.ctx (initial d.ctx σ) site.init)
              (t.evalIn depth δ (stage (ambient σ) xs)) := by
  have only : pairs d = [site] := by rfl'
  obtain ⟨_,_,_,_,last,_,done,all⟩ := verified
  refine ⟨only,last,done.firstPass,?_⟩
  intro methods
  obtain ⟨schema,clean,bindings,_⟩ := all methods
  obtain ⟨t,_,r,_⟩ := bindings site (by rw [only]; exact List.mem_singleton_self _)
  refine ⟨t,r.read,?_,?_⟩
  · intro Φ
    obtain ⟨_,kind,infer⟩ := r.infer (Scope.initial _) Φ
    cases Option.some.inj kind
    exact infer
  · intro σ valid xs depth δ
    exact (r.uniform (schema.start clean.tags clean.constants valid).runtime).run xs 509
      (by decide +kernel) depth δ

end B1.V1.Receiver.Batch.Meter
