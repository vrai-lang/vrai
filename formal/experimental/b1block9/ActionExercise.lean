import ActionControls

namespace B1.V1.Actions.Controls
open Surface F0029 Receiver Gauge SetupProof

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
set_option pp.maxSteps 80

def selected := (Frame.selectInput graph cmd.model).get (by decide +kernel)

-- Exercise the composed path on a test expression in this frame. It is
-- not a method of the export. The only conditional part is assembly.
theorem composed :
    ∃ xs last, Pass.Source graph cmd d.h q xs ∧
      Pass.Finished (base d.h.state) xs (globals d.h.items) last ∧
      (Records d.cs d.ctx (prices d.h) xs → ∀ methods hs,
        ∃ step, Machine.walk hs true 128 (actionLayout last methods) [] mixed = some step ∧
          Nonempty (Machine.Body (Machine.Context.receiver (packed d.cs)) step (packed d.cs)) ∧
          ∀ σ : State d.cs, Receiver.Matches σ → ∀ depth,
            Agrees d.cs d.ctx (SourceSem.run 511 d.ctx (initial d.ctx σ) mixed)
              (step.run depth (ambient σ))) := by
  obtain ⟨_,load⟩ := input.ready
  have select : SetupProof.Aligned d.h selected :=
    ⟨by rfl',by rfl',⟨by rfl',by rfl'⟩,⟨by rfl',by rfl'⟩⟩
  obtain ⟨_,xs,last,src,done,_,_,scope⟩ :=
    Actions.production input.formed input.bound load (by rfl') select
  refine ⟨xs,last,src,done,?_⟩
  intro assembled methods hs
  obtain ⟨clean,a⟩ := scope methods true
  rw [show columns d.h.state = d.cs by rfl'] at a
  have w : World d.cs d.ctx (actionLayout last methods) env (prices d.h) xs := a
  obtain ⟨z,valid⟩ := w.schema.inhabited
  have start (σ : State d.cs) (good : Receiver.Matches σ) :=
    (w.schema.start clean.tags clean.constants good).runtime
  have typed : (Lex.resolve 127 env true mixed).isSome = true := by rfl'
  obtain ⟨v,lex⟩ := Option.isSome_iff_exists.mp typed
  let fee := (measure (prices d.h) 241 true true mixed).get (by rfl')
  have paid : measure (prices d.h) 241 true true mixed = some fee := by rfl'
  have room : Room 128 511 fee := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
  obtain ⟨step,read,ev,run⟩ :=
    Actions.walk (hs := hs) assembled w rfl (start z valid) lex paid room
  exact ⟨step,read,ev (Scope.initial _),fun σ good => run (start σ good) 511 (by decide)⟩

end B1.V1.Actions.Controls
