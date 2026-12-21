import ActionExports

namespace B1.V1.Actions.Exports
open Surface F0029 Receiver SetupProof

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 100

def jug (b t : Int) : State (cols .jugs) := fun i =>
  if i.val = 0 then (.int b,.int b) else (.int t,.int t)

def bin (r : Int) (live : Bool) (t : Int) : State (cols .reservoir) := fun i =>
  if i.val = 0 then (.int r,.int r)
  else if i.val = 1 then (.bool live,.bool live) else (.int t,.int t)

def source (s : Sample) (σ : State (cols s)) :=
  SourceSem.step (context s) (record (context s).frame.state.name.text σ)

def target (s : Sample) (σ : State (cols s)) :=
  (code s).map (fun pair => pair.2.run 0 (ambient σ))

def Rows (s : Sample) (σ : State (cols s)) (rows : List (State (cols s))) (fault : Bool) :=
  source s σ = .done (rows.map (record (context s).frame.state.name.text)) fault ∧
    target s σ = some (rows.map value,fault)

def StartRows (s : Sample) (σ : State (cols s)) :=
  (loaded s).2 = [record (context s).frame.state.name.text σ] ∧
    (code s).map (fun pair => pair.1.run 0 (fun _ => none)) = some ([value σ],false)

theorem initialization :
    StartRows .jugs (jug 0 0) ∧ StartRows .reservoir (bin 1 false 2) :=
  ⟨⟨by rfl',by rfl'⟩,⟨by rfl',by rfl'⟩⟩

-- At a positive tank value the addition always overflows if reached.
-- The middle row uses both helpers, shorthand and the old tank field.
theorem disabled :
    Rows .reservoir (bin 1 false 2)
      [bin 1 false 2,bin 0 true 3,bin 1 false 2] false := ⟨by rfl',by rfl'⟩

theorem reached :
    Rows .reservoir (bin 1 true 2)
      [bin 1 true 2,bin 0 false 3,bin 1 true 2] true := ⟨by rfl',by rfl'⟩

theorem boundary :
    Rows .reservoir (bin 1 true 0)
      [bin 1 true 0,bin 0 true 0,bin 0 false 1,bin 1 true 0] false := ⟨by rfl',by rfl'⟩


-- This finite replay is a regression independent of the universal
-- derivation above. Check every candidate including repeated self-loops.
def points : List (Int × Int) :=
  (List.range 6).flatMap (fun b => (List.range 4).map (fun t => (Int.ofNat b,Int.ofNat t)))

def expected (p : Int × Int) :=
  let (b,t) := p
  let toBig := min (b+t) 5
  let toSmall := min (b+t) 3
  [jug b 3,jug 5 t,jug b 0,jug 0 t,jug toBig (b+t-toBig),jug (b+t-toSmall) toSmall]

theorem replay :
    points.length = 24 ∧ points.Nodup ∧
    points.map (fun p => source .jugs (jug p.1 p.2)) =
      points.map (fun p => SourceSem.Run.done ((expected p).map (record "State")) false) ∧
    points.map (fun p => target .jugs (jug p.1 p.2)) =
      points.map (fun p => some ((expected p).map value,false)) := by
  exact ⟨by rfl',by decide +kernel,by rfl',by rfl'⟩

end B1.V1.Actions.Exports
