import TupleDischarge
import FieldBoundary

namespace TupleProof
open SourceSem
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false

def clock : Surface.Graph := fixture% "clock.json"
def pulse : Surface.Graph := fixture% "pulse.json"

#time theorem clock_safe : Safe clock "hc" := by prove_tuple
#time theorem pulse_safe : Safe pulse "pulse" := by prove_tuple

def hours : List Row := (List.range 12).map fun i => [Int.ofNat (i+1)]

-- Pin both the complete start set and the sole generated slot.
theorem clock_input :
    (match read clock "hc" with
     | some p => match p.requested, p.candidate with
       | [.generated [.range 1 12]], [.generated [.range 1 12]] => decide (p.starts = hours)
       | _, _ => false
     | none => false) = true ∧
    (read clock "hc2").isNone ∧ (read clock "live").isNone := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

-- Check the extraction cap independently of source evaluation.
theorem start_limit :
    (match load pulse "pulse" with
     | .ready c _ =>
       let rows := fun n => (List.range n).map fun i =>
         Layout.row ⟨"Pulse",["level","previous"],[.int,.int]⟩ [0,Int.ofNat i]
       (extract c [] none).isNone && (extract c (rows 32) none).isSome &&
         (extract c (rows 33) none).isNone
     | _ => false) = true := by decide +kernel

end TupleProof
