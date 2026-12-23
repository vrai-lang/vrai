import B1V1Kernel
import B1V1Matrix
import B1OrdinaryTactic

/- Private, single-input F0029 experiment. The parent owns the independent
   identity and the hash of its retained bytes. No receipt is written here. -/
namespace B1.V1.Scheduled.Provider
open scoped B1.OrdinaryProof

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option cbv.maxSteps 1100000
set_option pp.maxSteps 150

structure Stage where
  expected : CertifiedRun.Identity
  input : String
  read : WireRead
  deriving Lean.ToExpr

private def utf8 (file : String) : IO String := do
  let bytes ← IO.FS.readBinFile file
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8")
  unless text.toUTF8 == bytes do throw (IO.userError "lossy input")
  return text

-- Each expansion reopens the three independent parent inputs. The issuer
-- and layout are checked by the pinned reader, never provided by a selector.
private def readStage : IO Stage := do
  let raw ← IO.ofExcept (Lean.Json.parse (← utf8 "expected.json"))
  let expected : CertifiedRun.Identity ← IO.ofExcept (Lean.fromJson? raw)
  unless Lean.toJson expected == raw do throw (IO.userError "wrong parent identity shape")
  let input ← utf8 "input"
  unless F0029.RustSearch.digest input do throw (IO.userError "bad packet digest")
  let read ← IO.ofExcept (Matrix.read expected (← utf8 "packet.json"))
  return ⟨expected,input,read⟩

elab "stageRead%" : term => do
  return Lean.toExpr (← readStage)

def first : Stage := stageRead%
theorem confirmed : first.read.confirmed first.expected = true := by decide +kernel

def second : Stage := stageRead%
theorem unchanged : second = first := by kernel_rfl
theorem ordinary : Ordinary second.read.packet.graph second.read.packet.call := by b1_ordinary

theorem verified : Verified second.expected first.read second.read := by
  exact Kernel.establish (by rw [unchanged]; exact confirmed)
    (congrArg Stage.read unchanged) ordinary

theorem verdict : type_of% (Verified.verdict verified) := Verified.verdict verified

end B1.V1.Scheduled.Provider
