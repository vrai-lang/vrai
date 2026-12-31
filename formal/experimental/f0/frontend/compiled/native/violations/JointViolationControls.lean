import JointViolation
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.JointViolation

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``linear, ``edge, ``branch] do
    let axs ← collectAxioms root
    unless axs.all (fun ax => [``propext, ``Classical.choice, ``Quot.sound].contains ax) do
      throwError "unexpected dependency {root} {axs.toList}"
    logInfo m!"AXIOMS {root} {axs.toList}"

private def checkLoop (g : Surface.Graph) : IO Unit := do
  match h : readB g "first_bad" with
  | .error _ => throw (IO.userError "linear reader")
  | .ok c =>
    have bound : BoundB g "first_bad" c.program.scope c := ⟨h, rfl⟩
    let test := linear c bound
    let zero := V.con 0 [.int 0]
    let one := V.con 0 [.int 1]
    let loop : Loop V := ⟨[], zero, [one]⟩
    let k : Occurrence := ⟨2, 0⟩
    let .ok _ := test k loop none | throw (IO.userError "expected checked loop")
    for (why, slot, l) in [
        ("wrong position", { k with position := 1 }, loop),
        ("holding neighbor", { k with index := 1 }, loop),
        ("foreign loop", k, { loop with tail := [.con 0 [.int 99]] }),
        ("unfair stutter", k, { loop with tail := [] })] do
      let .error "linear witness" := test slot l none | throw (IO.userError why)
      IO.println s!"REFUSED {why}"

private def run : IO Unit := do
  let raw ← IO.FS.readFile "joint.spock.json"
  let g ← IO.ofExcept (Lean.Json.parse raw >>= Surface.decodeGraph)
  checkLoop g
  let src ← IO.FS.readBinFile "joint.spock"
  for (model, version, kind, pos, idx) in [
      ("first_bad", 6, "loop", 2, 0), ("middle_bad", 6, "loop", 2, 1),
      ("last_bad", 6, "loop", 2, 2), ("twice_bad", 6, "loop", 2, 0),
      ("broken_rule", 6, "step", 2, 1), ("bad_start", 8, "branch", 0, 1),
      ("bad_path", 8, "branch", 0, 0), ("branch_step", 8, "step", 3, 1)] do
    let r : RequestBytes := ⟨version, "fixture", "joint.spock", [⟨"joint.spock", src, "fixture"⟩],
      raw.toUTF8, model, .plain, ⟨10000, 10000, 67108864, 30000⟩⟩
    let .error why := Joint.run r g | throw (IO.userError s!"false holds {model}")
    let reason := match why with
      | .invalid s | .unsupported s | .exhausted s => s
    IO.println s!"EXPECT {model} {kind} {pos}.{idx}, positive route stopped at {reason}"
    let .error _ := recheck r g (.exhausted "steps") | throw (IO.userError "exhaustion")
    let result ← IO.ofExcept (recheck r g why)
    let (actual, k) := match result with
      | .linear k .. => ("loop", k)
      | .branch k .. => ("branch", k)
      | .edge rules i .. => ("step", Occurrence.mk rules.position i)
    unless actual == kind && k.position == pos && k.index == idx do
      throw (IO.userError s!"unexpected {model} {actual} {k.position}.{k.index}")
    IO.println s!"CHECKED {model} {kind} {pos}.{idx}"

#eval run

end F0.V11.Compiled.JointViolation
