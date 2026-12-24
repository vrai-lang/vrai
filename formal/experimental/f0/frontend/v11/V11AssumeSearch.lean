import V11Search
import V11Assume

/-!
# Untrusted evaluation of assumptions

Reads a model without states and prints what each assumption comes to. Nothing here is imported by a proof:
`auditRoot` rejects a root that depends on it.
-/

namespace F0.V11.Search
open SourceSem (Pred Verdict)

def answerText : Pred → String
  | .verdict .holds => "true"
  | .verdict .fails => "false"
  | .verdict .faults => "undefined"
  | .gap g => s!"gap: {gapText g}"

/-- `search <graph> <model>` prints the setting that no result covers, one line for each assumption in list order,
up to the first that is not true, and then the result. With `all` it evaluates every one. With `meant` it uses
`evalU`, which lists a range or tables of any size, so do not ask it for a range of 2^62. It exits with 0 only if
there is a result. -/
def mainA (args : List String) : IO UInt32 := do
  let (graph, model, all, meant) ← match args with
    | [g, m] => pure (g, m, false, false)
    | [g, m, "all"] => pure (g, m, true, false)
    | [g, m, "meant"] => pure (g, m, false, true)
    | _ => throw (.userError "usage: graph model [all | meant]")
  let c ← match readA (← graphFile graph) model with
    | .ok c => pure c
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  if let some i := c.expect then IO.println s!"uncovered\texpect@{i}"
  let mut result := s!"checked\t{c.assumptions.length}"
  let mut code : UInt32 := 0
  let mut open_ := true
  for a in c.assumptions do
    unless open_ || all do break
    let begin_ ← IO.monoMsNow
    let r := if meant then c.answerU a else c.answer a
    let text := answerText r
    IO.println s!"assumption\t{a.at_.position}.{a.at_.index}\t{a.name}\t{text}\t{(← IO.monoMsNow) - begin_}"
    (← IO.getStdout).flush
    if open_ then
      match r with
      | .verdict .holds => pure ()
      | .verdict .fails => result := s!"false\t{a.at_.index}"; open_ := false
      | .verdict .faults => result := s!"fault\t{a.at_.index}"; open_ := false
      | .gap _ => result := s!"gap\t{a.at_.index}\t{text}"; open_ := false; code := 1
  IO.println result
  return code

end F0.V11.Search
