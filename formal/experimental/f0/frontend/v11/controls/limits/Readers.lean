import V11Search
import V11BehaviorQuote
import V11AssumeQuote
import V11OrbitQuote
import V11LinkImportsQuote
import V11PastQuote

/-! What every reader makes of the models of some graphs, one line each: the text of the term, by its length and its hash. -/

open Lean F0.V11

deriving instance ToExpr for OrbitContext

def say {α} [ToExpr α] (r : Except String α) : String := match r with
  | .ok c => let s := toString (toExpr c); s!"read\t{s.length}\t{s.hash}"
  | .error e => s!"refused\t{e}\t"

def said {α} [ToExpr α] (r : Except Refusal α) : String := say (r.mapError Search.describe)

def all (args : List String) : IO Unit := do
  for path in args do
    let g ← graphFile path
    for m in g.models do
      -- The term of this many starts is too deep to write. The other readers start from the same program.
      if let .ok c := readC g m then
        if c.base.starts.length > 5000 then
          let starts := c.base.starts.foldl (fun h v => mixHash h (toString (toExpr v)).hash) 0
          let rest := said (.ok { c with base := { c.base with starts := [] } })
          IO.println s!"{path}\t{m}\treadC\t{rest}\t{c.base.starts.length} starts\t{starts}"
          continue
      for (reader, line) in [
          ("readC", said (readC g m)), ("readS", said (readS g m)), ("readR finite", said (readR g m .finite)),
          ("readT", said (readT g m)), ("readF", said (readF g m)), ("readB", said (readB g m)),
          ("readP", said (readP g m)), ("readA", said (readA g m)), ("readO", said (readO g m)),
          ("normalize", say (Handle.normalize g m)), ("specialize", say (Specialize.specialize g m)),
          ("compose", say (Compose.compose g m)), ("flatten", say (Import.flatten g m))] do
        IO.println s!"{path}\t{m}\t{reader}\t{line}"
      (← IO.getStdout).flush

/-- In a thread, which gets the stack that `-s` asks for. -/
def main (args : List String) : IO Unit := do
  IO.ofExcept (← IO.wait (← IO.asTask (all args) .dedicated))
