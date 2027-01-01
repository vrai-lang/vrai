import OddsMany
import Surface.Json

/-! Independent examples for the composition lemma, outside its imports.
The ranks are test inputs only. The source reader supplies keys and goals. -/
namespace F0.V11.Compiled.OddsMany.Tests

def state (n : Int) : V := .con 0 [.int n]
def draw (n : Int) : Map Nat := .node .leaf (state 0) 1 (.node .leaf (state n) 0 .leaf)
def zero (n : Int) : Map Nat := .node .leaf (state n) 0 .leaf
def cover : Tree := .node (.node .leaf (state 0) .leaf) (state 1) (.node .leaf (state 2) .leaf)
def five : Tree := .node cover (state 3) (.node .leaf (state 4) .leaf)
def limits : OddsLimits := ⟨5, 24⟩

def read (g : Surface.Graph) (name : String) : IO ProbContext := do
  let .ok c := readD g name | throw (.userError s!"unreadable {name}")
  unless (settingsD g name).isNone && c.free do throw (.userError "non-free example")
  return c

def expected (name : String) (c : ProbContext) (t : Tree) (es : List Evidence)
    (want : List Int) : IO Unit := do
  let some rows := report c t limits es | throw (.userError s!"refused {name}")
  let mut actual : List Int := []
  for a in rows, i in [:rows.length] do
    unless a.tag.place.index == i do throw (.userError "order")
    match a.out with
    | .holds [k] =>
      unless decide (k = a.tag.place) do throw (.userError "crossed positive")
      actual := actual ++ [-1]
    | .refuted k (.con 0 [.int n]) =>
      unless decide (k = a.tag.place) do throw (.userError "crossed loss")
      actual := actual ++ [n]
    | _ => throw (.userError "shape")
  unless actual == want do throw (.userError s!"{name}: {actual} != {want}")
  IO.println s!"PASS {name} (-1 holds, otherwise failing start) {actual}"

def reject (why : String) (c : ProbContext) (es : List Evidence) (t := cover) : IO Unit := do
  unless (report c t limits es).isNone do throw (.userError s!"accepted {why}")
  IO.println s!"REFUSED {why}"

def exercise (g : Surface.Graph) : IO Unit := do
  let c ← read g "junction"
  let [a,b,d,f] := c.judged.map label | throw (.userError "four occurrences required")
  let yes : Evidence := ⟨a, ⟨.leaf, draw 1⟩, none⟩
  let allWin : Evidence := ⟨b, ⟨draw 1, .leaf⟩, none⟩
  let loses : Evidence := ⟨d, ⟨draw 1, draw 2⟩, some (state 0)⟩
  let again := { yes with tag := f }
  let es := [yes, allWin, loses, again]
  expected "junction" c cover es [-1,-1,0,-1]
  expected "only expect changed" (← read g "with_expect") cover es [-1,-1,0,-1]
  reject "empty evidence" c []
  reject "empty questions" { c with judged := [] } []
  reject "missing" c [yes, allWin, loses]
  reject "extra" c (es ++ [yes])
  reject "reused occurrence" c [yes, allWin, loses, yes]
  reject "crossed labels" c [allWin, yes, loses, again]
  reject "operator" c ({ yes with tag := { a with quantifier := .almostSurely } } :: es.tail)
  reject "goal" c ({ yes with tag := { a with goal := a.goal + 1 } } :: es.tail)
  reject "relabeled ranks" c [yes, { yes with tag := b }, loses, again]
  reject "non-start" c [yes, allWin, { loses with loss := some (state 2) }, again]
  reject "winning start" c ({ yes with loss := some (state 0) } :: es.tail)
  reject "missing exit" c es (.node .leaf (state 0) (.node .leaf (state 1) .leaf))
  let w ← read g "waiting"
  reject "changed arms with old ranks" w es
  let waitAll : Evidence := ⟨b, ⟨zero 1, .leaf⟩, some (state 0)⟩
  let waitSure : Evidence := ⟨d, ⟨zero 1, .node .leaf (state 0) 0 (zero 2)⟩, some (state 0)⟩
  expected "wait" w cover [yes, waitAll, waitSure, again] [-1,0,0,-1]
  let both ← read g "second_start"
  reject "only first start" both es
  expected "second start" both cover (es.map fun e => { e with loss := some (state 2) }) [2,2,2,2]
  let separate ← read g "separate"
  let [l,r] := separate.judged.map label | throw (.userError "two questions required")
  let left : Evidence := ⟨l, ⟨.leaf, .node (draw 1) (state 3) 0 .leaf⟩, none⟩
  let right : Evidence := ⟨r, ⟨.leaf, .node (draw 2) (state 4) 0 .leaf⟩, none⟩
  expected "two schedulers" separate five [left, right] [-1,-1]
  let fault ← read g "undefined_goal"
  let [q] := fault.judged.map label | throw (.userError "missing fault question")
  let [problem] := fault.judged | throw (.userError "fault entry")
  unless decide (goalErrorD problem (state 2) = some OddsError.goalFault) do
    throw (.userError "expected reachable division fault")
  reject "undefined goal" fault [{ yes with tag := q }]

end F0.V11.Compiled.OddsMany.Tests

def main : IO Unit := do
  match Lean.Json.parse (← IO.FS.readFile "Arms.json") >>= Surface.decodeGraph with
  | .ok g => F0.V11.Compiled.OddsMany.Tests.exercise g
  | .error why => throw (.userError why)
