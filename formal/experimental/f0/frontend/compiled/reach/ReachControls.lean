import BoundedReach
import Surface.Json

namespace F0.V11.Compiled.ReachChecks

def fixture (file : String) : IO Surface.Graph := do
  let json ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  unless g.entry == file && g.files.map (·.path) == [file] do
    throw (IO.userError s!"unexpected graph paths for {file}")
  return g

def state (n : Int) : V := .con 0 [.int n]

def values (ns : List Int) : List V := ns.map state

def limits : ReachLimits := ⟨4, 8, 16, 32, 4096, 1024⟩

def stop (c : RefineContext) (lim : ReachLimits) (want : ReachStop) : IO Unit := do
  let .error got := BoundedReach.explore c lim | throw (IO.userError s!"expected stop {repr want}")
  unless got = want do throw (IO.userError s!"expected {repr want}, got {repr got}")
  IO.println s!"PASS reach expected={repr want} observed={repr got}"

def controls (g : Surface.Graph) : IO Unit := do
  let .ok c := readR g "step" .finite | throw (IO.userError "reader")
  let .ok (.closed t vs rows) := BoundedReach.explore c limits | throw (IO.userError "expected closed tree")
  unless t.count == 2 && vs.all t.has && decide (vs = values [0, 1] ∧ rows = [values [1], values [0]]) do
    throw (IO.userError "wrong sorted states or aligned rows")
  IO.println "PASS reach expected=0,1 rows=1,0 observed=0,1 rows=1,0"
  stop c { limits with starts := 0 } .starts
  stop c { limits with fanout := 0 } .fanout
  stop c { limits with states := 1 } .states
  stop c { limits with steps := 1 } .steps
  -- Each value costs five bytes, the header four, each node with
  -- its vector entry twelve, each singleton row six.
  stop c { limits with bytes := 39 } .bytes
  let exact : ReachLimits := ⟨1, 1, 2, 2, 40, limits.fuel⟩
  let .ok (.closed _ _ _) := BoundedReach.explore c exact | throw (IO.userError "exact bounds")
  IO.println "PASS reach expected=closed observed=closed starts=1 fanout=1 states=2 edges=2 bytes=40"
  stop c { limits with fuel := 4 } .fuel
  stop c { limits with fuel := 0 } .fuel
  -- Malformed resolved inputs cannot arise from this export. Exercise
  -- the standalone traversal's defensive checks without changing it.
  let p := c.steps.context.base
  let replace := fun (b : Program) => { c with steps := { c.steps with context := ⟨b, []⟩ } }
  stop (replace { p with starts := [] }) limits .noStart
  let replaceNext := fun (a : Act) =>
    replace { p with next := 0, prog := { p.prog with acts := [a] } }
  stop (replaceNext .unused) limits .expansion
  stop (replaceNext (.call 0 [])) limits .depth
  stop (replaceNext (.call 1 [])) limits .gap

end F0.V11.Compiled.ReachChecks
