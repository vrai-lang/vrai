import Integrated
import SemQuote

namespace F0.Modules.Kernel
open Surface
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- Only decoding uses IO. Every theorem reduces the resolver on the quoted
-- parser graph, without an externally flattened intermediate result.
elab "inputFile% " name:str : term => do
  SourceSem.quoteGraph (← IO.FS.readFile (name.getString ++ ".json"))

def consumer : Graph := inputFile% "consumer"

def childOk : Bool := Id.run do
  let .ok p := Frontend.Integrated.read consumer "child" | return false
  let keys := p.metadata.excluded.filterMap fun
    | (.set k _ _,_) => some k.text
    | _ => none
  let .ready _ [.record _ ["x"] (.cons (.int 4) .nil)] := SourceSem.load p.graph "child"
    | return false
  return keys == ["fairness","properties"]

theorem child : childOk = true := by decide +kernel

def failure (g : Graph) (m : String) : Option String :=
  match Frontend.Integrated.read g m with
  | .error why => some why
  | .ok _ => none

theorem grandchild : failure consumer "grandchild" = some "restricted: constraints" := by
  decide +kernel

def paints : Graph := inputFile% "paint"

def colorOk : Bool := Id.run do
  let .ok r := resolve paints "paint" | return false
  let .ready ctx [_] := SourceSem.load r.graph "paint" | return false
  let .mk [] (.mk (.struct _ _ [(_,some (.mk (.path a) _))] _) _) _ := ctx.frame.init.body
    | return false
  let .mk [] (.mk (.struct _ _ [(_,some (.mk (.path b) _))] _) _) _ := ctx.frame.next.body
    | return false
  return a.segments.map (·.text) == ["cases/palette.spock#Red"] &&
    b.segments.map (·.text) == ["cases/palette.spock#Color","cases/palette.spock#Blue"]

theorem expectedOwner : colorOk = true := by decide +kernel

-- Move an imported constructor out of the field that supplies its type.
-- A global scan for a matching spelling would incorrectly accept this.
def untyped : Graph :=
  { paints with files := paints.files.map fun f =>
    if f.path != paints.entry then f else
    { f with ast := ⟨f.ast.items.map fun
      | .impl b => .impl { b with items := b.items.map fun fn =>
          let x := { fn.name with text := "Blue" }
          let body := Block.mk [] (.mk (.path ⟨[x],x.span⟩) x.span) fn.span
          { fn with body } }
      | i => i⟩ } }

theorem hidden : failure untyped "paint" = some "modules: unresolved name Blue" := by
  decide +kernel

def starts (g : Graph) (m : String) : Bool :=
  match Frontend.Integrated.read g m with
  | .error _ => false
  | .ok p => match SourceSem.load p.graph m with
    | .ready _ (_ :: _) => true
    | _ => false

def linked (g : Graph) (m : String) : Bool :=
  match resolve g m with
  | .ok r => r.graph.models == [m] && r.graph.files.length == 1
  | .error _ => false

end F0.Modules.Kernel
