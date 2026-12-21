import ScalarData
import ScalarSchedule
import ScalarPolicy
import ScalarStep
import ModelCheck
import Surface.Check.Model

namespace B1.V1.Tests
open Surface F0029

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option pp.maxSteps 100

def invocation := strict "probe"

def targets (g : Graph) : Bool := Id.run do
  let some h := header g invocation | return false
  let some q := classify g invocation | return false
  let fs := globals h.items
  let picked := q.reading.uses.filter (·.space == .helper)
  return fs.map (·.name.text) == ["lower","cap"] &&
    picked.map (·.target) == fs.map (fun f => Lex.Binder.mk f.name.text f.name.span .int)

def denied (g : Graph) : Bool := Id.run do
  let some h := header g invocation | return false
  return (Lex.resolveAll (schedule h)).isNone && (classify g invocation).isNone

def first := sourceGraph% "implFirst"
def middle := sourceGraph% "implMiddle"
def lastImpl := sourceGraph% "implLast"

-- The existing lexical pass is order-sensitive without the schedule.
example : (scope first invocation).isNone = true ∧
    (scope lastImpl invocation).isSome = true := by decide +kernel
example : [first,middle,lastImpl].all targets = true := by decide +kernel

-- Exercise the frame premise of Formed.lookup on the unmodified graph.
def originalList (g : Graph) : Prop :=
  match header g invocation, SourceSem.load g "probe" with
  | some h, .ready ctx _ => ctx.frame.functions = globals h.items
  | _, _ => False

example : originalList first := by rfl
example : originalList middle := by rfl
example : originalList lastImpl := by rfl

example : [sourceGraph% "forward",sourceGraph% "selfCycle",sourceGraph% "mutual",
    sourceGraph% "capture",sourceGraph% "receiver",sourceGraph% "duplicate"].all denied = true := by
  decide +kernel

def off := sourceGraph% "disabled"
def onGraph := sourceGraph% "enabled"

def oldRoute (g : Graph) : Bool :=
  match B0.V1.route g "probe" with
  | .ok .source => true
  | _ => false

def policyRefusal (g : Graph) : Bool :=
  !policy g && (read g invocation).isNone && (classify g invocation).isNone

example : oldRoute off = true ∧ policyRefusal off = true := by decide +kernel
example : oldRoute (sourceGraph% "disabledRanges") = false ∧
    policyRefusal (sourceGraph% "disabledRanges") = true := by decide +kernel
example : oldRoute onGraph = false ∧ Eligible onGraph invocation :=
  ⟨by decide +kernel,eligible_iff.mp (by decide +kernel)⟩

-- The effective policy and every slot still agree after substitution.
-- The independent frame and the source crossing must both detect it.
private def detects (g : Graph) (other : Layout) : Bool :=
  ordered other && SourceSem.Outcome.agrees g "probe" other.binding &&
    !agrees g "probe" other && !cross g invocation other

def provenance (implicitGraph explicitGraph : Graph) (δ : Nat) : Bool := Id.run do
  let some a := classify implicitGraph invocation | return false
  let some b := classify explicitGraph invocation | return false
  let l := a.reading.layout
  let r := b.reading.layout
  let .absent := l.binding.deadlock | return false
  let .explicit 3 true lo hi := r.binding.deadlock | return false
  let some h := header explicitGraph invocation | return false
  let some (ModelEntry.set key (.mk (.bool true) span) _) := h.selected.entries[3]? | return false
  let moved := {r with binding := {r.binding with deadlock := .explicit 2 true lo hi}}
  let shifted := {r with binding := {r.binding with deadlock := .explicit 3 true (lo+1) (hi+1)}}
  return key.text == "deadlock" && lo == span.lo && hi == span.hi && lo < hi &&
    l.delta == δ && l.sites.map Site.physical == [δ] &&
    l.binding.generated.length == 2 * δ &&
    decide ({l with binding := {l.binding with deadlock := r.binding.deadlock}} = r) &&
    cross implicitGraph invocation l && cross explicitGraph invocation r &&
    detects implicitGraph r && detects explicitGraph l &&
    detects explicitGraph moved && detects explicitGraph shifted

example : provenance (sourceGraph% "defaultFlags") onGraph 0 = true := by decide +kernel
example : provenance (sourceGraph% "defaultRanges") (sourceGraph% "enabledRanges") 1 = true := by
  decide +kernel

-- The two files differ only at the final written policy. Use the actual
-- old next terms and requests, and the independently loaded enabled frame.
def fourStates : Bool := Id.run do
  let .ok old := B0.classify B0.installed off "probe" | return false
  let .ready ctx _ := SourceSem.load onGraph "probe" | return false
  let p := old.program
  unless p.fields.map Ident.text == ["p","q"] && p.requests.length == 1 do return false
  let encode := flags p.fields "S"
  for (a,b) in [(false,false),(false,true),(true,false),(true,true)] do
    let σ : B0.State p.fields.length := fun i => if i.val == 0 then a else b
    let next := B0.advance p σ
    let now := encode σ
    unless List.ofFn next == [!b,a] && B0.observations p σ == [!a] &&
        decide (SourceSem.step ctx now = .done [encode next] false) &&
        decide (SourceSem.preds ctx now = (B0.observations p σ).map
          (fun b => SourceSem.predOf (.ok (.bool b)))) do return false
  return true

example : fourStates = true := by decide +kernel

#eval show IO Unit from do
  for id in ["implFirst","implMiddle","implLast","enabled","defaultFlags","defaultRanges",
      "enabledRanges","die_hard"] do
    let g ← load id
    let [m] := g.models | throw (IO.userError id)
    let c := strict m
    let some q := classify g c | throw (IO.userError s!"{id} admission")
    unless cross g c q.reading.layout do throw (IO.userError s!"{id} crossing")
    unless (Surface.Check.checkModel g m false).toOption.isSome do
      throw (IO.userError s!"{id} ordinary checker")
    unless (Machine.produce g m).isSome do throw (IO.userError s!"{id} production")
    IO.println s!"{id} admission, original frame, ordinary checker and structural production OK"

end B1.V1.Tests
