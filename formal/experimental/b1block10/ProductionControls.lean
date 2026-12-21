import ProductionPlan
import ActionExports
import ModelMeaning

namespace B1.V1.Production.Controls
open Surface F0029 Receiver

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 100

def original : Graph := actionGraph% "order"

-- Copy a whole expression including the two path components and spans.
def repeatSite : ModelEntry → ModelEntry
  | .set key (.mk (.seq [a,b,_]) span) sp => .set key (.mk (.seq [a,b,a]) span) sp
  | e => e

def sample : Bool → Graph
  | false => original
  | true => { original with files := original.files.map fun f =>
      { f with ast := ⟨f.ast.items.map fun
        | .model m => .model { m with entries := m.entries.map repeatSite }
        | item => item⟩ } }

def cmd : _root_.Scope.Invocation :=
  ⟨"order",[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model","order"),("root",".")]⟩

def candidate (b : Bool) := (classify (sample b) cmd).get (by cases b <;> rfl')
def layout (b) := (candidate b).reading.layout

theorem both (b : Bool) :
    ∃ h u fr σ p ts, Plan (sample b) cmd h (candidate b) u fr σ p ts := by
  obtain ⟨⟨h,s⟩,room⟩ := classify_iff.mp
    (show classify (sample b) cmd = some (candidate b) from (Option.some_get _).symm)
  exact ⟨h,plan s room⟩

def swap {α} : List α → List α
  | [a,b,c] => [c,b,a]
  | _ => []

def wrong (l : Layout) := { l with sites := swap l.sites }

theorem identity (b : Bool) :
    let l := layout b
    l.delta = 0 ∧ l.sites.map (·.written.index) = [0,1,2] ∧
    l.sites.map (·.written.key) = [["Switch","q"],["Switch","p"],["Switch","q"]] ∧
    (l.sites[0]?.map (·.path) == l.sites[2]?.map (·.path)) = b ∧
    cross (sample b) cmd l = true ∧ cross (sample b) cmd (wrong l) = false := by
  cases b <;> dsimp only
  all_goals repeat' first | apply And.intro | rfl'

def u := (Frame.selectInput original cmd.model).get (by rfl')
def p := (Machine.resolveInput original cmd.model u).toOption.get (by rfl')
def read (m : Machine.Program) :=
  (m.requests u.invs).map fun ts => ts.map fun t => t.eval 0 (Machine.Source.bind (.int 1))
def swapped : Machine.Program :=
  { p with predicates := match p.predicates with
    | [(a,x),b,(c,z)] => [(a,z),b,(c,x)]
    | _ => [] }

def source :=
  match SourceSem.load original cmd.model with
  | .ready ctx [v] => some (SourceSem.preds ctx v,SourceSem.diagnose ctx v)
  | _ => none

theorem errors :
    p.methods.map (·.key) = ["p","unused","q"] ∧
    u.invs.map (·.member.text) = ["q","p","q"] ∧
    read p = some [.ok (.bool false),.err,.ok (.bool false)] ∧
    source = some ([.verdict .fails,.verdict .faults,.verdict .fails],
      .ok (some (.predicateFault 1))) ∧
    swapped.predicates.map Prod.fst = ["p","unused","q"] ∧
    read swapped = some [.err,.ok (.bool false),.err] := by
  repeat' first | apply And.intro | rfl'

end B1.V1.Production.Controls
