import ActionPair
import SurfaceQuote

namespace B1.V1.Actions.Exports
open Surface F0029 Receiver SetupProof

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 100

elab "actionGraph% " id:str : term => do
  F0029.quoteGraph (← IO.FS.readFile (id.getString ++ "/graph.json"))

inductive Sample where
  | jugs | reservoir

def graph : Sample → Graph
  | .jugs => actionGraph% "die_hard"
  | .reservoir => actionGraph% "reservoir"

def model : Sample → String
  | .jugs => "die_hard"
  | .reservoir => "reservoir"

def cmd (s : Sample) : _root_.Scope.Invocation :=
  ⟨model s,[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model",model s),("root",".")]⟩

def original (s : Sample) := (header (graph s) (cmd s)).get (by cases s <;> rfl')
def candidate (s : Sample) := (classify (graph s) (cmd s)).get (by cases s <;> rfl')
def input (s : Sample) := (Frame.selectInput (graph s) (model s)).get (by cases s <;> rfl')
def ready (s : Sample) :=
  match SourceSem.load (graph s) (model s) with
  | .ready ctx starts => some (ctx,starts)
  | _ => none
def loaded (s : Sample) := (ready s).get (by cases s <;> rfl')
def context (s : Sample) := (loaded s).1
def cols (s : Sample) := columns (original s).state

theorem formed (s : Sample) :
    Formed (graph s) (cmd s) (original s) (candidate s) ∧ Within (candidate s).cost := by
  obtain ⟨⟨h,spec⟩,room⟩ := classify_iff.mp
    (show classify (graph s) (cmd s) = some (candidate s) from (Option.some_get _).symm)
  have eq : h = original s := Option.some.inj (spec.original.symm.trans (Option.some_get _).symm)
  exact ⟨eq ▸ spec,room⟩

theorem frame (s : Sample) :
    SourceSem.load (graph s) (cmd s).model = .ready (context s) (loaded s).2 ∧
    Crossed (graph s) (cmd s) (original s) (context s) (input s) ∧
    agrees (graph s) (cmd s).model (candidate s).reading.layout = true := by
  cases s <;> exact ⟨by rfl',⟨by rfl',⟨by rfl',by rfl',⟨by rfl',by rfl'⟩,
    ⟨by rfl',by rfl'⟩⟩,by rfl',by rfl',by rfl',by rfl'⟩,by rfl'⟩

theorem actions (s : Sample) :
    cross (graph s) (cmd s) (candidate s).reading.layout = true ∧
    Agreement (graph s) (cmd s).model (candidate s).reading.layout ∧
    BuiltPair (graph s) (cmd s) (original s) (candidate s) (context s) (input s)
      (context s).frame.init (context s).frame.next := by
  obtain ⟨ok,bound⟩ := formed s
  obtain ⟨load,read,identity⟩ := frame s
  obtain ⟨cr,ag⟩ := crossing (g := graph s) (c := cmd s) (q := candidate s)
    ⟨⟨_,ok⟩,bound⟩ identity
  exact ⟨cr,ag,fromFrame ok bound load read⟩


def globalsLayout (s : Sample) :=
  match Pass.first (base (original s).state) (globals (original s).items) with
  | .ok (l,[]) => some l
  | _ => none

-- Specialize both tables to empty for direct execution. No method
-- resolution or later request selection is used to obtain these bodies.
def code (s : Sample) : Option (Machine.Step × Machine.Step) := do
  let layout ← globalsLayout s
  let l := unscoped layout []
  let first ← Machine.runBlock l [] false l.owner (context s).frame.init
  let second ← Machine.runBlock l [] true l.owner (context s).frame.next
  return (first.body,second.body)

theorem emitted (s : Sample) :
    ∃ x y, code s = some (x,y) ∧
      Nonempty (Machine.Body (fun _ => none) x (packed (cols s))) ∧
      Nonempty (Machine.Body (Machine.Context.receiver (packed (cols s))) y (packed (cols s))) ∧
      (∀ depth, Agrees (cols s) (context s)
        (SourceSem.runBody (context s) none (context s).frame.init)
        (x.run depth (fun _ => none))) ∧
      ∀ σ : State (cols s), Receiver.Matches σ → ∀ depth,
        Agrees (cols s) (context s)
          (SourceSem.step (context s) (record (context s).frame.state.name.text σ))
          (y.run depth (ambient σ)) := by
  obtain ⟨_,_,_,last,_,done,_,_,_,_,_,all⟩ := actions s
  obtain ⟨x,y,init,next⟩ := all [] []
  refine ⟨x,y,?_,init.evidence,next.evidence,init.run,next.run⟩
  simp only [code,globalsLayout,done.firstPass,bind,Option.bind_some,init.read,next.read]
  rfl

end B1.V1.Actions.Exports
