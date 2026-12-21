import PredicateDeclaration
import ActionExports

namespace B1.V1.Methods.Alarm
open Surface F0029 Receiver Actions SetupProof

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def graph : Graph := actionGraph% "alarm"
def cmd : _root_.Scope.Invocation :=
  ⟨"alarm",[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model","alarm"),("root",".")]⟩
def original := (header graph cmd).get (by rfl')
def candidate := (classify graph cmd).get (by rfl')
def input := (Frame.selectInput graph cmd.model).get (by rfl')
def loaded := (match SourceSem.load graph cmd.model with
  | .ready ctx starts => some (ctx,starts)
  | _ => none).get (by rfl')
def ctx := loaded.1
def cs := columns original.state

theorem formed : Formed graph cmd original candidate ∧ Within candidate.cost := by
  obtain ⟨⟨h,s⟩,room⟩ := classify_iff.mp
    (show classify graph cmd = some candidate from (Option.some_get _).symm)
  have eq : h = original := Option.some.inj (s.original.symm.trans (Option.some_get _).symm)
  exact ⟨eq ▸ s,room⟩

theorem frame :
    SourceSem.load graph cmd.model = .ready ctx loaded.2 ∧ Crossed graph cmd original ctx input :=
  ⟨by rfl',⟨by rfl',⟨by rfl',by rfl',⟨by rfl',by rfl'⟩,
    ⟨by rfl',by rfl'⟩⟩,by rfl',by rfl',by rfl',by rfl'⟩⟩

def layout := (Pass.first (base original.state) (globals original.items)).toOption.get (by rfl')

-- Every method, any preceding methods and any related state. The
-- concrete observations below do not participate in this derivation.
theorem all : Available original ctx layout.1 := by
  obtain ⟨_,last,_,done,_⟩ := fromFrame formed.1 formed.2 frame.1 frame.2
  have eq : layout.1 = last := by
    have hit : some layout = (Pass.first (base original.state) (globals original.items)).toOption :=
      by rfl'
    rw [done.firstPass] at hit
    change some layout = some (last,[]) at hit
    exact congrArg Prod.fst (Option.some.inj hit)
  rw [eq]
  exact available formed.1 formed.2 frame.1 frame.2 done

def quiet := (select original "quiet").get (by rfl')
def state (active : Bool) (count : Int) : State cs := fun i =>
  if i.val = 0 then (.bool active,.bool active) else (.int count,.int count)
def source (σ : State cs) := SourceSem.evalBlock SourceSem.budget ctx (initial ctx σ) quiet.body
def run (σ : State cs) :=
  (Machine.scopedValue layout.1 true quiet).map (fun d => d.body.eval 0 (ambient σ))

theorem branches :
    source (state false 1) = .ok (.bool true) ∧ run (state false 1) = some (.ok (.bool true)) ∧
    source (state true 1) = .fault ∧ run (state true 1) = some .err ∧
    source (state true 0) = .ok (.bool true) ∧ run (state true 0) = some (.ok (.bool true)) :=
  ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by rfl'⟩

-- A successful loop can hide a rejected declaration. Check that the
-- malformed declaration actually disappears and that its control appends.
def keys (f : FnItem) :=
  (forIn [f] layout.1 B0.methodStep).toOption.map (fun l => l.methods.map (·.key))

theorem skip :
    keys quiet = some ["quiet"] ∧
    Machine.scopedValue layout.1 false quiet = none ∧
    Machine.resolveValue layout.1 true {quiet with isSpec := true} = none ∧
    keys {quiet with isSpec := true} = some [] ∧
    SourceSem.evalBlock 0 ctx (initial ctx (state true 1)) quiet.body = .gap .fuel :=
  ⟨by rfl',by rfl',by rfl',by rfl',by rfl'⟩

end B1.V1.Methods.Alarm
