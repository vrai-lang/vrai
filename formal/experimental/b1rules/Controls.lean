import Models

/- The rules on a program made for them, and four refusals. -/
namespace B1.V1.Actions.Rules.Controls
open Surface F0029 Receiver SetupProof Models

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def calls : Graph := graph% "calls"
def ctx : SourceSem.Ctx := ((ready calls "calls").get (by decide +kernel)).1
def core := (Machine.produce calls "calls").get (by decide +kernel)
theorem admitted : (admit ctx).isSome = true := by decide +kernel
theorem linked : compiled ctx = some core.source.plan.next := by rfl'

theorem translates : Translates calls "calls" :=
  ⟨ctx,_,loads (by decide +kernel),core,by rfl',produced core admitted linked⟩

def state (a b : Int) (on : Bool) : State (columns ctx.frame.state) := fun i =>
  match i.val with
  | 0 => (.int a,.int a)
  | 1 => (.int b,.int b)
  | _ => (.bool on,.bool on)

theorem related (a b on) : Receiver.Matches (state a b on) := by
  intro i
  match i with
  | ⟨0,_⟩ => exact .int a
  | ⟨1,_⟩ => exact .int b
  | ⟨2,_⟩ => exact .flag on

-- At a = 0 the remainder faults. The four other candidates stay, in source
-- order, with the repeated one, and the caller's local does not reach bump.
def row (a b : Int) (on : Bool) := record ctx.frame.state.name.text (state a b on)
theorem beside : SourceSem.step ctx (row 0 0 true) =
    .done [row 1 0 true,row 1 0 true,row 0 0 false,row 1 0 true] true := by rfl'

def out (k : Pipeline.Model) := k.evA (Pipeline.Model.env (value (state 0 0 true))) k.next

theorem translated_fault : ∃ rows, (out core.model) = (rows,true) ∧ rows.length = 4 := by
  obtain ⟨_,eq,len⟩ := faults (produced core admitted linked _ (related 0 0 true))
  have := beside.symm.trans eq
  injection this with a b
  exact ⟨_,Prod.ext rfl b.symm,len.symm.trans (congrArg List.length a.symm)⟩

def Refused (k : Pipeline.Model) : Prop :=
  ¬ Agrees (columns ctx.frame.state) ctx (SourceSem.step ctx (row 0 0 true)) (out k)
theorem no (k : Pipeline.Model) (h : out core.model ≠ out k) : Refused k :=
  refused (produced core admitted linked _ (related 0 0 true)) h

-- Another order, a missing repetition and a removed fault are all refused.
def order := (Machine.produce (graph% "calls_order") "calls").get (by decide +kernel)
def once := (Machine.produce (graph% "calls_once") "calls").get (by decide +kernel)
def calm := (Machine.produce (graph% "calls_fault") "calls").get (by decide +kernel)
theorem order_refused : Refused order.model := no _ (by decide +kernel)
theorem once_refused : Refused once.model := no _ (by decide +kernel)
theorem calm_refused : Refused calm.model := no _ (by decide +kernel)

-- A call may enter only an earlier method, like in the producer.
def frame (g : Graph) : Option SourceSem.Ctx := (ready g "calls").map Prod.fst
theorem forward_refused : (frame (graph% "calls_forward")).any
    (fun c => (admit c).isNone && (compiled c).isNone) = true := by decide +kernel
theorem recursive_refused : (frame (graph% "calls_recursive")).any
    (fun c => (admit c).isNone && (compiled c).isNone) = true := by decide +kernel

end B1.V1.Actions.Rules.Controls
