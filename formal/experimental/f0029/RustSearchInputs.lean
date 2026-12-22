import RustSearchPacket
import FiniteVerdict
import ScopeReceipt
import Pipeline.Lowering.Check

namespace F0029.RustSearch
open Pipeline

def limits : _root_.Scope.Limits := ⟨127⟩

def Packet.call (p : Packet) : _root_.Scope.Invocation := ⟨p.id.model,p.options⟩

-- Lean.Json's general equality uses a partial function. Here only an
-- empty array is valid, so this check also reduces in the kernel.
def emptyArray : Lean.Json → Bool
  | .arr xs => xs.isEmpty
  | _ => false

/-- Everything needed to check the rows against a candidate model M.
    Its provenance is a separate obligation, never inferred from lowering. -/
structure Inputs (p : Packet) (M : Model) where
  observation : Observed p
  ir : SpockIR.Ctx
  loaded : SpockIR.Ctx.load p.program = .ok ir
  lowered : Lowering.checkLowering ir M = true
  core : Machine.Checked p.graph p.id.model
  produced : Machine.produce p.graph p.id.model = some core
  ready : Finite.ready core = true
  binding : _root_.Scope.Binding
  bound : _root_.Scope.Bound limits p.graph p.call binding
  engine : binding.mode = .engineLinked

def checkedOk {α ε : Type} (why : String) (r : Except ε α) :
    Except String {x : α // r = .ok x} :=
  match r with
  | .ok v => .ok ⟨v,rfl⟩
  | .error _ => .error why

def checkedSome {α : Type} (why : String) (r : Option α) :
    Except String {x : α // r = some x} :=
  match r with
  | some v => .ok ⟨v,rfl⟩
  | none => .error why

def checkedUnit (r : Except String Unit) : Except String (PLift (r = .ok ())) :=
  match r with
  | .ok () => .ok ⟨rfl⟩
  | .error why => .error why

def requireFact (why : String) (P : Prop) [Decidable P] : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error why

def admitEngine (p : Packet) : Except String
    {b : _root_.Scope.Binding // _root_.Scope.Bound limits p.graph p.call b ∧ b.mode = .engineLinked} := do
  let ⟨b,hb⟩ ← checkedSome "scope admission" (_root_.Scope.admitted limits p.graph p.call)
  let ⟨he⟩ ← requireFact "proof-only invocation" (b.mode = .engineLinked)
  return ⟨b,hb,he⟩

def loadInputs (p : Packet) (M : Model) (ho : Observed p) (b : _root_.Scope.Binding)
    (hb : _root_.Scope.Bound limits p.graph p.call b ∧ b.mode = .engineLinked) :
    Except String (Inputs p M) := do
  let ⟨ir,hi⟩ ← checkedOk "IR load" (SpockIR.Ctx.load p.program)
  let ⟨hl⟩ ← requireFact "F0020 lowering mismatch" (Lowering.checkLowering ir M = true)
  let ⟨c,hc⟩ ← checkedSome "F0029 typing" (Machine.produce p.graph p.id.model)
  let ⟨hr⟩ ← requireFact "F0029 initialization" (Finite.ready c = true)
  return ⟨ho,ir,hi,hl,c,hc,hr,b,hb.1,hb.2⟩

end F0029.RustSearch
