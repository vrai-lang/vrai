import ReceiverField
import B1Cross
import SurfaceQuote

namespace B1.V1.Receiver.Tests
open Surface F0029

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
set_option pp.maxSteps 80

elab "receiverGraph% " id:str : term => do
  F0029.quoteGraph (← IO.FS.readFile (id.getString ++ "/graph.json"))

def invocation (model : String) : _root_.Scope.Invocation :=
  ⟨model,[("experimental-certified-run",""),("experimental-require-certification",""),
    ("model",model),("root",".")]⟩

structure Data where
  h : Header
  ctx : SourceSem.Ctx
  l : Machine.Layout
  cs : Columns

def inputs (g : Graph) (m : String) : Option Data := do
  let h ← header g (invocation m)
  let .ready ctx _ := SourceSem.load g m | none
  let input ← Frame.selectInput g m
  let l ← (Machine.environment input h.items h.state).toOption
  let cs ← h.state.fields.mapM fun f => do return Column.mk f (← Lex.column f.ty)
  return ⟨h,ctx,l,cs⟩

def single := (inputs (receiverGraph% "single") "probe").get (by decide +kernel)
def mixed := (inputs (receiverGraph% "mixed") "probe").get (by decide +kernel)
def perm := (inputs (receiverGraph% "permuted") "probe").get (by decide +kernel)

structure Static (d : Data) : Prop where
  schema : Schema d.cs d.ctx d.l
  tags : d.l.tags = []
  constants : d.l.constants = []
  original : d.cs.map Column.decl = d.h.state.fields

theorem singleton : Static single := by
  refine ⟨⟨by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl,rfl,?_⟩,rfl,rfl,rfl⟩
  intro c mem
  cases List.mem_singleton.mp mem
  exact ⟨rfl,.int⟩

theorem mixedOrder : Static mixed := by
  refine ⟨⟨by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl,rfl,?_⟩,rfl,rfl,rfl⟩
  intro c mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact ⟨rfl,.int⟩
  rcases List.mem_cons.mp later with rfl | last
  · exact ⟨rfl,.flag⟩
  cases List.mem_singleton.mp last
  exact ⟨rfl,.range 0 9⟩

theorem permutedOrder : Static perm := by
  refine ⟨⟨by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl,rfl,?_⟩,rfl,rfl,rfl⟩
  intro c mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact ⟨rfl,.range 0 9⟩
  rcases List.mem_cons.mp later with rfl | last
  · exact ⟨rfl,.int⟩
  cases List.mem_singleton.mp last
  exact ⟨rfl,.flag⟩

end B1.V1.Receiver.Tests
