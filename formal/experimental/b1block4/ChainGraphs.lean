import PassGraph
import PassChain

namespace B1.V1.Pass.Tests
open Surface F0029
open Example (invocation tail? roots)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 100

def early := Example.graph
def late := passGraph% "implLast"
def fault := passGraph% "tailFault"

-- Extract original syntax and only the static inputs preceding the
-- production helper loop. No body reader or compiled plan is consulted.
structure Data (g : Graph) where
  h : Header
  q : Candidate
  input : Frame.Input
  base : Machine.Layout
  ctx : SourceSem.Ctx
  starts : List SourceSem.Val
  impl : ImplItem
  previous : List FnItem
  fn : FnItem
  site : Leaf.Site
  sp : Span

def data? (g : Graph) : Option (Data g) := do
  let [file] := g.files | none
  let [i] := file.ast.items.filterMap (fun | .impl impl => some impl | _ => none) | none
  let fs := globals file.ast.items
  let f ← fs.getLast?
  let (site,sp) ← tail? f.body
  let h ← header g invocation
  let q ← classify g invocation
  let input ← Frame.selectInput g invocation.model
  let base ← (Machine.environment input h.items h.state).toOption
  let .ready ctx starts := SourceSem.load g invocation.model | none
  return ⟨h,q,input,base,ctx,starts,i,fs.dropLast,f,site,sp⟩

def front := (data? early).get (by decide +kernel)
def back := (data? late).get (by decide +kernel)
def strict := (data? fault).get (by decide +kernel)

variable {g : Graph}

def Data.proven (d : Data g) :=
  Chain g invocation d.h d.q d.ctx d.base d.previous d.fn d.site d.sp d.input

structure Static (d : Data g) : Prop where
  headerOK : header g invocation = some d.h
  bounded : classify g invocation = some d.q
  ready : SourceSem.load g invocation.model = .ready d.ctx d.starts
  selected : Frame.selectInput g invocation.model = some d.input
  setup : Setup d.h.items d.input d.h.state d.impl d.base (.pair .int .int) none
  clean : Clean d.base
  empty : d.base.functions = []
  cut : globals d.h.items = d.previous ++ [d.fn]
  tail : d.fn.body = .mk [] d.site.expr d.sp

theorem Static.apply {d : Data g} (s : Static d)
    (leaves : ∀ f ∈ d.previous, Leaf.Covered f.body)
    (slice : ∀ arg ∈ d.site.args, Flat.Slice (SourceSem.argValue arg)) : d.proven := by
  obtain ⟨⟨h,formed⟩,bound⟩ := classify_iff.mp s.bounded
  cases Option.some.inj (formed.original.symm.trans s.headerOK)
  exact chain formed bound s.ready s.selected s.setup s.clean s.empty s.cut leaves s.tail slice

local macro "inputs" : tactic => `(tactic|
  (refine ⟨?_,?_,?_,?_,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩
   all_goals rfl'))

theorem frontInputs : Static front := by inputs
theorem backInputs : Static back := by inputs
theorem faultInputs : Static strict := by inputs

end B1.V1.Pass.Tests
