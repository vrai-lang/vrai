import B1V1Wrapper
import B1V1Samples

namespace B1.V1.Scheduled.Sample
open F0029.RustSearch

-- All envelope fields missing from the ordinary VM runs are test fixtures.
-- No serializer, transport or certification entry point consumes this module.
def marker (c : Char) := String.ofList (List.replicate 64 c)

structure Fixture where
  expected : CertifiedRun.Identity
  retained : Retained
  packet : Packet
  layout : Layout

-- Recover the declaration locations from the executed function table.
-- The independent source layout comes from the unscheduled graph.
def fixture (r : Run) : Except String Fixture := do
  let some name := r.name | throw "no named VM result"
  let c := call r
  let some h := header r.graph c | throw "header"
  let some l := h.layout c | throw "source inventory"
  let id : CertifiedRun.Identity :=
    ⟨r.graph.entry,c.model,marker '1',marker '2',marker '3',marker '4',marker '5',marker '6'⟩
  let requests ← r.program.model.invariants.zipIdx.mapM fun (j,i) => do
    let some f := r.program.fns[j]? | throw "function"
    let some s := r.sites.fns[j]? | throw "site"
    return (⟨f.name,i,i,r.graph.entry,s.lo,s.hi⟩ : Request)
  let observed : Observation :=
    ⟨id,some id,["initialization","type_checks","deadlock"],false,[],12⟩
  let p : Packet :=
    ⟨id,observed,c.options,r.graph,r.program,r.sites,requests,r.distinct,.invariant name r.rows⟩
  let retained : Retained :=
    ⟨"vrai.rust-search/3","vrai.b1-source/1",marker '7',vm,r.files,r.modelSite,
      [⟨c.model,r.listed,[],[],[],0⟩]⟩
  return ⟨id,retained,p,l⟩

def result (r : Run) (edit : Fixture → Fixture := id) : Except String Report := do
  let x := edit (← fixture r)
  let ⟨t,_⟩ ← components x.expected x.retained x.packet x.layout
  return t

def trial (r : Run) (t : NamedReport) (edit : Fixture → Fixture := id) : Except String Unit := do
  let x := edit (← fixture r)
  let w : Wrapper := ⟨x.retained,x.packet,.invariant t⟩
  let _ ← w.validate x.expected x.layout
  return ()

def jug : NamedReport := ⟨"State::not_solved",0,1,7⟩
def meter : NamedReport := ⟨"Meter::limit",1,1,3⟩
def simultaneous : NamedReport := ⟨"S::inv",0,0,2⟩

end B1.V1.Scheduled.Sample
