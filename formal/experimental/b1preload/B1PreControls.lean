import B1PreLoad
import B1SetupControls
import PourGraph

namespace B1.V1.PreLoad.Tests
open Surface F0029 SetupProof SetupProof.Controls Receiver

-- Only the graph and invocation from the jug fixture are inputs. Even the
-- source context is built here before calling the load theorem.
structure Raw where
  h : Header
  q : Candidate
  u : Frame.Input
  fr : SourceSem.Frame

def raw (g : Graph) (c : _root_.Scope.Invocation) : Option Raw := do
  let h ← header g c
  let q ← classify g c
  let u ← Frame.selectInput g c.model
  let .ok fr := SourceSem.readFrame g c.model | none
  return ⟨h,q,u,fr⟩

def Checked (g : Graph) (c : _root_.Scope.Invocation) (d : Raw) : Prop :=
  (∃ σ : State (columns d.h.state), Receiver.Matches σ ∧
    SourceSem.runBody (ctx d.fr) none d.fr.init = .done [start (h := d.h) d.fr σ] false) ∧
  (∃ σ : State (columns d.h.state), Receiver.Matches σ ∧
    SourceSem.load g c.model = .ready (ctx d.fr) [start (h := d.h) d.fr σ])

private theorem check {g c d} (selected : raw g c = some d)
    (align : Selection g c d.h d.fr d.u) (a : d.fr.aliases = []) (b : d.fr.ctors = [])
    (k : d.fr.assumptions = []) : Checked g c d := by
  simp only [raw,bind,Option.bind_eq_some_iff] at selected
  obtain ⟨h,hdr,q,classified,u,_,last⟩ := selected
  split at last <;> try contradiction
  next fr read =>
    cases last
    obtain ⟨⟨_,s⟩,room⟩ := classify_iff.mp classified
    cases Option.some.inj (s.original.symm.trans hdr)
    exact ⟨(beforeLoad s room align).2,load s room align read a b k⟩

def jugs := (raw Pour.graph Pour.call).get (by decide +kernel)

theorem dieHard : Checked Pour.graph Pour.call jugs ∧
    SourceSem.runBody (ctx jugs.fr) none jugs.fr.init =
      .done [.record "State" ["big","small"] (.ofList [.int 0,.int 0])] false :=
  ⟨check (by rfl') ⟨by rfl',rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl,by rfl'⟩

-- Write x first. Its declaration is last and is the second range.
def mixed (z : Int) : Graph :=
  let e := Expr.mk (.struct ⟨[idAt "State"],default⟩ [] [
    (idAt "x",some (int z)), (idAt "count",some (int 99)),
    (idAt "live",some (.mk (.bool true) default)), (idAt "y",some (int 4))] none) default
  let g := graph permuted
  {g with files := g.files.map fun file => {file with ast :=
    ⟨file.ast.items.map fun
      | .impl i => .impl {i with items := i.items.map fun f =>
        if f.name.text == "init" then {f with body := .mk [] e default} else f}
      | x => x⟩}}

def row (x : Int) := SourceSem.Val.record "State" ["y","live","count","x"]
  (.ofList [.int 4,.bool true,.int 99,.int x])

def inside := (raw (mixed 2) invocation).get (by decide +kernel)
def outside := (raw (mixed 3) invocation).get (by decide +kernel)

theorem permutedRow : Checked (mixed 2) invocation inside ∧
    SourceSem.load (mixed 2) invocation.model = .ready (ctx inside.fr) [row 2] ∧
    SourceSem.generated inside.fr (row 2) = .ok (some (.verdict .holds)) :=
  ⟨check (by rfl') ⟨by rfl',rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl,by rfl',by rfl'⟩

theorem outsideRow : Checked (mixed 3) invocation outside ∧
    SourceSem.load (mixed 3) invocation.model = .ready (ctx outside.fr) [row 3] ∧
    SourceSem.generated outside.fr (row 3) = .ok (some (.verdict .fails)) ∧
    SourceSem.preds (ctx outside.fr) (row 3) =
      [.verdict .fails,.verdict .holds,.verdict .holds] ∧
    SourceSem.diagnose (ctx outside.fr) (row 3) = .ok (some (.predicateFalse 0)) :=
  ⟨check (by rfl') ⟨by rfl',rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl,by rfl',by rfl',by rfl',by rfl'⟩

#print axioms dieHard
#print axioms permutedRow
#print axioms outsideRow
end B1.V1.PreLoad.Tests
