import B1BridgeExamples

namespace B1.V1.Bridge.Tests
open Surface F0029 Receiver
open SetupProof.Controls (idAt int invocation permuted write)
open PreLoad.Tests (mixed row)

-- The start writes x first, in reverse of the field declaration order.
def clear := SourceSem.Val.record "State" ["y","live","count","x"]
  (.ofList [.int 0,.bool false,.int 0,.int 0])

theorem reordered : Exercise (mixed 2) invocation ⟨row 2,[clear],[clear],false⟩ ∧
    view (row 2) = .pair (.int 4) (.pair (.bool true) (.pair (.int 99) (.int 2))) :=
  ⟨exercise (by decide +kernel) ⟨by rfl',by rfl',by rfl',trivial⟩,rfl⟩

-- A failed generated check does not remove a reachable start.
theorem outside : Exercise (mixed 3) invocation ⟨row 3,[clear],[clear],false⟩ (fun fr =>
    SourceSem.generated fr (row 3) = .ok (some (.verdict .fails)) ∧
    SourceSem.diagnose (PreLoad.ctx fr) (row 3) = .ok (some (.predicateFalse 0))) :=
  exercise (by decide +kernel) ⟨by rfl',by rfl',by rfl',by rfl',by rfl'⟩

private def action (body : Block) :=
  LoadProof.Tests.change (mixed 2) fun items => items.map fun
    | .impl i => .impl {i with items := i.items.map fun f =>
        if f.name.text == "next" then {f with body} else f}
    | it => it

private def update (x : Expr) : Expr := .mk (.struct ⟨[idAt "State"],default⟩ []
  [(idAt "x",some x)] (some (.mk .selfValue default))) default
private def arms (a b : Expr) := action (.mk [] (.mk (.any [] (.arms [a,b])) default) default)
private def stay := update (int 2)
private def off := action (.mk [.require (.mk (.bool false) default) default] stay default)
private def broken := update (.mk (.binary .add (int 9223372036854775807) (int 1)) default)

theorem duplicate : Exercise (arms stay stay) invocation
    ⟨row 2,[row 2,row 2],[row 2],false⟩ :=
  exercise (by decide +kernel) ⟨by rfl',by rfl',by rfl',trivial⟩

theorem stuck : Exercise off invocation ⟨row 2,[],[],false⟩ :=
  exercise (by decide +kernel) ⟨by rfl',by rfl',by rfl',trivial⟩

-- A fault in the first arm leaves a distinct second successor reachable.
theorem sibling : Exercise (arms broken (write permuted)) invocation
    ⟨row 2,[clear],[clear],true⟩ :=
  exercise (by decide +kernel) ⟨by rfl',by rfl',by rfl',trivial⟩

#print axioms reordered
#print axioms outside
#print axioms duplicate
#print axioms stuck
#print axioms sibling
-- Explicitly put an Id step above the stuck start. The backward bridge
-- still returns a witness, while neither side has an actual self-edge.
theorem stutterOnly :
    ∃ h q u fr σ xs last init next, Origin off invocation h q u fr σ xs last ∧
      Pairing fr σ last [] [] init next ∧
      ¬ SourceSem.Follows (PreLoad.ctx fr) (row 2) (row 2) ∧
      ¬ yields next 0 (view (row 2)) (view (row 2)) ∧
      ∃ t : State (SetupProof.columns h.state), Receiver.Matches t ∧
        value t = view (row 2) ∧ reached fr σ (record fr.state.name.text t) := by
  obtain ⟨h,q,u,fr,σ,xs,last,init,next,o,p,seen,all⟩ := stuck
  obtain ⟨rel,first,_,loop,_⟩ := all 0
  have no : SourceSem.successors (PreLoad.ctx fr) (row 2) = [] := by
    rw [← show record fr.state.name.text σ = row 2 from seen.1]
    exact seen.2.2.1
  have start : begins init 0 (view (row 2)) := by
    rw [begins,first]
    exact List.mem_cons_self
  refine ⟨h,q,u,fr,σ,xs,last,init,next,o,p,?_,?_,
    rel.backward _ (.step (.init start) (.inr rfl))⟩
  · simp [SourceSem.Follows,no]
  · intro y
    exact List.not_mem_nil (loop.mp y)

#print axioms stutterOnly
end B1.V1.Bridge.Tests
