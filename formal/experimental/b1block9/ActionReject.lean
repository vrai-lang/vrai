import ActionExports

namespace B1.V1.Actions.Exports
open Surface F0029 Receiver SetupProof

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 100

-- Test runBlock itself with the exact layout and declarations from
-- these exports. A missing layout cannot satisfy any rejection.
def reads (s : Sample) (recv : Bool) (f : FnItem) :=
  (globalsLayout s).map fun base =>
    let l := unscoped base []
    (Machine.runBlock l [] recv l.owner f).isSome

theorem declarations (s : Sample) :
    let i := (context s).frame.init
    let j := (context s).frame.next
    reads s false i = some true ∧ reads s true j = some true ∧
    reads s true i = some false ∧ reads s false j = some false ∧
    reads s true {j with kind := .fn} = some false ∧
    reads s false {i with isSpec := true} = some false := by
  cases s <;> dsimp only <;> repeat' first | apply And.intro | rfl'

def low (s : Sample) : Option Bool := do
  let layout ← globalsLayout s
  let .mk [] tail _ := (context s).frame.next.body | none
  return (Machine.walk [] true 1 (actionLayout layout []) [] tail).isSome

def short (s : Sample) :=
  let b := (context s).frame.next.body
  SourceSem.run 1 (context s) ⟨[],(loaded s).2.head?,[]⟩
    (.mk (.block b) (SourceSem.blockSpan b))

theorem insufficient (s : Sample) :
    low s = some false ∧ short s = .gap .fuel ∧
    ∀ out, ¬ Agrees (cols s) (context s) (short s) out := by
  have gap : short s = .gap .fuel := by cases s <;> rfl'
  refine ⟨by cases s <;> rfl',gap,?_⟩
  intro _ p
  obtain ⟨_,_,bad,_⟩ := p
  rw [gap] at bad
  contradiction

-- The helper schedule does not change the method order. Both requests
-- name the same predicate, with different occurrence and path sites.
theorem order :
    let h := original .reservoir
    let sites := (candidate .reservoir).reading.layout.sites
    (h.methods.map (·.name.text)) = ["unused","next","level","init"] ∧
    (globals h.items).map (·.name.text) = ["clamp","fill"] ∧
    ((cols .reservoir).map Column.key) = ["reserve","live","tank"] ∧
    sites.map (·.physical) = [1,2] ∧
    sites.map (·.written.key) = [["Reservoir","level"],["Reservoir","level"]] ∧
    (sites.map (·.path)).Nodup ∧ (sites.map (·.declaration)).eraseDups.length = 1 := by
  dsimp only
  exact ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by decide +kernel,by rfl'⟩

end B1.V1.Actions.Exports
