import B1Bridge
import ActionExports
import B1LoadControls

namespace B1.V1.Bridge.Tests
open Surface F0029 Receiver Actions

-- Tests specify concrete records. Project their scalar payloads only
-- for comparing actual machine results, never to construct a plan.
private def scalar : SourceSem.Val → TypedTLA.Val
  | .int i => .int i
  | .bool b => .bool b
  | _ => .bool false

def view : SourceSem.Val → TypedTLA.Val
  | .record _ _ vs => tuple .pair (.bool false) (vs.toList.map scalar)
  | _ => .bool false

private theorem encode {cs} {σ : State cs} (owner) (same : Receiver.Matches σ) :
    view (record owner σ) = value σ := by
  have unpack (xs : List SourceSem.Val) : (SourceSem.Vals.ofList xs).toList = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  unfold Receiver.record
  rw [view,unpack,List.map_ofFn]
  unfold value
  congr 2
  funext i
  change scalar (σ i).1 = (σ i).2
  have ok {k x y} (m : Same k x y) : scalar x = y := by cases m <;> rfl
  exact ok (same i)

-- Compare raw order, multiplicity, deduplication, genuine self-edges
-- and the actual reachable successors, even on a faulting step.
structure Sample where
  start : SourceSem.Val
  raw : List SourceSem.Val
  kept : List SourceSem.Val
  fault : Bool

def Seen (d : Sample) (obs : SourceSem.Frame → Prop) (fr : SourceSem.Frame)
    (v : SourceSem.Val) :=
  v = d.start ∧ SourceSem.step (PreLoad.ctx fr) v = .done d.raw d.fault ∧
    SourceSem.successors (PreLoad.ctx fr) v = d.kept ∧ obs fr

def Exercise (g : Graph) (c : _root_.Scope.Invocation) (d : Sample)
    (obs : SourceSem.Frame → Prop := fun _ => True) :=
  ∃ h q u fr σ xs last init next, Origin g c h q u fr σ xs last ∧
    Pairing fr σ last [] [] init next ∧
    Seen d obs fr (record fr.state.name.text σ) ∧
    ∀ depth, Correspondence fr σ (begins init depth) (yields next depth) ∧
      init.run depth (fun _ => none) = ([view d.start],false) ∧
      next.run depth (Machine.Source.bind (view d.start)) = (d.raw.map view,d.fault) ∧
      (yields next depth (view d.start) (view d.start) ↔ d.start ∈ d.kept) ∧
      ∀ v ∈ d.kept, reached fr σ v ∧
        TypedTLA.Reachable (begins init depth) (yields next depth) (view v)

theorem exercise {g c d obs}
    (ok : (classify g c).isSome)
    (control : LoadProof.Tests.observe (Seen d obs) (SourceSem.load g c.model)) :
    Exercise g c d obs := by
  obtain ⟨q,⟨h,s⟩,room⟩ := eligible_iff.mp ok
  obtain ⟨u,fr,σ,xs,last,o,plans⟩ := connect s room
  obtain ⟨init,next,p,links,_⟩ := plans [] []
  rw [o.loaded.ready] at control
  have seen : Seen d obs fr (record fr.state.name.text σ) := control
  refine ⟨h,q,u,fr,σ,xs,last,init,next,o,p,seen,?_⟩
  obtain ⟨head,raw,kept,_⟩ := seen
  intro depth
  obtain ⟨rows,all,src,tgt,mem,_⟩ := p.edges p.same depth
  obtain ⟨order,fault⟩ := SourceSem.Run.done.inj (src.symm.trans raw)
  refine ⟨links depth,?_,?_,?_,?_⟩
  · rw [← head,encode _ p.same,p.first]
  · rw [← head,encode _ p.same,← order,List.map_map]
    refine Prod.ext (tgt.trans ?_) fault
    apply List.map_congr_left
    intro r m
    exact (encode _ (all r m)).symm
  · rw [← head,encode _ p.same,← p.actual p.same p.same depth,SourceSem.Follows,kept]
  · intro v m
    rw [← kept] at m
    obtain ⟨r,member,rfl⟩ := (mem v).mp m
    have reach : reached fr σ (record fr.state.name.text r) :=
      .step (.start List.mem_cons_self) m
    rw [encode _ (all _ member)]
    exact ⟨reach,((links depth).atRow (all _ member)).mp reach⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def jug (b t : Int) := SourceSem.Val.record "State" ["big","small"] (.ofList [.int b,.int t])
def tank (r : Int) (b : Bool) (t : Int) :=
  SourceSem.Val.record "Reservoir" ["reserve","live","tank"] (.ofList [.int r,.bool b,.int t])

theorem dieHard : Exercise (Exports.graph .jugs) (Exports.cmd .jugs)
    ⟨jug 0 0,[jug 0 3,jug 5 0,jug 0 0,jug 0 0,jug 0 0,jug 0 0],
      [jug 0 3,jug 5 0,jug 0 0],false⟩ :=
  exercise (by decide +kernel) ⟨by rfl',by rfl',by rfl',trivial⟩

theorem reservoir : Exercise (Exports.graph .reservoir) (Exports.cmd .reservoir)
    ⟨tank 1 false 2,[tank 1 false 2,tank 0 true 3,tank 1 false 2],
      [tank 1 false 2,tank 0 true 3],false⟩ :=
  exercise (by decide +kernel) ⟨by rfl',by rfl',by rfl',trivial⟩

#print axioms dieHard
#print axioms reservoir
end B1.V1.Bridge.Tests
