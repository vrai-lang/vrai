import Capture
import ScalarControls

namespace B1.V1.Receiver.Terminal.Capture
open F0029 RustSearch Scheduled B1Feas Pipeline Pipeline.Lowering
open scoped B1.OrdinaryProof

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option cbv.maxSteps 1100000
set_option pp.maxSteps 150

def first : Input := p2Capture%
def second : Input := p2Capture%
theorem unchanged : second = first := by kernel_rfl

abbrev p := second.packet
def h := (B1.header p.graph p.call).get (by decide +kernel)
def r := (Terminal.admit p.graph p.call).get (by decide +kernel)
def k := (Machine.produce p.graph p.id.model).get (by decide +kernel)
def ir : SpockIR.Ctx := ⟨p.program,#[]⟩
def xs := match p.answer with | .closure rows => rows | _ => []
def ss := (sourceRows p.program xs).get (by decide +kernel)
def tree := Cover.index p.program xs

theorem linked : bound second h r = true := by decide +kernel
theorem crossed : B1.cross p.graph p.call r.layout = true := by decide +kernel
theorem loaded : SpockIR.Ctx.load p.program = .ok ir := by rfl'
theorem aligned : RowAdapter.aligned h p.program xs = true := by decide +kernel
theorem size : Cover.shape xs p.distinct = true ∧ p.distinct = 4 := by decide +kernel
theorem raw : (CertifiedRun.cover ir xs).isOk = true := by decide +kernel
theorem compared : Fuel.profile.test ir k.model = true := by decide +kernel
theorem ready : Finite.ready k = true := by decide +kernel
theorem accepted : Finite.accepts k (.closure tree) = true := by decide +kernel
theorem closed : SourceSem.checkSafe p.graph p.id.model ss = true := by decide +kernel
theorem ordinary : Ordinary p.graph p.call := by b1_ordinary

theorem projection : RowAdapter.Projection h p.program xs ss := by
  obtain ⟨ys,proj⟩ := RowAdapter.project aligned
  have eq : sourceRows p.program xs = some ss := (Option.some_get _).symm
  exact Option.some.inj (proj.read.symm.trans eq) ▸ proj

theorem claim : CoverClaim p.graph p.call r.layout p.distinct ss := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,SourceSem.closure_safe closed⟩
  have ok := closed
  unfold SourceSem.checkSafe at ok
  split at ok
  · next ctx starts eq =>
      have cl := SourceSem.closedSafe_closure ok
      exact ⟨ctx,starts,eq,cl,fun _ => SourceSem.reachable_mem cl.starts cl.closed⟩
  · contradiction

-- Preserve the actual branch relation as well as the header and call sites.
def expands (q : SpockIR.Program) (calls : List Call) : Prop :=
  q.actions[q.model.next]?.isSome = true ∧
  q.actions[q.model.next]?.map (·.body) =
    (calls.mapM fun site => q.actions[site.target]?.map (·.body)).map SpockIR.Step.any

theorem expansion : expands p.program second.calls := by
  constructor <;> rfl'

structure Verified : Prop where
  same : second = first
  pinned : p.graph = Extension.Controls.graph ∧ p.id.model = "mc"
  original : B1.header p.graph p.call = some h
  admitted : Terminal.admit p.graph p.call = some r
  identity : bound second h r = true
  arms : expands p.program second.calls
  plain : Ordinary p.graph p.call
  agreement : Agreement p.graph p.call.model r.layout
  order : CertifiedRun.continuationFree p.program = true
  closure : p.answer = .closure xs
  count : Cover.shape xs p.distinct = true ∧ p.distinct = 4
  loadIR : SpockIR.Ctx.load p.program = .ok ir
  cover : CertifiedRun.CoverOK ir xs
  contains : ∀ x, IRReach ir x → x ∈ xs
  safeIR : IRSafe ir
  produced : Machine.produce p.graph p.id.model = some k
  comparedIR : Rows.Compared Fuel.profile ir k.model
  transferred : SafeC k.model
  indexRows : tree.toList.Perm (coreRows p.program xs)
  finite : Finite.Certified k (.closure tree)
  rows : RowAdapter.Projection h p.program xs ss
  source : CoverClaim p.graph p.call r.layout p.distinct ss

theorem verified : Verified := by
  have valid : CertifiedRun.cover ir xs = .ok () := by
    have ok := raw
    cases e : CertifiedRun.cover ir xs with
    | ok u => rfl
    | error _ => rw [e] at ok; contradiction
  have cover := CertifiedRun.cover_ok valid
  have comp := (Fuel.compared compared).1
  obtain ⟨inside,safe,transfer⟩ := Rows.closure comp cover
  exact ⟨unchanged,⟨by kernel_rfl,by kernel_rfl⟩,(Option.some_get _).symm,(Option.some_get _).symm,linked,expansion,
    ordinary,(B1.cross_sound crossed).2,(Bool.and_eq_true_iff.mp linked).2,by rfl',size,
    loaded,cover,inside,safe,(Option.some_get _).symm,comp,transfer,by decide +kernel,
    Finite.certify k _ ready accepted,projection,claim⟩

theorem verdict : SourceSem.Safe p.graph p.id.model ∧
    ∃ ctx starts, SourceSem.load p.graph p.id.model = .ready ctx starts ∧
      ss.length = 4 ∧ SourceSem.Closure ctx starts ss ∧
      ∀ v, SourceSem.Reachable ctx starts v → v ∈ ss := by
  obtain ⟨ctx,starts,ok,cl,all⟩ := verified.source.closed
  exact ⟨verified.source.safe,ctx,starts,ok,verified.source.count.trans verified.count.2,cl,all⟩

theorem original_safe : SourceSem.Safe Extension.Controls.graph "mc" := by
  rw [← verified.pinned.1, ← verified.pinned.2]
  exact verdict.1

-- Original binds remain unsupported independently of the successful cover.
elab "originalIR%" : term => do
  let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "original.json"))
  let prog ← IO.ofExcept (raw.getObjVal? "program" >>= SpockIR.decodeProgram)
  return Lean.toExpr prog

example : CertifiedRun.continuationFree originalIR% = false := by decide +kernel
example : (CertifiedRun.cover ir (xs.take 3)).isOk = false := by decide +kernel
example : bound {second with calls := second.calls.reverse} h r = false := by decide +kernel
example : Cover.shape (xs ++ xs) (2 * xs.length) = false := by decide +kernel

#print axioms verified
#print axioms verdict
#print axioms original_safe
end B1.V1.Receiver.Terminal.Capture
