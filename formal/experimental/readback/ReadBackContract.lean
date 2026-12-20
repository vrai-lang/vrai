import ReadBackChecked
import ReadBackReach
import ReadBackSimulation

/- Proposed #577 statement. This is a specialized keyed read-back contract.
   It imports no retained packets, generated examples, controls or issuer. -/
namespace F0029.RustSearch.ReadBack
open Pipeline SourceSem.Outcome

/-- Same independent admission, producer and production outputs throughout.
    Site evidence is an input to the contract. It cannot be chosen afterwards. -/
structure Linked {p : Packet} (d : Views p) (sites : Keyed.ExtraSites)
    (b : _root_.Scope.Binding) where
  checked : admit p = some d.a
  produced : Produced d.a d.e
  translation : Translated d.a d.prod
  plainCore : d.prod.plain = true
  state : _root_.Surface.Check.St
  exactState : translation.agreement.recorded.st = state
  inventory : Keyed.Inventory d.a d.e state translation.full sites
  binding : inventory.bound = b
  projection : BoundProjection p d.e b

theorem Linked.selection {p d sites b} (a : @Linked p d sites b) :
    dispatch p = some (.keyed d.a.layout.iface d.a.layout.handler) :=
  keyed_iff.mpr ⟨_,a.checked,rfl,rfl⟩

theorem Linked.agrees {p d sites b} (a : @Linked p d sites b) :
    agrees p.graph p.id.model b = true := by
  rw [← a.binding]
  have h := a.inventory.independent
  unfold SourceSem.Outcome.Agrees at h
  unfold SourceSem.Outcome.agrees
  split at h
  · simpa using h
  · cases h

section
open SourceSem.EffectLink

/-- Separately check the CL-531 domain against this graph and selection,
    and the ordered images of every Rust row against the same handler. -/
structure Substitution {p : Packet} (d : Views p) : Prop where
  selection : p.id.model = "tail"
  handler : d.a.layout.handler = "Tail"
  closed : boxClosed = true
  correspondence : corresponds p.graph p.id.model = true
  rows : ∀ z ∈ d.pairs, ∃ w ∈ box, enc tailV w = z.2 ∧
    let os := model.labels.flatMap fun k => outs SourceSem.EffectLink.tail k w
    os.all isOk = true ∧ os.map (fun o => enc tailV (okState w o)) = d.images z.1

/-- Directly uses the reference invariant and simulation via transfer.
    No row-closure premise is needed for this safety proof. -/
theorem Substitution.safe {p d} (a : @Substitution p d) :
    SourceSem.Safe p.graph p.id.model :=
  transfer a.correspondence a.closed

end

structure Closure {p : Packet} (d : Views p) (xs : List SpockIR.Val)
    (ss : List SourceSem.Val) : Prop where
  nonempty : xs ≠ []
  nodup : xs.Nodup
  count : xs.length = p.distinct
  mapped : readRows p d.a.layout d.a.tags xs = some ss
  aligned : Aligned d.a xs (coreRows p.program xs) ss
  complete : d.Complete
  substitution : Substitution d
  cover : CertifiedRun.CoverOK d.a.ir xs
  reached : ∀ x, Lowering.IRReach d.a.ir x → x ∈ xs
  ir : Lowering.IRSafe d.a.ir
  production : SafeC d.prod
  core : ∃ tree : VTree, tree.toList.Perm (coreRows p.program xs) ∧
    Finite.Certified d.e.core (.closure tree)
  source : SourceSem.checkSafe p.graph p.id.model ss = true

/-- The pilot admits exactly one two-state, chronological failure shape.
    The witness checker alone takes the reversed core trace. -/
structure Broken {p : Packet} (d : Views p) (b : _root_.Scope.Binding)
    (xs : List SpockIR.Val) (occ : _root_.Scope.OccId) (ss : List SourceSem.Val) : Prop where
  selection : p.id.model = "zero"
  handler : d.a.layout.handler = "Zero"
  starts : d.Init
  trace : ∃ last : Views.Point, xs = [d.a.first,last.1] ∧ ss = [d.a.initial,last.2] ∧
    d.AtRow d.a.first d.a.initial true ∧ d.FirstYield d.start last ∧
    d.AtRow last.1 last.2 false
  count : p.distinct = 2
  mapped : readRows p d.a.layout d.a.tags xs = some ss
  aligned : Aligned d.a xs (coreRows p.program xs) ss
  request : p.requests[0]?.map Request.name = some "State::read_back"
  occurrence : b.invariants[0]? = some occ
  index : occ.index = 0
  read : b.reads (.predicateFalse 0) = some (.invariant occ)
  slot : SourceSem.namesSlot p.graph p.id.model (.predicateFalse 0) (.request 0) = true
  replay : Replay d.a.ir 0 xs
  unsafeIR : ¬ Lowering.IRSafe d.a.ir
  production : NamedFailure d.prod (traceOf p xs) 0
  core : Finite.Certified d.e.core
    (.failure (.invariant 0 0 "State" "read_back") (traceOf p xs))
  source : SourceSem.checkReported p.graph p.id.model ss (.predicateFalse 0) = true

inductive Conclusion {p : Packet} (d : Views p) (b : _root_.Scope.Binding) :
    Answer → Result → _root_.Scope.Claim SourceSem.Val → Prop
  | closure {xs ss} : Closure d xs ss →
    Conclusion d b (.closure xs) (.closure xs.length) (.closure ss)
  | violation {xs occ ss} : Broken d b xs occ ss →
    Conclusion d b (.invariant "State::read_back" xs)
      (.invariant "State::read_back" 0 0 xs.length)
      (.failure (.predicateFalse 0) (.invariant occ) ss)

structure KeyedReceipt (p : Packet) (sites : Keyed.ExtraSites) (r : Result)
    (s : _root_.Scope.Receipt SourceSem.Val) : Prop where
  checked : ∃ d : Views p, Nonempty (Linked d sites s.binding) ∧
    Conclusion d s.binding p.answer r s.claim

end F0029.RustSearch.ReadBack
