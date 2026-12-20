import RustSearchPacket
import FiniteVerdict
import ScopeReceipt

namespace F0029.RustSearch
open Pipeline Pipeline.Surface
open _root_.Surface.Check (St)

def limits : _root_.Scope.Limits := ⟨127⟩

def Packet.call (p : Packet) : _root_.Scope.Invocation := ⟨p.id.model,p.options⟩

-- Lean.Json's general equality uses a partial function. Here only an
-- empty array is valid, so this check also reduces in the kernel.
def emptyArray : Lean.Json → Bool
  | .arr xs => xs.isEmpty
  | _ => false

/-- Keep both spans. The checker's resolution key uses the path span,
    the classifier uses the expression span and the Rust site names the
    declaration. None is a substitute for another. -/
def alignOne (p : Packet) (st : St) (b : _root_.Scope.Binding)
    (entry i slot : Nat) (ref : Frame.Ref) (claim : CertifiedRun.Claim) :
    Except String Unit := do
  let some q := p.requests[i]? | throw "missing effective request"
  let some id := p.program.model.invariants[i]? | throw "missing IR request"
  let some fn := p.program.fns[id]? | throw "missing IR declaration"
  let decl ← CertifiedRun.resolve st ref.expr
  let site := CertifiedRun.site decl
  let some file := p.graph.files[site.file]? | throw "unknown declaration file"
  let owner := ref.owner.text
  let member := ref.member.text
  let key := owner ++ "::" ++ member
  let expected : Request := ⟨key,i,i,file.path,site.lo,site.hi⟩
  unless q == expected && claim.key == key && decl.2.2 == key && fn.name == key &&
      (p.program.fns.toList.filter (·.name == key)).length == 1 &&
      p.sites.fns[id]? == some site && claim.unit == site.file &&
      claim.lo == ref.pathSpan.lo && claim.hi == ref.pathSpan.hi do
    throw s!"declaration mismatch at request {i}"
  let occ : _root_.Scope.OccId :=
    ⟨.invariants,entry,i,[owner,member],ref.span.lo,ref.span.hi⟩
  unless b.invariants[i]? == some occ && b.slots[slot]? == some (.request i) &&
      b.reads (.predicateFalse slot) == some (.invariant occ) && claim.slot == slot do
    throw s!"source occurrence or slot mismatch at request {i}"

/-- A narrower policy than the legacy collector. Repeated uses of the
    same resolved function are allowed. Count occurrences before zipping. -/
def align (p : Packet) (st : St) (t : Tr.TFull) (b : _root_.Scope.Binding)
    (c : Machine.Checked p.graph p.id.model) : Except String Unit := do
  let ir := p.program
  let m := ir.model
  let M := t.model.M
  unless b.model == p.id.model && b.options == p.options && b.assumptions.isEmpty &&
      b.deadlock.enabled == m.deadlock && M.deadlock == m.deadlock &&
      c.model.deadlock == m.deadlock &&
      !t.assumptionsOnly && t.ignored.isEmpty && t.propErrs.isEmpty && st.effects.isEmpty &&
      t.props.isEmpty && M.fairness.isEmpty && M.assumes.isEmpty && M.constraints.isEmpty &&
      M.stepConstraints.isEmpty && M.stepProps.isEmpty && M.terminal.isNone &&
      m.refinements.isEmpty && m.symmetry.isEmpty && m.view.isNone && m.inductive_.isEmpty &&
      m.hidden.isEmpty && m.log.isNone && emptyArray m.fairness && emptyArray m.properties &&
      m.fair.isEmpty && m.assumptions.isEmpty && m.constraints.isEmpty &&
      m.stepConstraints.isEmpty && m.stepProperties.isEmpty && m.terminal.isNone do
    throw "unsupported behavior or additional obligations"
  for e in st.model.entries do
    match e with
    | .atoms .. => pure ()
    | .set k _ _ =>
      unless ["init","next","invariants","deadlock"].contains k.text do
        throw s!"unsupported setting {k.text}"
    | _ => throw "unsupported model entry"
  let [entry] := st.model.entries.zipIdx.filterMap (fun (e,i) =>
    match e with
    | .set k _ _ => if k.text == "invariants" then some i else none
    | _ => none) | throw "expected one invariant list"
  let actions ← Tr.behaviorOf st
  unless (ir.actions[m.init]?.map (·.name)) == some actions.init.2.2 &&
         (ir.actions[m.next]?.map (·.name)) == some actions.next.2.2 &&
         p.sites.actions[m.init]? == some (CertifiedRun.site actions.init) &&
         p.sites.actions[m.next]? == some (CertifiedRun.site actions.next) &&
         (← Tr.deadlockOf st) == m.deadlock do throw "behavior mismatch"
  let claims ← CertifiedRun.claims st t
  let generated ← CertifiedRun.generated st
  let refs := c.source.frame.header.invs
  let n := p.requests.length
  let start := if b.generated.isEmpty then 0 else 1
  unless n > 0 && [m.invariants.length,b.invariants.length,refs.length,claims.length].all (· == n) &&
      generated.length == start && c.source.index 0 == start &&
      b.slots.length == start + n && c.model.invs.length == start + n &&
      (start == 0 || b.slots.head? == some .generated) &&
      (generated ++ claims.map (·.pred)) == M.invs do throw "incomplete translated inventory"
  for (ref,i) in refs.zipIdx, claim in claims do
    alignOne p st b entry i (c.source.index i) ref claim

structure Links (p : Packet) where
  observation : Observed p
  plain : St
  plainOK : _root_.Surface.Check.checkModel p.graph p.id.model false = .ok plain
  recorded : St
  front : Front.run p.graph p.id.model = .ok recorded
  translation : Tr.TFull
  accepted : Tr.accept p.graph p.id.model = .ok translation
  ir : SpockIR.Ctx
  loaded : SpockIR.Ctx.load p.program = .ok ir
  lowered : Lowering.checkLowering ir translation.model.M = true
  core : Machine.Checked p.graph p.id.model
  produced : Machine.produce p.graph p.id.model = some core
  ready : Finite.ready core = true
  binding : _root_.Scope.Binding
  bound : _root_.Scope.Bound limits p.graph p.call binding
  engine : binding.mode = .engineLinked
  inventory : align p recorded translation binding core = .ok ()

/-- The observed inventory, Scope, production translation and F0029 source
    header all use the executed policy. The core projects its header by definition.
    The independent source reader additionally checks Agrees in Evidence. -/
theorem Links.deadlockPolicy {p} (a : Links p) :
    p.observed.mandatory = requiredChecks p.program.model.deadlock ∧
    a.binding.deadlock.enabled = p.program.model.deadlock ∧
    a.translation.model.M.deadlock = p.program.model.deadlock ∧
    a.core.source.frame.header.deadlock = p.program.model.deadlock := by
  refine ⟨a.observation.2.2.2.2.1, ?_⟩
  have ok := a.inventory
  unfold align at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · rename_i guard
    simp only [Bool.and_eq_true] at guard
    repeat cases ‹_ ∧ _›
    change _ ∧ _ ∧ a.core.model.deadlock = _
    exact ⟨eq_of_beq (by assumption), eq_of_beq (by assumption), eq_of_beq (by assumption)⟩
  · contradiction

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

def Links.inputs {p : Packet} (a : Links p) : Inputs p a.translation.model.M :=
  ⟨a.observation,a.ir,a.loaded,a.lowered,a.core,a.produced,a.ready,a.binding,a.bound,a.engine⟩

theorem Links.translated {p : Packet} (a : Links p) :
    Tr.trFull a.recorded = .ok a.translation ∧
    a.translation.model.M.Typed a.translation.model.S := by
  obtain ⟨st,front,full⟩ := Tr.check_of_accept a.accepted
  rw [a.front] at front
  cases front
  exact ⟨full,Tr.accept_typed a.accepted⟩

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

def prepare (p : Packet) : Except String (Links p) := do
  let ⟨ho⟩ ← requireFact "wrong observed invocation or result" (Observed p)
  let ⟨plain,hp⟩ ← checkedOk "plain check" (_root_.Surface.Check.checkModel p.graph p.id.model false)
  let ⟨b,hb⟩ ← admitEngine p
  let ⟨st,hst⟩ ← checkedOk "recording" (Front.run p.graph p.id.model)
  let ⟨t,ht⟩ ← checkedOk "production translation" (Tr.accept p.graph p.id.model)
  let v ← loadInputs p t.model.M ho b hb
  let ⟨ha⟩ ← checkedUnit (align p st t v.binding v.core)
  return ⟨ho,plain,hp,st,hst,t,ht,v.ir,v.loaded,v.lowered,v.core,v.produced,v.ready,
    v.binding,v.bound,v.engine,ha⟩

end F0029.RustSearch
