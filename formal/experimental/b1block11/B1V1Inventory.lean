import B1V1Statement
import RustSearchInputs

namespace B1.V1.Scheduled
open F0029.RustSearch Surface

-- Values retained before the shared reader erases them. These have no
-- serialization. The common reader owns strict wire shape and duplicate keys.
structure Settings where
  backend : String
  workers : Nat
  gpu : Bool
  progress : Bool
  cache : Bool
  maxDistinct : Option Nat
  expectedDistinct : Option Nat
  maxMemoryBytes : Option Nat
  coi : Bool
  por : Bool
  deriving DecidableEq

def vm : Settings := ⟨"Vm",1,false,false,false,none,none,none,false,false⟩

structure Listing where
  model : String
  invariant : List String
  stepProperty : List String
  temporal : List String
  refinement : List String
  fairness : Nat
  deriving DecidableEq

structure Retained where
  schema : String
  issuer : String
  capture : String
  settings : Settings
  files : List String
  modelSite : CertifiedRun.Site
  inventory : List Listing

def AnswerStatus (p : Packet) : Prop :=
  match p.answer with
  | .closure _ => p.observed.exit = 0 ∧ p.observed.origin = none
  | .invariant .. => p.observed.exit = 12 ∧ p.observed.origin = some p.id

instance (p) : Decidable (AnswerStatus p) := by
  unfold AnswerStatus
  split <;> infer_instance

def observation (expected : CertifiedRun.Identity) (e : Retained) (p : Packet) : Bool :=
  let id := p.id
  let obs := p.observed
  e.schema == "vrai.rust-search/3" && e.issuer == contract &&
  decide (id = expected ∧ id = obs.id ∧ AnswerStatus p) &&
  !id.entry.isEmpty && !id.model.isEmpty &&
  [id.bindings,id.graph,id.sources,id.settings,id.tools,id.run,e.capture].all digest &&
  strict id.model p.options && decide (e.settings = vm) &&
  obs.mandatory == ["initialization","type_checks","deadlock"] &&
  !obs.cached && obs.unchecked.isEmpty && p.distinct > 0 &&
  p.graph.root == "." && p.graph.entry == id.entry &&
  p.graph.models.count id.model == 1 && p.graph.lowered.lookup id.model == some none &&
  p.program.model.name == id.model && e.files == p.graph.files.map (·.path) &&
  !p.requests.isEmpty &&
  decide (e.inventory = [⟨id.model,p.requests.map Request.name,[],[],[],0⟩])

def position (s : Span) : CertifiedRun.Site := ⟨0,s.lo,s.hi⟩

structure Declaration where
  name : String
  arity : Nat
  site : CertifiedRun.Site

def declaration (qualifier : String) (f : FnItem) : Declaration :=
  ⟨qualifier ++ f.name.text,f.params.length + (if f.selfParam.isSome then 1 else 0),
    position f.span⟩

def actions (h : Header) : List Declaration :=
  (h.methods.filter (·.kind == .action)).map (declaration (h.state.name.text ++ "::"))

-- Original order, including unused methods and free functions after impl.
def functions (h : Header) : List Declaration :=
  h.items.flatMap fun
    | .fn f => [declaration "" f]
    | .impl i => (i.items.filter (·.kind == .fn)).map (declaration (i.ty.text ++ "::"))
    | _ => []

def requestAt (entry : String) (r : Site) : Request :=
  ⟨String.intercalate "::" r.written.key,r.written.index,r.written.index,
    entry,r.declaration.lo,r.declaration.hi⟩

def requested (l : Layout) := l.sites.map (requestAt l.file)

def supportedModel (m : SpockIR.Model) : Bool :=
  m.deadlock && m.refinements.isEmpty && m.symmetry.isEmpty && m.view.isNone &&
  m.inductive_.isEmpty && m.hidden.isEmpty && m.log.isNone && emptyArray m.fairness &&
  emptyArray m.properties && m.fair.isEmpty && m.assumptions.isEmpty &&
  m.constraints.isEmpty && m.stepConstraints.isEmpty && m.stepProperties.isEmpty &&
  m.terminal.isNone

-- The Rust IR interns range endpoints as literal constants. They are
-- distinct from user bindings. A shared zero still has to match both uses.
def endpoints (f : FieldDecl) : List Int :=
  match f.ty with
  | .mk (.range (.mk (.int a) _) (.mk (.int b) _) true) _ => [a,b]
  | _ => []

def literal (ir : SpockIR.Program) (i : Nat) (n : Int) : Bool :=
  match ir.consts[i]? with
  | some k => match k.value,ir.tys[k.ty]? with
    | some (.mk (.int v) ty),some .int =>
      v == n && ty == k.ty && k.locals.isEmpty && k.name == toString n
    | _,_ => false
  | none => false

def field (ir : SpockIR.Program) (s : FieldDecl) (f : SpockIR.Field) : Bool :=
  s.name.text == f.name &&
  match s.ty,ir.tys[f.ty]? with
  | .mk (.path ⟨[id],_⟩ []) _,some .bool => id.text == "Bool"
  | .mk (.path ⟨[id],_⟩ []) _,some .int => id.text == "Int"
  | .mk (.range (.mk (.int a) _) (.mk (.int b) _) true) _,some (.range lo hi) =>
    literal ir lo a && literal ir hi b
  | _,_ => false

def stateLayout (h : Header) (ir : SpockIR.Program) : Bool :=
  match ir.types[ir.state]? with
  | some t => match t.kind with
    | .struct fs =>
      t.name == h.state.name.text && fs.length == h.state.fields.length &&
      ir.consts.size == (h.state.fields.flatMap endpoints).eraseDups.length &&
      (h.state.fields.zip fs).all fun (s,f) => field ir s f
    | _ => false
  | none => false

def inventory (e : Retained) (p : Packet) (h : Header) (l : Layout) : Bool :=
  let ir := p.program
  let m := ir.model
  let owner := h.state.name.text ++ "::"
  let sig := fun (d : Declaration) => (d.name,d.arity)
  supportedModel m && stateLayout h ir &&
  e.modelSite == position h.selected.span && m.name == h.selected.name.text &&
  ir.actions.toList.map (fun a => (a.name,a.params)) == (actions h).map sig &&
  p.sites.actions.toList == (actions h).map Declaration.site &&
  ir.actions[m.init]?.map (·.name) == some (owner ++ h.init) &&
  ir.actions[m.next]?.map (·.name) == some (owner ++ h.next) &&
  ir.fns.toList.map (fun f => (f.name,f.params)) == (functions h).map sig &&
  ir.fns.all (!·.recursive) && p.sites.fns.toList == (functions h).map Declaration.site &&
  decide (p.requests = requested l) && m.invariants.length == p.requests.length &&
  p.requests.zipIdx.all fun (r,i) =>
    r.occurrence == i && r.position == i && !r.name.isEmpty && !r.file.isEmpty &&
    [r.lo,r.hi,r.occurrence,r.position].all (· ≤ 4294967295) &&
    match m.invariants[i]? with
    | none => false
    | some j => ir.fns[j]?.map (·.name) == some r.name &&
      (ir.fns.toList.filter (·.name == r.name)).length == 1 &&
      p.sites.fns[j]? == some ⟨0,r.lo,r.hi⟩

end B1.V1.Scheduled
