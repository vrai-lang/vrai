import QuantifiedRows

/- Structural comparison at the source evaluator boundary, before deduplication.
   The IR supplies indices, never the domain or enum names used by the source. -/
namespace F0029.MapRows
open RustSearch Quantified SourceSem

structure Layout where
  key : Nat
  tag : Nat
  size : Nat
  choices : Nat

def layout (ctx : Ctx) (p : SpockIR.Program) : Option Layout := do
  let [field] := ctx.frame.state.fields | none
  let some (.map (.atoms domain) (.variant variant)) := ofType ctx field.ty | none
  let some keys := ctx.frame.domains.lookup domain | none
  let some tags := ctx.frame.variants.lookup variant | none
  let state ← p.types[p.state]?
  let .struct [f] := state.kind | none
  guard (state.name == ctx.frame.state.name.text && f.name == field.name.text)
  let .map k v ← p.tys[f.ty]? | none
  let .defn a ← p.tys[k]? | none
  let .defn b ← p.tys[v]? | none
  let kd ← p.types[a]?
  let vd ← p.types[b]?
  let .atoms labels := kd.kind | none
  let .variant cs := vd.kind | none
  guard (kd.name == domain && vd.name == variant && labels == keys &&
    cs.map (·.name) == tags && cs.all (·.fields.isEmpty) &&
    !keys.isEmpty && !tags.isEmpty && keys.Nodup && tags.Nodup)
  return ⟨a,b,keys.length,tags.length⟩

/-- Every key exactly once in declaration order. No default or lossy map conversion. -/
def canonical (l : Layout) (p : SpockIR.Program) : SpockIR.Val → Bool
  | .struct d [.map kvs] =>
    d == p.state && kvs.length == l.size && kvs.zipIdx.all fun
      | ((.atom a i,.ctor b j []),n) => a == l.key && b == l.tag && i == n && j < l.choices
      | _ => false
  | _ => false

def targets (r : Row) := r.2.map (·.2.2.2)

def inventory (ctx : Ctx) (p : Packet) : Bool :=
  let m := p.program.model
  let linked := fun (i : Nat) (f : Surface.FnItem) =>
    p.program.actions[i]?.map (·.name) == some (ctx.frame.state.name.text ++ "::" ++ f.name.text) &&
    p.sites.actions[i]? == some ⟨0,f.span.lo,f.span.hi⟩
  linked m.init ctx.frame.init && linked m.next ctx.frame.next &&
  !m.deadlock && !ctx.frame.deadlock.enabled && m.assumptions.isEmpty &&
  m.constraints.isEmpty && m.stepConstraints.isEmpty && m.stepProperties.isEmpty &&
  ctx.frame.requests.length == 1 && m.invariants.length == 1 &&
  p.requests == ctx.frame.requests.map (fun (o,f) =>
    ⟨ctx.frame.state.name.text ++ "::" ++ f.name.text,o.index,o.index,p.graph.entry,f.span.lo,f.span.hi⟩) &&
  (p.requests.zip m.invariants).all fun (r,i) =>
    p.program.fns[i]?.map (·.name) == some r.name && p.sites.fns[i]? == some ⟨0,r.lo,r.hi⟩

def shape (p : Packet) (rows : List Row) : Bool :=
  match load p.graph p.id.model with
  | .ready ctx _ => (layout ctx p.program).any fun l =>
      inventory ctx p && rows.all fun r =>
        canonical l p.program r.1 && (targets r).all (canonical l p.program)
  | _ => false

/-- Source steps must be successful, including when the output list is empty.
    Equality of lists observes order, duplicates and every enabled arm. -/
def Ordered (p : Packet) (rows : List Row) : Prop :=
  match load p.graph p.id.model, rows.head? with
  | .ready ctx [v], some first =>
    sourceState p.program first.1 = some v ∧
    rows.map (fun r => (sourceState p.program r.1).map (step ctx)) =
      rows.map (fun r => (sourceRows p.program (targets r)).map (fun vs => Run.done vs false)) ∧
    rows.map (fun r => (sourceState p.program r.1).map (preds ctx)) =
      rows.map (fun _ => some [Pred.verdict .holds])
  | _, _ => False

def Executed (p : SpockIR.Program) (rows : List Row) : Prop :=
  let c : SpockIR.Ctx := ⟨p,#[]⟩
  SpockIR.Ctx.load p = .ok c ∧
  c.initStates = .ok (rows.take 1 |>.map Prod.fst) ∧
  rows.map (fun r => raw p r.1) = rows.map expected ∧
  rows.map (fun r => p.model.invariants.map (fun i => c.predicate i r.1)) =
    rows.map (fun _ => [.ok true])

end F0029.MapRows
