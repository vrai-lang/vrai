import ReadBackCatalog

namespace F0029.RustSearch.ReadBack.Keyed
open Pipeline Pipeline.Surface
open _root_.Surface.Check (St)

/-- Read the original entry numbers before removing the handler binding.
    Restrict this pilot to one written invariant and no generated checks.
    Scope.Bound still requires separate classifier admission. -/
def binding (p : Packet) (l : Layout) : Option (_root_.Scope.Binding × Nat) := do
  let [file] := p.graph.files | none
  let .ok model := SourceSem.selectModel p.id.model file.ast.items | none
  let .atoms .. :: handle@(.type ..) :: sets := model.entries | none
  let (i,h) ← handle.handler?
  guard (i.text == l.iface && h.text == l.handler &&
    sets.filterMap (fun | .set k _ _ => some k.text | _ => none) ==
      ["init","next","invariants","deadlock"] && sets.length == 4)
  let [entry] := model.entries.zipIdx.filterMap (fun (e,j) => match e with
    | .set k _ _ => if k.text == "invariants" then some j else none
    | _ => none) | none
  let some .engineLinked := _root_.Scope.modeOf p.options | none
  let inv := _root_.Scope.inventory limits.depth file.ast.items model
  let b := _root_.Scope.Binding.ofInventory .engineLinked p.call inv
  guard (b.invariants == l.frame.requests.map (fun r => _root_.Scope.OccId.of r.1) &&
    b.invariants.length == 1 && b.assumptions.isEmpty && b.generated.isEmpty &&
    b.slots == [.request 0] && !b.deadlock.enabled &&
    SourceSem.Outcome.agrees p.graph p.id.model b)
  return (b,entry)

/-- Isolate the checker lookups from the packet comparisons. Demand an
    exact written slot, including the absence of a generated prefix. -/
structure Published where
  init : String × CertifiedRun.Site
  next : String × CertifiedRun.Site
  claim : CertifiedRun.Claim

def published (s : St) (t : Tr.TFull) : Except String Published := do
  let acts ← Tr.behaviorOf s
  if ← Tr.deadlockOf s then throw "deadlock enabled"
  let [] ← CertifiedRun.generated s | throw "generated prefix"
  let [c] ← CertifiedRun.claims s t | throw "expected one claim"
  let M := t.model.M
  unless !M.deadlock && !t.assumptionsOnly && t.ignored.isEmpty && t.propErrs.isEmpty &&
      t.props.isEmpty && M.fairness.isEmpty && M.assumes.isEmpty && M.constraints.isEmpty &&
      M.stepConstraints.isEmpty && M.stepProps.isEmpty && M.terminal.isNone && M.invs == [c.pred] do
    throw "extra obligations or predicate mismatch"
  return ⟨(acts.init.2.2,CertifiedRun.site acts.init),
    (acts.next.2.2,CertifiedRun.site acts.next),c⟩

def agreesWith {g m} (p : Packet) (e : Evidence g m) (pub : Published) : Bool :=
  let pr := p.program
  let ir := pr.model
  let atAction := fun i => do
    let act ← pr.actions[i]?
    return (act.name,← p.sites.actions[i]?)
  let decls := e.layout.frame.requests
  p.requests.length == 1 && ir.invariants.length == 1 &&
  atAction ir.init == some pub.init && atAction ir.next == some pub.next &&
  decls.map (fun d => siteOf d.2.span) ==
    p.requests.map (fun q => ⟨pub.claim.unit,q.lo,q.hi⟩) &&
  !ir.deadlock && !e.core.model.deadlock && e.core.source.index 0 == 0 &&
  e.core.model.invs.length == 1 && ir.refinements.isEmpty && ir.symmetry.isEmpty &&
  ir.view.isNone && ir.inductive_.isEmpty && ir.hidden.isEmpty && ir.log.isNone &&
  emptyArray ir.fairness && emptyArray ir.properties && ir.fair.isEmpty &&
  ir.assumptions.isEmpty && ir.constraints.isEmpty && ir.stepConstraints.isEmpty &&
  ir.stepProperties.isEmpty && ir.terminal.isNone

/-- Indexed by the packet, the independent admission, the typed F0029
    derivation and the actual production outputs. No result or issuer. -/
structure Inventory {p : Packet} (a : Admission p) (e : Evidence p.graph p.id.model)
    (s : St) (t : Tr.TFull) (sites : ExtraSites) where
  observation : Observed p
  layout : e.layout = a.layout
  declarations : catalog p sites e.layout = some ()
  recorded : s.effects = bindingOf e.layout
  bound : _root_.Scope.Binding
  entry : Nat
  source : binding p e.layout = some (bound,entry)
  independent : SourceSem.Outcome.Agrees p.graph p.id.model bound
  pub : Published
  production : published s t = .ok pub
  behavior : agreesWith p e pub = true
  ref : Frame.Ref
  projected : e.core.source.frame.header.invs = [ref]
  written : CertifiedRun.refs s "invariants" = [ref.expr]
  aligned : alignOne p s bound entry 0 (e.core.source.index 0) ref pub.claim = .ok ()

end F0029.RustSearch.ReadBack.Keyed
