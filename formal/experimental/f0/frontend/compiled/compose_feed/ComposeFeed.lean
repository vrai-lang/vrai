import ComposeCheck
import BoundedReach

/-! Untrusted proposals for finite composition. The only call returning a
decision replays the evidence against the original graph. -/
namespace F0.V11.Compiled.ComposeFeed
open ComposeMap

structure Limits where
  graph : Nat
  reach : ReachLimits

inductive Stop where
  | graph | fair | unsupportedEdge
  | reach (why : ReachStop)
  | check (why : Reason)
  deriving DecidableEq, Repr

private def spend (left n : Nat) : Except Stop Nat :=
  if left < n then .error .graph else .ok (left - n)

/-- Bound the input walk independently of the source spans. The temporary
child lists here are views of one syntax node, never a rewritten graph. -/
private def visit : Nat → Nat → Specialize.Node → Except Stop Nat
  | 0, _, _ => .error .graph
  | d + 1, left, x => do
    let left ← spend left 1
    let left ← (Specialize.names x).foldlM (fun n s => spend n s.utf8ByteSize) left
    (Specialize.parts x).foldlM (visit d) left

private def inspectItem (left : Nat) (i : Surface.Item) : Except Stop Nat := do
  let span := Import.itemSpan i
  let mut rest ← spend left (1 + (span.hi - span.lo))
  match i with
  | .use u =>
    for a in u.givens do
      rest ← spend rest 1
      match a with
      | .type _ t _ => rest ← visit 128 rest (.type t)
      | .const _ e _ => rest ← visit 128 rest (.expr e)
  | .impl x =>
    rest ← spend rest x.items.length
    for t in x.traitArgs ++ x.tyArgs do rest ← visit 128 rest (.type t)
  | .model x => rest ← spend rest x.entries.length
  | .spec x => rest ← spend rest x.entries.length
  | _ => pure ()
  (Specialize.ofItem i).foldlM (visit 128) rest

/-- Graph work units, separate from payload bytes and traversal fuel.
Reserve whole input passes before building anything. Allow every model
to inherit every entry and constant, and every type binding to duplicate
each handler. Reserve the checker's full per-function specialization cap
for generic bodies and a variant, application and fold per syntax site.
Charge direct and linked paths, including the failed direct attempt, twice
(producer and checker). These structural charges do not meter Lean heap
allocation or the internals of the existing readers and evaluator. -/
private def reserve (g : Surface.Graph) (m : String) (limit : Nat) : Except Stop Unit := do
  let mut left ← spend limit (1 + g.entry.utf8ByteSize + g.root.utf8ByteSize + m.utf8ByteSize)
  let mut models := 0
  let mut bindings := 0
  let mut generic := false
  for f in g.files do
    left ← spend left (1 + f.path.utf8ByteSize + (f.module.getD "").utf8ByteSize)
    for i in f.ast.items do
      left ← inspectItem left i
      match i with
      | .model x =>
        models := models + 1
        for e in x.entries do
          if let .type .. := e then bindings := bindings + 1
      | .fn x => generic := generic || !x.typeParams.isEmpty
      | _ => pure ()
  let source := limit - left
  let flat := source * (1 + bindings + models)
  let bodies := if generic then Specialize.maxInstances + 1 else 1
  let specialize := (source + flat) * bodies * 4
  -- Flattening and its reverse maps, specialization and handler images.
  let _ ← spend left (2 * (source + 2 * flat + 2 * specialize))
  return ()

private def digits (n : Nat) := n.log2 / 7 + 1
private def stringBytes (s : String) := digits s.utf8ByteSize + s.utf8ByteSize
private def placeBytes (p : Import.Place) := stringBytes p.file + digits p.index

/-- The traversal accounts for the tree or trace. Debit the rest of the
typed proposal first (tags, arities, indices and length-prefixed UTF-8).
The reverse maps and bindings are shared with the checker passes. -/
private def payload (bs : List Handle.Binding) (loc : Option Locations) (lim : ReachLimits) :
    Except Stop ReachLimits := do
  let mut used := 1 + digits bs.length
  for b in bs do
    used := used + stringBytes b.effect + stringBytes b.handler + digits b.position
  if let some l := loc then
    used := used + digits l.items.length + digits l.origins.length + digits l.copies.length
    for p in l.items do used := used + placeBytes p
    for o in l.origins do
      used := used + 1
      match o with
      | .entry file model k => used := used + stringBytes file + stringBytes model + digits k
      | .value p => used := used + placeBytes p
      | .given p k => used := used + placeBytes p + digits k
    for c in l.copies do
      used := used + stringBytes c.effect + stringBytes c.handler + stringBytes c.name
  if used > lim.bytes then throw (.reach .bytes)
  return { lim with bytes := lim.bytes - used }

private def normalize (g : Surface.Graph) (m : String) :
    Except Stop (Compose.Normal × Option Locations) := do
  match Compose.compose g m with
  | .ok n => return (n, none)
  | .error _ =>
    unless Import.needed g do throw (.check .normalization)
    let .ok flat := Import.flatten g m | throw (.check .flatten)
    let .ok n := Compose.compose flat.graph m | throw (.check .normalization)
    return (n, some ⟨flat.items, flat.origins, flat.copies⟩)

private def readStop : Refusal → Stop
  | .gap .fuel => .reach .fuel
  | .gap _ => .reach .gap
  | .stop .initFault | .stop (.boundFault _) | .stop (.assumptionFault _) => .reach .fault
  | .stop .emptyStart => .reach .noStart
  | _ => .check .program

def propose (g : Surface.Graph) (m : String) (lim : Limits) : Except Stop Evidence := do
  reserve g m lim.graph
  let (n, locations) ← normalize g m
  let reach ← payload n.bindings locations lim.reach
  let c ← (readR n.graph m .finite).mapError readStop
  let some scope := n.scope c.steps.context.base.scope | throw (.check .coverage)
  unless n.places c do throw (.check .places)
  unless n.commits m c.steps.context do throw (.check .commitment)
  if c.standings.any (fun r => decide (r.2 = .fair)) then throw .fair
  unless c.standings.all (fun r => decide (r.2 = .selected)) do throw (.check .unsupported)
  if let .projected xs _ := scope then
    if xs.any (fun x => x.1 == "fairness") then throw .fair
  let proof ← match ← (BoundedReach.explore c reach).mapError Stop.reach with
    | .closed t _ _ => pure (ProofData.tree t)
    | .state tr i => pure (.state tr i)
    | .edge .. => throw .unsupportedEdge
  return ⟨proof, n.bindings, locations⟩

/-- Replay performs the inverse mapping (describe / locate / outcomeAt).
A false state keeps its physical slot and reversed trace. The exclusive
checker limit admits exactly the inclusive traversal bound. -/
def run (g : Surface.Graph) (m : String) (lim : Limits) : Except Stop Decision := do
  let e ← propose g m lim
  (checkCompose g m (lim.reach.states + 1) e).mapError Stop.check

end F0.V11.Compiled.ComposeFeed
