import Route
import FamilyCodec
import ProductFeed
import MarkFeed
import MemoFeed

/-! A single untrusted path from the requested graph and model through a
producer to an existing checker. Only the checker's acceptance supplies the
answer. Neither the pair inventory nor the producer selects the checker. -/

namespace F0.V11.Compiled.Families
open Surface (Graph)

inductive Target where
  | temporal (c : TemporalContext)
  | behavior (c : BehaviorContext)
  | branch (c : BranchContext)
  | past (c : PastContext)

def Target.kind : Target → Kind
  | .temporal _ => .temporal
  | .behavior _ => .behavior
  | .branch _ => .branch
  | .past _ => .past

def Target.base : Target → RefineContext
  | .temporal c => c.refined
  | .behavior c => c.fair.whole
  | .branch c => c.older.older.refined
  | .past c => c.older.refined

-- Route handles safety and reserves steps. Extend only its explicit
-- property omissions, never a pending request, a mixed plan or an error
-- from the selected checker. Resolve the shared linear fragment once.
def selectTarget (g : Graph) (m : String) : Except String Target := do
  match Routing.route g m with
  | .ok _ => throw "state route"
  | .error (.reserved _) => throw "step route"
  | .error (.unsupported (.omittedSettings xs)) =>
    unless xs.any (·.1 == "properties") && xs.all (fun x =>
        x.1 == "properties" || x.1 == "fairness") do throw s!"omissions {repr xs}"
  | .error (.unsupported why) => throw s!"route {repr why}"
  let w ← (readW g m).mapError Search.describe
  let p := w.older
  let t := p.older
  unless t.refined.steps.context.constraints.isEmpty && t.refined.steps.properties.isEmpty &&
      t.refined.standings.isEmpty do throw "mixed duties"
  let [(k, asked)] := t.standings | throw "property count"
  if asked.judged then return .temporal t
  let b ← (readB g m).mapError Search.describe
  let behaviorReady := (Temporal.single b.asks).isSome
  match p.judged, w.judged, behaviorReady with
  | [j], [], false =>
    if j.at_ != k then throw "history occurrence"
    return .past p
  | [], [j], false =>
    if j.at_ != k then throw "branch occurrence"
    return .branch w
  | [], [], true =>
    if let some why := selectionError b k then throw s!"selection {repr why}"
    return .behavior b
  | [], [], false =>
    match b.asks with
    | [(_, .unsupported why)] => throw ("unsupported " ++ Search.gapText why)
    | [(_, .unfair why)] => throw ("fairness " ++ Search.gapText why)
    | _ => throw "unselected property"
  | _, _, _ => throw "ambiguous property"

abbrev Cover := Tree × List V

-- Search output remains typed until the very last operation. In
-- particular, no summary of temporal arcs, history or ranks is sent.
private def temporalBytes (c : TemporalContext) (closed : Cover) : Except String ByteArray := do
  let some (k, _) := Temporal.single c.standings | throw "selection"
  -- Stop before enumeration at the hold checker's eight-body limit.
  unless Temporal.withinLimit c k do throw "product limit (8 bodies)"
  let e ← (ProductFeed.temporal {} c closed).mapError reprStr
  match e with
  | .inl p => Temporal.Controls.encode ⟨closed.1, p⟩
  | .inr l => Temporal.LoopControls.pack k l.states l.stem.length

private def behaviorBytes (c : BehaviorContext) (closed : Cover) : Except String ByteArray := do
  let some (k, _) := Temporal.single c.asks | throw "selection"
  let (e, t) ← (ProductFeed.behavior {} c closed).mapError reprStr
  match e, t with
  | .inl p, some cover => encodeBehavior k (.holds cover (.whole p))
  | .inl _, none => throw "missing proof tree"
  | .inr l, _ => encodeBehavior k (.refuted l t)

private def branchBytes (c : BranchContext) (closed : Cover) : Except String ByteArray := do
  let some (j, _) := singleBranch c | throw "selection"
  let (t, x, a) ← (MarkFeed.supply ⟨4096, 4096, 64, 100000⟩ c closed).mapError reprStr
  match a with
  | none => encodeBranch j.at_ (t, x, .holds)
  | some (.start v) => encodeBranch j.at_ (t, x, .start v)
  | some (.path vs) => encodeBranch j.at_ (t, x, .path vs)
  | some (.run _) => throw "branch run"

private def pastBytes (c : PastContext) (closed : Cover) : Except String ByteArray := do
  let some (_, j) := PastMemo.single c | throw "selection"
  let e ← (MemoFeed.supply ⟨4096, 4096, 4096, 100000⟩ c closed).mapError reprStr
  match e with
  | .inl x => encodePast j.at_ (.tree closed.1 x)
  | .inr (l, miss) => encodePast j.at_ (.loop l miss)

def produce (closed : Cover) : Target → Except String ByteArray
  | .temporal c => temporalBytes c closed
  | .behavior c => behaviorBytes c closed
  | .branch c => branchBytes c closed
  | .past c => pastBytes c closed

-- No search context or typed proposal is an input to replay. The limits
-- on typed evidence count nodes or offsets, separately from decoder units.
inductive Answer where
  | holds | refuted
  deriving DecidableEq, Repr

def replayBytes (g : Graph) (m : String) (bytes : ByteArray) : Except String Answer := do
  let t ← selectTarget g m
  match t.kind with
  | .temporal =>
    let some tag := bytes.data[0]? | throw "truncated"
    match tag.toNat with
    | 0 | 1 =>
      let _ ← Temporal.checkTemporalHold g m bytes
      return .holds
    | 2 =>
      let _ ← Temporal.checkTemporalLoop g m bytes
      return .refuted
    | _ => throw "family"
  | .behavior =>
    let (k, e) ← decodeBehavior bytes
    match checkBehavior g m k 4096 e with
    | .refused why => throw (reprStr why)
    | .accepted _ (.holds ..) => return .holds
    | .accepted _ (.refuted ..) => return .refuted
    | .accepted .. => throw "unexpected behavior outcome"
  | .branch =>
    let (k, t, x, a) ← decodeBranch bytes
    match checkBranch g m 32768 k t x a with
    | .refused why => throw (reprStr why)
    | .accepted _ _ .holds => return .holds
    | .accepted _ _ (.start _) | .accepted _ _ (.path _) => return .refuted
  | .past =>
    let (k, e) ← decodePast bytes
    match PastMemo.checkPast g m 32768 k e with
    | .refused why => throw (reprStr why)
    | .accepted _ _ _ (.holds ..) => return .holds
    | .accepted _ _ _ (.refuted ..) => return .refuted
    | .accepted .. => throw "unexpected past outcome"

end F0.V11.Compiled.Families
