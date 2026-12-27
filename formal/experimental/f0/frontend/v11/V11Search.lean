import V11Witness
import Std.Data.TreeMap

/-!
# Untrusted search

Explores a program breadth first and proposes a state set or a trace. Nothing here is imported
by a proof: `v11/audit` rejects a root that depends on this module.
-/

namespace F0.V11.Search
open SourceSem (Failure Gap Res)

inductive Found where
  | closed (states : List V)
  /-- Last state first. -/
  | failed (trace : List V) (failure : Failure) (seen : Nat)
  | gap (why : Gap) (at_ : V)
  /-- The constraints exclude a state that breaks an invariant. Neither verdict holds. -/
  | hidden (trace : List V)
  | large (seen : Nat)

instance : Inhabited Found := ⟨.large 0⟩

abbrev Seen := Std.TreeMap V (Option V) V.cmp

partial def traceOf (seen : Seen) (v : V) : List V :=
  match (seen.get? v).join with
  | some w => v :: traceOf seen w
  | none => [v]

/-- The new states among `ws` that the constraints let through, or why the search must stop. A step
constraint judges the pair, so a target already seen is judged again from this source. -/
def sift (c : Context) (from_ : Option V) (seen : Seen) (next : List V) :
    List V → Except Found (List V × Seen)
  | [] => .ok (next, seen)
  | w :: ws =>
    if c.steps.isEmpty && seen.contains w then sift c from_ seen next ws else
    match c.lets from_ w with
    | .ok true => if seen.contains w then sift c from_ seen next ws
      else sift c from_ (seen.insert w from_) (w :: next) ws
    | .ok false => if c.base.sound w then sift c from_ seen next ws
      else .error (.hidden (w :: (from_.map (traceOf seen)).getD []))
    | .fault => .error (.gap (.frame "constraint faults") w)
    | .gap g => .error (.gap g w)

partial def bfs (c : Context) (limit : Nat) : List V → List V → Seen → Found
  | [], [], seen => .closed seen.keys
  | [], next, seen => bfs c limit next.reverse [] seen
  | v :: rest, next, seen =>
    if seen.size > limit then .large seen.size else
    match c.base.look v with
    | .gap g => .gap g v
    | .fault => .gap (.frame "look") v
    | .ok (_, some f) => .failed (traceOf seen v) f seen.size
    | .ok (ws, none) => match sift c (some v) seen next ws with
      | .ok (next, seen) => bfs c limit rest next seen
      | .error found => found

def explore (c : Context) (limit : Nat) : Found :=
  match sift c none ∅ [] c.base.starts with
  | .ok ([], _) => .gap (.frame "no start satisfies the constraints") default
  | .ok (next, seen) => bfs c limit next.reverse [] seen
  | .error found => found

/-- Every state v1.0 reaches, in the order of embeddings, past failures as well. -/
partial def bfsOld (c : F0.Canonical.Context) (limit : Nat) :
    List SourceSem.Val → Std.TreeMap V SourceSem.Val V.cmp → Option (List SourceSem.Val)
  | [], seen => some seen.values
  | v :: rest, seen =>
    if seen.size > limit then none else
    match c.diagnostic v with
    | .ok _ =>
      let (rest, seen) := (c.edges v).foldl (fun (q, seen) w =>
        let k := embed w
        if seen.contains k then (q, seen) else (w :: q, seen.insert k w)) (rest, seen)
      bfsOld c limit rest seen
    | _ => none

def gapText : Gap → String
  | .fuel => "fuel"
  | .construct r s => s!"{r} at {s.lo}"
  | .name x => s!"unknown name {x}"
  | .frame w => w

def describe : Refusal → String
  | .admission e => s!"admission: {e}"
  | .gap g => s!"gap: {gapText g}"
  | .stop (.binding x _) => s!"stop: constant {x}"
  | .stop (.boundFault _) => "stop: bound"
  | .stop (.assumptionFalse i) => s!"stop: assumption {i} is false"
  | .stop (.assumptionFault i) => s!"stop: assumption {i} faults"
  | .stop .initFault => "stop: init faults"
  | .stop .emptyStart => "stop: no initial state"

/-- The module reader visits files and declarations in graph order. The model reader sees only
the selected model with its overrides applied. Recover the source location for the diagnostic
without changing the refusal on which the proof and the other readers rely. -/
private def admissionSite (g : Surface.Graph) (model why : String) : Option String := do
  if why == "modules: unsupported declaration" then
    return ← g.files.findSome? fun file => file.ast.items.findSome? fun item => do
      let (kind, name, span) ← match item with
        | .trait t => some ((if t.keyword == .effect then "effect" else "trait"), t.name, t.span)
        | .interface i => some ("interface", i.name, i.span)
        | .test t => some ("test", t.name, t.span)
        | _ => none
      return s!"{kind} {name.text} at {file.path} byte {span.lo}"
  guard (why == "unresolved model entry" || why == "modules: unsupported binding")
  let file ← g.files.find? (·.path == g.entry)
  let models := file.ast.items.filterMap fun | .model m => some m | _ => none
  let selected ← models.find? (·.name.text == model)
  let entries ← (F0.Modules.inherited models selected models.length).toOption
  let .type p _ _ span ← entries.find? (· matches .type ..) | none
  let name := String.intercalate "::" (p.segments.map (·.text))
  return s!"type binding {name} at {file.path} byte {span.lo}"

def admissionText (g : Surface.Graph) (model why : String) : String :=
  match admissionSite g model why with
  | some site => s!"{why}: {site}"
  | none => why

/-- The spelling of the census ledger, so that the runner can compare the two. -/
def scopeText : F0.Canonical.Coverage → String
  | .full => "-"
  | .projected excluded pending =>
    let path := fun (p : List String) => String.intercalate "::" p
    String.intercalate "," (excluded.map (fun (k, i) => s!"{k}@{i}") ++
      pending.map fun (i, a, b) => s!"refines@{i}:{path a}:{path b}")

/-- In a single file a byte span also identifies its enclosing function. For a
graph with imports a bare span cannot tell us which file to point at. -/
def gapIn (g : Surface.Graph) (gap : Gap) : String := Id.run do
  let .construct reason span := gap | return gapText gap
  let [file] := g.files | return gapText gap
  let contains := fun (f : Surface.FnItem) => f.span.lo <= span.lo && span.hi <= f.span.hi
  let owner := file.ast.items.findSome? fun
    | .fn f => if contains f then some f.name.text else none
    | .impl i => (i.items.find? contains).map fun f => s!"{i.ty.text}::{f.name.text}"
    | _ => none
  let context := (owner.map fun name => s!" in {name}").getD ""
  return s!"{reason}{context} at {file.path} bytes {span.lo}..{span.hi}"

def describeIn (g : Surface.Graph) : Refusal → String
  | .gap why => s!"gap: {gapIn g why}"
  | other => describe other

/-- Check the engine's trace as a proof would. The failure is ours: the engine's is not read. -/
def follow (c : Context) (tr : List V) : Found :=
  match tr with
  | [] => .gap (.frame "empty witness") default
  | v :: _ => match c.base.diagnostic v with
    | .ok (some f) => if brokenC c tr f then .failed tr f tr.length
      else .gap (.frame "the witness is no trace of the model") v
    | .ok none => .gap (.frame "the witness ends in a clean state") v
    | .fault => .gap (.frame "look") v
    | .gap g => .gap g v

/-- `search <graph> <model> <limit> [witness]` writes `cert.json`, and `old.json` when v1.0 also closes
the model. A witness is the engine's JSON report, and its trace replaces the search. It prints one tab-separated line and exits with 0 only if it wrote a certificate. -/
def main (args : List String) : IO UInt32 := do
  let (graph, model, limit, witness) ← match args with
    | [g, m, l] => pure (g, m, l, none)
    | [g, m, l, w] => pure (g, m, l, some w)
    | _ => throw (.userError "usage: graph model limit [witness]")
  let g ← graphFile graph
  let describe := describeIn g
  let limit := limit.toNat!
  let c ← match readC g model with
    | .ok c => pure c
    | .error (.admission why) => IO.println s!"refused\tadmission: {admissionText g model why}"; return 1
    | .error e => IO.println s!"refused\t{describe e}"; return 1
  let p := c.base
  let at_ := c.constraints.map fun k => s!"{k.source.setting.1}@{k.source.setting.2}"
  unless at_.isEmpty do IO.println s!"constraints\t{String.intercalate "," at_}"
  IO.println s!"scope\t{scopeText p.scope}\t{p.starts.length}"
  -- The runner may stop a long search. It must still learn that the model loads.
  (← IO.getStdout).flush
  if let (none, .ok c) := (witness, F0.Canonical.read g model) then
    let start := c.starts.foldl (fun s v => s.insert (embed v) v) ∅
    if let some vs := bfsOld c limit c.starts start then
      IO.FS.writeFile "old.json" (Lean.Json.arr (vs.map valJson).toArray).compress
  let write := fun (c : Certificate) => IO.FS.writeFile "cert.json" (c.toJson.compress ++ "\n")
  let begin_ ← IO.monoMsNow
  let found ← match witness with
    | none => pure (explore c limit)
    | some path => do pure (follow c (← engineTrace g model path))
  match found with
  | .closed vs =>
    write ⟨model, none, vs⟩
    IO.println s!"safe\t{vs.length}\t{(← IO.monoMsNow) - begin_}"; return 0
  | .failed tr f _ =>
    write ⟨model, some f, tr⟩
    IO.println s!"violation\t{tr.length}\t{(← IO.monoMsNow) - begin_}"; return 0
  | .hidden tr => IO.println s!"hidden\t{tr.length}"; return 1
  | .gap why _ => IO.println s!"gap\t{gapIn g why}"; return 1
  | .large n => IO.println s!"large\t{n}"; return 1

end F0.V11.Search
