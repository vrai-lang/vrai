import StepStatementV11

/-!
# Trace declarations for an ordinary check

Spock uses these roles to interpret logs. In a state check every step of `next` still counts.
Keep the original graph, including all the calls, and check the declaration against its actions.
This experimental claim does not interpret any observation or certify a trace against a log.
-/
namespace HiddenStatementV11
open Surface F0.V11
open SourceSem (entryItems selectModel pair setting)
open SourceDraft (Setting Scope)

/-- Only calls in action position, as in the engine's visit of step bindings. In particular
an enabledness test of an action does not make it a step of the model. -/
private def calls : Nat → Act → List Nat
  | 0, _ => []
  | n + 1, a =>
    match a with
    | .ret _ | .unused => []
    | .require _ b | .let_ _ b | .any _ b => calls n b
    | .ite _ b c | .bind b c => calls n b ++ calls n c
    | .arms bs => bs.flatMap (calls n)
    | .match_ _ _ bs => bs.flatMap fun (_, _, b) => calls n b
    | .call i _ => [i]

private def steps (env : Env) : Nat → List Nat → List Nat → Option (List Nat)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | n + 1, i :: rest, seen => do
    if seen.contains i then return ← steps env n rest seen
    let f ← nth env.acts i
    let .ok body := compileAct env f | none
    steps env n (calls budget body ++ rest) (i :: seen)

/-- De Bruijn indices move past all the names bound by a match arm. Alternatives
bind the same names in the same order, checked by the elaborator. -/
private def bindings : Nat → Pat → Option Nat
  | 0, _ => none
  | n + 1, p =>
    match p with
    | .wild | .lit _ => some 0
    | .bind => some 1
    | .con _ ps => (ps.mapM (bindings n)).map List.sum
    | .or ps => ps.head?.bind (bindings n)

/-- In the compiled decoder, `current` names self, then the last action result on
this path. Local bindings shift the index without changing the state. A call in
tail position ends the path. Only action calls count, never enabledness tests. -/
private def chained : Nat → Nat → Act → Bool
  | 0, _, _ => false
  | n + 1, current, a =>
    match a with
    | .unused => false
    | .ret _ => true
    | .call _ (.var i :: _) => i == current
    | .call .. => false
    | .require _ b => chained n current b
    | .let_ _ b | .any _ b => chained n (current + 1) b
    | .bind b c => chained n current b && chained n 0 c
    | .ite _ b c => chained n current b && chained n current c
    | .arms bs => bs.all (chained n current)
    | .match_ _ _ bs => bs.all fun (p, _, b) =>
      (bindings budget p).any fun k => chained n (current + k) b

/-- Absence and an explicitly empty list assign different owners. Keep both the
ordered declarations and the resolved partition of the steps under next. -/
structure Declarations where
  hidden : Option Listing
  inputs : Option Listing
  environment : Option Listing
  log : Option Listing
  owners : List (String × String)

def keys := ["hidden", "inputs", "environment", "log"]

/-- Linker targets use file paths for identity. Publish the corresponding
module name, keeping the owner and member distinct across imports. -/
private def actionName (g : Graph) (owner member : String) : Option String := do
  let target := if owner.isEmpty then member else owner ++ "::" ++ member
  let qualified := g.files.findSome? fun file => do
    let suffix ← target.dropPrefix? (file.path ++ "#")
    let mod ← file.module
    return mod ++ "::" ++ suffix.toString
  let name := qualified.getD target
  guard (!name.toList.any fun c => c == '/' || c == '\\' || c == '#')
  return name

/-- Check all trace declarations together. The decoder need not be called by next. -/
def listing (g : Graph) (m : String) : Option Declarations := do
  let .ok (p, _) := prepare g m | none
  let entries := p.view.metadata.excluded
  guard (entries.any fun e => sets keys e.1)
  let .ok (_, all) := entryItems p.view.graph | none
  let items := all.filter (!isTest ·)
  let .ok model := selectModel m items | none
  let es := entriesOf model
  let .ok (_, env) := environment items es | none
  let .ok owner := F0.Loading.endpoints items es | none
  let state ← declAt env owner
  let lookup := fun (e : Expr) => do
    let (o, name) ← pair e
    guard (o.text == owner)
    callable env.acts owner name.text
  let (first, _) ← setting es "init"
  let (then_, _) ← setting es "next"
  let (init, _) ← lookup first
  let (next, _) ← lookup then_
  let reached ← steps env budget [next] []
  let read : String → Option (Option Listing) := fun (key : String) => do
    let found := entries.filter (fun e => sets [key] e.1)
    if found.isEmpty then return none
    let [(.set _ value _, pos)] := found | none
    let xs := if key == "log" then [value] else listOf value
    let ids ← xs.mapM fun e => do
      let (i, f) ← lookup e
      guard (i != init && i != next && f.selfParam.any (·.mode == .move))
      let .ok (.data d) := result env owner f | none
      guard (d == state)
      if key == "log" then
        guard (f.params.length == 1)
        let some decoder := nth env.acts i | none
        let .ok body := compileAct env decoder | none
        guard (chained budget 1 body)
      else
        guard (reached.contains i)
      return (i, f.name.text)
    guard (decide (ids.map Prod.fst).Nodup)
    return some (Listing.mk pos (ids.map Prod.snd))
  let hidden ← read "hidden"
  let inputs ← read "inputs"
  let environment ← read "environment"
  let log ← read "log"
  let invisible := (hidden.map (·.names)).getD []
  guard (inputs.all fun xs => xs.names.all (!invisible.contains ·))
  guard (environment.all fun xs => inputs.isSome && xs.names.all (invisible.contains ·))
  let actions := env.acts.zipIdx.filter fun (_, i) => i != init && i != next && reached.contains i
  let owners ← actions.mapM fun (a, _) => do
    let name := a.item.name.text
    let giver := if a.owner == owner && invisible.contains name then
        if environment.all (·.names.contains name) then "environment" else "system"
      else if inputs.all (fun xs => a.owner == owner && xs.names.contains name) then "test" else "system"
    return (← actionName g a.owner name, giver)
  guard (decide (owners.map Prod.fst).Nodup)
  return ⟨hidden, inputs, environment, log, owners⟩

def remaining (roles : Declarations) (omitted : List Setting) : Option (List Setting) := do
  let declared := keys.zip [roles.hidden, roles.inputs, roles.environment, roles.log]
  let mut rest := omitted
  for (key, listed) in declared do
    let some xs := listed | continue
    let entry := (key, xs.position)
    guard (rest.count entry == 1)
    rest := rest.erase entry
  guard (!rest.any fun e => keys.contains e.1)
  return rest

/-- The ordinary proof remains about the same source, with the entire transition relation.
Only the role declaration is accounted for separately. -/
structure Claim (g : Graph) (m : String) (roles : Declarations) (scope inner : Scope)
    (statement : Prop) : Prop where
  declared : listing g m = some roles
  accounted : remaining roles inner.omitted = some scope.omitted
  holds : statement

theorem claim {g m roles scope inner statement}
    (h : listing g m = some roles)
    (s : remaining roles (SourceDraft.Scope.omitted inner) = some (SourceDraft.Scope.omitted scope))
    (v : statement) : Claim g m roles scope inner statement := ⟨h, s, v⟩

end HiddenStatementV11
