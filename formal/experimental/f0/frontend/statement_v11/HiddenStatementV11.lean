import StepStatementV11

/-!
# Hidden action roles for an ordinary check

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

/-- Resolve each action on this state, once, excluding init and next themselves. Check
reachability transitively, starting at next alone. A refusal leaves the setting open. -/
def listing (g : Graph) (m : String) : Option Listing := do
  let .ok (p, _) := prepare g m | none
  let [(.set _ value _, pos)] := p.view.metadata.excluded.filter
    (fun e => sets ["hidden"] e.1) | none
  let xs := listOf value
  guard (!xs.isEmpty)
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
  let ids ← xs.mapM fun e => do
    let (i, f) ← lookup e
    guard (i != init && i != next && reached.contains i && f.selfParam.any (·.mode == .move))
    let .ok (.data d) := result env owner f | none
    guard (d == state)
    return (i, f.name.text)
  guard (decide (ids.map Prod.fst).Nodup)
  return ⟨pos, ids.map Prod.snd⟩

def remaining (roles : Listing) (omitted : List Setting) : Option (List Setting) := do
  let key := ("hidden", roles.position)
  guard (omitted.count key == 1)
  return omitted.erase key

/-- The ordinary proof remains about the same source, with the entire transition relation.
Only the role declaration is accounted for separately. -/
structure Claim (g : Graph) (m : String) (roles : Listing) (scope inner : Scope)
    (statement : Prop) : Prop where
  declared : listing g m = some roles
  accounted : remaining roles inner.omitted = some scope.omitted
  holds : statement

theorem claim {g m roles scope inner statement}
    (h : listing g m = some roles)
    (s : remaining roles (SourceDraft.Scope.omitted inner) = some (SourceDraft.Scope.omitted scope))
    (v : statement) : Claim g m roles scope inner statement := ⟨h, s, v⟩

end HiddenStatementV11
