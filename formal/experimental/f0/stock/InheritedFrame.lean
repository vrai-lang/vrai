import SemFrameInductive
import SemCheck

/- One inheritance edge, literal overrides and an optional child expectation.
   The ordinary reader remains responsible for the inherited annotation. -/
namespace InheritedFrame
open Surface SourceSem

inductive Refusal where
  | unit | missing | ambiguous | noBase | cycle | deeper
  | duplicate | unknownConstant | badLiteral | unsupported
  | gap (g : Gap) | stop (s : LoadStop)
  | metadata (reason : InductiveFrame.Reason)
  deriving DecidableEq

private def unique (items : List Item) (name : String) : Except Refusal ModelItem :=
  match items.filterMap (fun
    | .model x => if x.name.text == name then some x else none
    | _ => none) with
  | [] => .error .missing
  | [x] => .ok x
  | _ => .error .ambiguous

private def literal (ty : TypeExpr) (e : Expr) : Bool :=
  match typeName? ty, e with
  | some "Bool", .mk (.bool _) _ => true
  | some "Int", .mk (.int n) _ => inRange n
  | _,_ => false

private def bindings (items : List Item) (es : List ModelEntry) :
    Except Refusal (List (String × ModelEntry)) := do
  let mut seen : List (String × ModelEntry) := []
  for entry in es do
    if let .const n v _ := entry then
      if seen.any (·.1 == n.text) then throw .duplicate
      let [decl] := items.filterMap (fun
        | .const c => if c.name.text == n.text then some c else none
        | _ => none) | throw .unknownConstant
      unless decl.value.isNone && literal decl.ty v do throw .badLiteral
      seen := (n.text,entry) :: seen
  return seen

-- Match spock_types/src/lower.rs:943-979 for this subset. Each override
-- occupies its parent's slot. No other child setting can change the model.
private def merge (items : List Item) (parent child : ModelItem) :
    Except Refusal (List ModelEntry) := do
  let old ← bindings items parent.entries
  let overrides ← bindings items child.entries
  let mut expected := false
  for entry in child.entries do
    match entry with
    | .const n .. =>
      unless old.any (·.1 == n.text) do throw .unknownConstant
    | .set k _ _ =>
      unless k.text == "expect" do throw .unsupported
      if expected then throw .duplicate
      expected := true
    | _ => throw .unsupported
  return parent.entries.map fun
    | e@(.const n ..) => (overrides.lookup n.text).getD e
    | e => e

def flatten (g : Graph) (m : String) : Except Refusal Graph := do
  let .ok (_,items) := entryItems g | throw .unit
  let child ← unique items m
  let some base := child.base | throw .noBase
  if base.text == m then throw .cycle
  let parent ← unique items base.text
  if let some next := parent.base then
    if next.text == m || next.text == base.text then throw .cycle
    throw .deeper
  let es ← merge items parent child
  let flat := {child with base := none, entries := es}
  return {g with files := g.files.map fun file =>
    {file with ast := {items := file.ast.items.map fun
      | .model x => .model (if x.name.text == m then flat else x)
      | item => item}}}

def project (g : Graph) (m : String) : Except Refusal Graph := do
  let flat ← flatten g m
  match InductiveFrame.read flat m with
  | .error err => throw (.metadata err.reason)
  | .ok a =>
    let op := InductiveFrame.operational flat m a
    match load op m with
    | .gap g => throw (.gap g)
    | .stop s => throw (.stop s)
    | .ready .. => return op

-- Distinguish projection refusal from replay returning false. A false check
-- only rejects this witness, it does not certify safety.
def replay (g : Graph) (m : String) (tr : List Val) (f : Failure) : Except Refusal Bool :=
  (project g m).map fun op => checkViolation op m tr f

def ViewViolation (g : Graph) (m : String) (tr : List Val) (f : Failure) : Prop :=
  ∃ op, project g m = .ok op ∧ Violation op m tr f

theorem replay_sound {g m tr f} (h : replay g m tr f = .ok true) :
    ViewViolation g m tr f := by
  unfold replay at h
  cases eq : project g m with
  | error err => rw [eq] at h; cases h
  | ok op =>
    rw [eq] at h
    exact ⟨op,eq,checkViolation_sound (Except.ok.inj h)⟩

end InheritedFrame
