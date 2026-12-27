import StepStatementV11

/-!
# State predicates declared in `inductive`

Unsigned, experimental. In the engine's state check these are invariants. An occurrence that is
already an invariant keeps its slot. Every other predicate gets the next slot in declaration order.
This says nothing about whether this particular list suffices as a strengthening for induction.
-/
namespace InductiveStatementV11
open Surface SourceSem F0.V11
open SourceDraft (Setting Scope)

private def predicates (es : List ModelEntry) (key : String) : Option (List Expr) :=
  match setting es key with
  | none => some []
  | some (.mk (.seq xs) _, _) => some xs
  | some (value@(.mk (.path _) _), _) => some [value]
  | _ => none

private def pathOf (e : Expr) : Option (String × String) := do
  let (o, f) ← pair e
  return (o.text, f.text)

/-- Use the same state owner and method resolution as the loader. Read the effective settings
after linking and inheritance, including their original order. -/
private def listed (g : Graph) (m : String) : Option (Listing × List String) := do
  let .ok (plan, _) := prepare g m | none
  let .ok (_, items) := entryItems plan.canonical | none
  let .ok selected := selectModel m items | none
  let es := selected.entries
  let some (i, _, _) := settingAt es "inductive" | none
  let .ok owner := F0.Loading.endpoints items es | none
  let names : String → Option (List String) := fun key => do
    let xs ← predicates es key
    let .ok fs := xs.mapM (resolve items owner .state i) | none
    return fs.map (·.name)
  let extra ← names "inductive"
  guard (!extra.isEmpty)
  return (⟨i, extra⟩, ← names "invariants")

/-- Only the selected model in the entry file gets an override. Its inherited slot stays in
place. If there was no invariants setting, append it, so no setting moves. Keep the source's
`inductive` entry for the inner claim, which must still list it as omitted. -/
def expand (g : Graph) (m : String) : Option (Graph × Listing) := do
  let entry :: rest := g.files | none
  guard (entry.path == g.entry)
  let .ok c := F0.Models.compose { g with files := [entry] } m | none
  let es := c.slots.map (·.entry)
  let extra ← predicates es "inductive"
  guard (!extra.isEmpty)
  let before ← predicates es "invariants"
  let (asked, prior) ← listed g m
  let combined ← extra.foldlM (fun acc e => do
    let path ← pathOf e
    return if acc.any (fun a => pathOf a == some path) then acc else acc ++ [e]) before
  let span := c.selected.span
  let inv := ModelEntry.set ⟨"invariants", span⟩ (.mk (.seq combined) span) span
  let items := entry.ast.items.map fun
    | .model x => Item.model (if x.name.text != m then x else
        let own := x.entries
        let entries := if own.any (sets ["invariants"]) then
          own.map fun e => if sets ["invariants"] e then inv else e
        else own ++ [inv]
        { x with entries })
    | x => x
  let read := { g with files := { entry with ast := ⟨items⟩ } :: rest }
  let (again, actual) ← listed read m
  let expected := asked.names.foldl (fun acc n => if acc.contains n then acc else acc ++ [n]) prior
  guard (decide (asked = again) && actual == expected)
  return (read, asked)

/-- Remove only the single setting whose predicates are now in the checked invariant list. -/
def remaining (asked : Listing) (omitted : List Setting) : Option (List Setting) := do
  let key := ("inductive", asked.position)
  guard (omitted.count key == 1)
  return omitted.erase key

/-- The inner statement is applied to the expanded graph and its own scope. The graph,
predicate inventory and change in scope are all checked by the kernel. -/
def Claim (g : Graph) (m : String) (asked : Listing) (scope : Scope)
    (statement : Graph → Scope → Prop) : Prop :=
  ∃ (read : Graph) (inner : Scope), expand g m = some (read, asked) ∧
    remaining asked inner.omitted = some scope.omitted ∧ statement read inner

theorem claim {g m asked scope read inner} {statement : Graph → Scope → Prop}
    (expanded : expand g m = some (read, asked))
    (rest : remaining asked (SourceDraft.Scope.omitted inner) = some (SourceDraft.Scope.omitted scope))
    (proof : statement read inner) : Claim g m asked scope statement :=
  ⟨read, inner, expanded, rest, proof⟩

end InductiveStatementV11
