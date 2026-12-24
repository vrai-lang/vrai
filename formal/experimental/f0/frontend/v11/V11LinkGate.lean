import V11Constrain
import SemQuote

/-!
# The corpus gate of the fallback linker

On every model that the pinned linker accepts, `Link.resolve` must give the same `Result`: the graph, the
specs with their files, the source of every item and entry, and the type arguments. The refinement
requests read against the two must be equal too, or refused with the same words. A model of one
file that only the fallback accepts must keep its declarations as written, up to `T { x }` for
`T { x: x }`. For the other models that
only the fallback accepts, the gate shows nothing. Observed evidence. Nothing imports this file.
-/

namespace F0.V11.LinkGate
open Lean Surface Frontend Loading

/-- Quoted trees are equal only if the values are. -/
def same {α} [ToExpr α] (a b : α) : Bool := toExpr a == toExpr b

def parts (a b : Modules.Result) : List (String × Bool) :=
  [("original", same a.original b.original), ("graph", same a.graph b.graph),
   ("files", a.files == b.files), ("entries", a.entries == b.entries), ("specs", same a.specs b.specs),
   ("type arguments", same a.typeArguments b.typeArguments)]

/-- The requests as admission reads them. What it validates besides does not depend on the linker. -/
def pendingOf (g : Graph) (m : String) (r : Modules.Result) : Except String (List Pending) := do
  let flat ← Integrated.models r.graph m
  let .ok (_, items) := SourceSem.entryItems flat | throw "unit"
  let .ok model := SourceSem.selectModel m items | throw "selection"
  return (← planOf g (.fallback r) flat m items model.entries flat []).pending

def samePending : Except String (List Pending) → Except String (List Pending) → Bool
  | .ok a, .ok b => a.length == b.length && (a.zip b).all fun (p, q) =>
      p.position == q.position && same p.request q.request && same p.target q.target &&
        same p.mapping q.mapping
  | .error a, .error b => a == b
  | _, _ => false

/-- What the pinned walk writes for the field `x` of a literal `T { x }`: `some x`. -/
def spelled (id : Lean.Expr) : Lean.Expr :=
  let mark : Surface.Ident := ⟨"?", ⟨0, 1⟩⟩
  let value : Surface.Expr := .mk (.path ⟨[mark], mark.span⟩) mark.span
  (toExpr (some value)).replace fun e =>
    if e == toExpr mark then some id else if e == toExpr mark.span then some id.appArg! else none

/-- Equal, except that `b` spells out the fields that `a` leaves short. -/
partial def expands (a b : Lean.Expr) : Bool :=
  a == b || match a, b with
    | .app f x, .app g y =>
      (expands f g && expands x y) ||
        (f == g && f.isAppOfArity ``Prod.mk 3 && x.isAppOf ``Option.none && y == spelled f.appArg!)
    | _, _ => false

/-- In a graph of one file no declaration gets another name, so linking must return every type,
struct, impl and function as written. This reaches the patterns that only the fallback reads. -/
def unchanged (g : Graph) (r : Modules.Result) : Bool :=
  let bodies := fun (g : Graph) => (g.files.flatMap (·.ast.items)).filter fun
    | .type _ | .struct _ | .impl _ | .fn _ => true
    | _ => false
  g.files.length != 1 || expands (toExpr (bodies g)) (toExpr (bodies r.graph))

/-- One line for a model: the verdict, how many requests it has, and what was seen. -/
def judge (g : Graph) (m : String) : String :=
  let admitted := (Integrated.modules g m).toOption.isSome
  let linker := if admitted then "pinned" else "fallback"
  match F0.Modules.resolve g m, Link.resolve g m with
  | .ok a, .ok b =>
    let bad := (parts a b).filterMap fun (n, ok) => if ok then none else some n
    let (p, q) := (pendingOf g m a, pendingOf g m b)
    let bad := if samePending p q then bad else bad ++ ["pending"]
    let count := match p with | .ok ps => toString ps.length | .error e => s!"refused: {e}"
    s!"{if bad.isEmpty then "equal" else "DIFFERS"}\t{linker}\t{count}\t{String.intercalate "," bad}"
  | .ok _, .error e => s!"DIFFERS\t{linker}\t-\trefused: {e}"
  | .error e, .ok r => s!"{if unchanged g r then "wider" else "DIFFERS"}\t{linker}\t-\t{e}"
  | .error e, .error f =>
    if e == f then s!"both refuse\t{linker}\t-\t{e}" else s!"both refuse\t{linker}\t-\t{e} | {f}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (.userError "usage: graphs")
  for line in (← IO.FS.lines path) do
    let g ← IO.ofExcept (Json.parse line >>= decodeGraph)
    for m in g.models do IO.println s!"{g.entry}\t{m}\t{judge g m}"

end F0.V11.LinkGate
