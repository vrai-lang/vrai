import SemSystem
import SpockIR.Eval

/- Cross-check the two declarations before touching the captured rows.
   This experiment admits direct handlers and full tables of handlers
   with bounded integer keys. Handler fields are bounded integers. -/
namespace SourceSem.Chunks.Rust

structure Bounds where
  lo : Int
  hi : Int
  deriving DecidableEq

structure Handler where
  iface : String
  id : Nat
  name : String
  fields : List (String × Bounds)
  deriving DecidableEq

inductive Slot where
  | direct (handler : Handler)
  | keyed (keys : Bounds) (handler : Handler)
  deriving DecidableEq

structure Layout where
  id : Nat
  name : String
  fields : List (String × Slot)
  deriving DecidableEq

private def bounds (ir : SpockIR.Ctx) (t : SpockIR.TyId) (lo hi : Int) :
    Option Bounds := do
  let .range a b ← ir.prog.tys[t]? | none
  let .int x ← ir.consts[a]? | none
  let .int y ← ir.consts[b]? | none
  guard (x == lo && y == hi && lo ≤ hi && inRange lo && inRange hi)
  return ⟨lo, hi⟩

private def fields (ir : SpockIR.Ctx) (d : Nat) (st : Surface.StructItem)
    (read : Surface.TypeExpr → SpockIR.TyId → Option α) :
    Option (List (String × α)) := do
  let decl ← ir.prog.types[d]?
  let .struct fs := decl.kind | none
  let names := st.fields.map (·.name.text)
  guard (decl.name == st.name.text && !fs.isEmpty && decide names.Nodup &&
    fs.map (·.name) == names)
  (st.fields.zip fs).mapM fun (src, f) => do
    return (f.name, ← read src.ty f.ty)

private def handler (ctx : Ctx) (ir : SpockIR.Ctx) (iface : String)
    (t : SpockIR.TyId) : Option Handler := do
  let binding ← Ident.lookup iface ctx.frame.bound
  let .defn d ← ir.prog.tys[t]? | none
  guard (binding.iface.name.text == iface && d != ir.prog.state)
  let fs ← fields ir d binding.struct fun ty i => do
    let .range a b ← ofType ctx ty | none
    bounds ir i a b
  return ⟨iface, d, binding.struct.name.text, fs⟩

def layout (g : Surface.Graph) (m : String) (p : SpockIR.Program) : Option Layout := do
  let .ready ctx _ := load g m | none
  let .ok ir := SpockIR.Ctx.load p | none
  let state := ctx.frame.state
  guard (p.model.name == m && decide (p.types.toList.map (·.name)).Nodup &&
    decide (ctx.frame.bound.map Prod.fst).Nodup)
  let init ← p.actions[p.model.init]?
  let next ← p.actions[p.model.next]?
  guard (init.name == state.name.text ++ "::" ++ ctx.frame.init.name.text &&
    next.name == state.name.text ++ "::" ++ ctx.frame.next.name.text)
  let fs ← fields ir p.state state fun ty i => do
    match ← ofType ctx ty with
    | .handler iface => return Slot.direct (← handler ctx ir iface i)
    | .map (.range a b) (.handler iface) =>
      let .map k v ← p.tys[i]? | none
      return Slot.keyed (← bounds ir k a b) (← handler ctx ir iface v)
    | _ => none
  return ⟨p.state, state.name.text, fs⟩

end SourceSem.Chunks.Rust
