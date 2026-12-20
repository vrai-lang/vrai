import SemValue

/-!
# Reading the selected model (#531)

The declarations the semantics needs, read directly from the entry unit of the graph: atom
domains bound by the model, variant constructors, constants with their values, the state
struct and its impl, top-level functions, and the model's init, next, assumption, invariant
and deadlock entries. A shape this slice does not read is a gap, never a fault.
-/

namespace SourceSem
open Surface

structure Frame where
  unit : String
  domains : List (String × List String)
  variants : List (String × List String)
  /-- Top-level `const` items in declaration order, with the value the item or model gives. -/
  consts : List (ConstantId × Expr)
  state : StructItem
  methods : List FnItem
  functions : List FnItem
  init : FnItem
  next : FnItem
  assumptions : List (AssumptionId × FnItem)
  requests : List (RequestId × FnItem)
  policy : Policy

def bare : Expr → Option Ident
  | .mk (.path ⟨[x], _⟩) _ => some x
  | _ => none

def pair : Expr → Option (Ident × Ident)
  | .mk (.path ⟨[o, m], _⟩) _ => some (o, m)
  | _ => none

def exprSpan : Expr → Span
  | .mk _ s => s

def entryItems (g : Graph) : Res (String × List Item) :=
  match g.files with
  | [f] => .ok (f.path, f.ast.items)
  | _ => .gap (.frame "one entry unit, no imports")

def selectModel (m : String) (items : List Item) : Res ModelItem :=
  match items.filterMap (fun | .model x => if x.name.text = m then some x else none | _ => none) with
  | [x] => if x.base.isNone then .ok x else .gap (.frame "model base")
  | _ => .gap (.name m)

def opt {α} (why : String) : Option α → Res α
  | some a => .ok a
  | none => .gap (.frame why)

/-- Entries the model sets with `key = value`, first occurrence. -/
def setting (es : List ModelEntry) (key : String) : Option (Expr × Span) :=
  es.findSome? fun | .set k v s => if k.text = key then some (v, s) else none | _ => none

def readList : Expr → Res (List Expr)
  | .mk (.seq xs) _ => .ok xs
  | .mk (.set xs) _ => .ok xs
  | e => .gap (.construct "list" (exprSpan e))

def mapM' {α β} (f : α → Res β) : List α → Res (List β)
  | [] => .ok []
  | a :: as => do let b ← f a; let bs ← mapM' f as; pure (b :: bs)

def indexed {α} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, a :: as => (i, a) :: indexed (i + 1) as

def readFrame (g : Graph) (m : String) : Res Frame := do
  let (unit, items) ← entryItems g
  let model ← selectModel m items
  let es := model.entries
  let site := fun (s : Span) => (⟨unit, s⟩ : Site)
  let domains := es.filterMap fun
    | .atoms t xs _ => some (t.text, xs.map (·.text)) | _ => none
  let variants := items.filterMap fun
    | .type ⟨n, [], .variant cs, _⟩ => some (n.text, cs.map (·.name.text)) | _ => none
  let bindings := es.filterMap fun
    | .const n v s => some (n.text, v, s) | _ => none
  let consts ← mapM' (fun (c : ConstItem) =>
      match c.value, bindings.find? (·.1 = c.name.text) with
      | some v, _ => .ok (⟨c.name.text, site c.span, none⟩, v)
      | none, some (_, v, s) => .ok (⟨c.name.text, site c.span, some (site s)⟩, v)
      | none, none => .gap (.name c.name.text))
    (items.filterMap fun | .const c => some c | _ => none)
  let (initE, _) ← opt "init" (setting es "init")
  let (nextE, _) ← opt "next" (setting es "next")
  let (io, im) ← opt "init path" (pair initE)
  let (no, nm) ← opt "next path" (pair nextE)
  if io.text ≠ no.text then .gap (.frame "init and next owners") else
  let state ← opt "state struct" (items.findSome? fun
    | .struct s => if s.name.text = io.text ∧ s.typeParams = [] then some s else none
    | _ => none)
  let methods := items.foldr (fun it acc => match it with
    | .impl i => if i.ty.text = io.text ∧ i.traitPath.isNone ∧ i.typeParams = [] then i.items ++ acc else acc
    | _ => acc) []
  let functions := items.filterMap fun | .fn f => some f | _ => none
  let method := fun (n : String) => opt ("method " ++ n) (methods.find? (·.name.text = n))
  let init ← method im.text
  let next ← method nm.text
  let assumptions ← match setting es "assumptions" with
    | none => pure []
    | some (v, _) => do
      let xs ← readList v
      mapM' (fun (i, e) => do
          let f ← opt "assumption name" (bare e)
          let fn ← opt ("function " ++ f.text) (functions.find? (·.name.text = f.text))
          pure (⟨i, f.text, site (exprSpan e)⟩, fn))
        (indexed 0 xs)
  let requests ← match setting es "invariants" with
    | none => pure []
    | some (v, _) => do
      let xs ← readList v
      mapM' (fun (i, e) => do
          let (o, mem) ← opt "invariant path" (pair e)
          if o.text ≠ io.text then .gap (.frame "invariant owner") else
          let fn ← method mem.text
          pure (⟨i, o.text, mem.text, site (exprSpan e)⟩, fn))
        (indexed 0 xs)
  let policy ← match setting es "deadlock" with
    | none => pure ⟨true, none⟩
    | some (.mk (.bool b) _, s) => pure ⟨b, some (site s)⟩
    | some (e, _) => .gap (.construct "deadlock" (exprSpan e))
  pure { unit, domains, variants, consts, state, methods, functions, init, next,
         assumptions, requests, policy }

end SourceSem
