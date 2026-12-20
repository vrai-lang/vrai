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

/-- An effect interface bound by the model (`type I = H;`) to a handler struct, with the
handler's implementation of the interface. -/
structure EffectBinding where
  iface : TraitItem
  struct : StructItem
  ops : List FnItem

structure Frame where
  unit : String
  domains : List (String × List String)
  variants : List (String × List String)
  /-- Variant declarations with their constructors' payloads. -/
  ctors : List (String × List CtorDecl)
  /-- Type aliases `type R = T;`, by name. Only range targets are read. -/
  aliases : List (String × TypeExpr)
  /-- Top-level `const` items in declaration order, with the entry position and value of
  the model binding. -/
  consts : List (String × Nat × Expr)
  /-- The declared type of every top-level `const`. -/
  constTys : List (String × TypeExpr)
  state : StructItem
  methods : List FnItem
  functions : List FnItem
  init : FnItem
  next : FnItem
  /-- Assumption occurrences, repeats kept. -/
  assumptions : List (Scope.RequestOcc × FnItem)
  /-- Invariant occurrences, duplicates kept. -/
  requests : List (Scope.RequestOcc × FnItem)
  deadlock : Scope.DeadlockPolicy
  /-- The effect interfaces the model binds, by interface name (effects pilot). -/
  bound : List (String × EffectBinding) := []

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

/-- Entries the model sets with `key = value`, first occurrence, with its entry position. -/
def settingAt (es : List ModelEntry) (key : String) : Option (Nat × Expr × Span) :=
  (indexed 0 es).findSome? fun | (j, .set k v s) => if k.text = key then some (j, v, s) else none | _ => none

def setting (es : List ModelEntry) (key : String) : Option (Expr × Span) :=
  (settingAt es key).map (·.2)

def keys : List String := ["init", "next", "assumptions", "invariants", "deadlock"]

/-- Every model entry is one this slice reads: atom domains, `const` bindings, and each of
the keys above at most once. Anything else is a gap, never silently dropped. -/
def entriesRead (es : List ModelEntry) : Res Unit :=
  let sets := es.filterMap fun | .set k _ _ => some k.text | _ => none
  match es.find? (fun
      | .atoms .. | .const .. => false
      | .set k _ _ => k.text ∉ keys
      | e@(.type ..) => e.handler?.isNone
      | _ => true) with
  | some _ => .gap (.frame "model entry")
  | none => if sets.eraseDups.length = sets.length then .ok () else .gap (.frame "repeated key")

/-- Every item is one this slice reads. -/
def itemsRead (items : List Item) : Res Unit :=
  match items.find? (fun
      | .const _ | .type _ | .struct _ | .impl _ | .fn _ | .model _ => false
      | .trait t => t.keyword != .effect
      | _ => true) with
  | some _ => .gap (.frame "declaration")
  | none => .ok ()

def isNat (t : TypeExpr) : Bool :=
  match t with
  | .mk (.path ⟨[x], _⟩ []) _ => x.text = "Nat"
  | _ => false

/-- The expressions directly inside an expression, one arm per expression constructor and
no default, so a new constructor cannot be skipped silently. -/
def stmtExprs : Stmt → List Expr
  | .let_ _ _ e _ | .require e _ | .requireLet _ e _ => [e]

def blockExprs : Block → List Expr
  | .mk ss t _ => ss.flatMap stmtExprs ++ [t]

def binderExprs : Binder → List Expr
  | .mk _ (.in_ e) _ => [e]
  | .mk _ (.type _) _ => []

def children : ExprKind → List Expr
  | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ | .path _
  | .genericPath _ _ _ | .selfValue | .hole => []
  | .tuple xs | .set xs | .seq xs => xs
  | .setOf v bs f | .seqOf v bs f => v :: bs.flatMap binderExprs ++ f.toList
  | .map es => es.flatMap fun (a, b) => [a, b]
  | .mapOf k v bs => k :: v :: bs.flatMap binderExprs
  | .struct _ _ fs base => fs.filterMap (·.2) ++ base.toList
  | .call c args => c :: args.map fun | .mk _ v => v
  | .method r _ args => r :: args.map fun | .mk _ v => v
  | .field b _ | .component b _ _ | .unary _ b | .try_ b => [b]
  | .index a b | .binary _ a b | .range a b _ => [a, b]
  | .if_ c t o => c :: blockExprs t ++ o.toList
  | .match_ e arms => e :: arms.map fun | .mk _ b _ => b
  | .guardedMatch e arms => e :: arms.flatMap fun | (.mk _ b _, g) => b :: g.toList
  | .block b | .within _ b => blockExprs b
  | .quant _ bs b => bs.flatMap binderExprs ++ blockExprs b
  | .any bs (.arms as) => bs.flatMap binderExprs ++ as
  | .any bs (.block b) => bs.flatMap binderExprs ++ blockExprs b
  | .random _ e b => e :: blockExprs b
  | .closure _ b | .lambda _ _ _ b => [b]

/-- What is wrong with a record literal, if anything: it must name the state struct, write
no field twice, name only declared fields, and write every field unless it spreads a base. -/
def recordIssue (st : StructItem) (p : Path) (fs : List (Ident × Option Expr)) (base : Option Expr) :
    Option String :=
  let names := fs.map (·.1.text)
  let declared := st.fields.map (·.name.text)
  let named := match p.segments with
    | [x] => x.text == "Self" || x.text == st.name.text
    | _ => false
  if !named then some "record type"
  else if names.eraseDups.length ≠ names.length then some "field given twice"
  else if names.any (· ∉ declared) then some "unknown field"
  else if base.isNone ∧ declared.any (· ∉ names) then some "missing field"
  else none

/-- The first ill-formed record literal anywhere in an expression. The Rust checker rejects
the whole file for one, reached or not. -/
def recordGap (st : StructItem) : Nat → Expr → Option Gap
  | 0, _ => some .fuel
  | n + 1, .mk k s =>
    let here := match k with
      | .struct p _ fs base => (recordIssue st p fs base).map (Gap.construct · s)
      | _ => none
    here.orElse fun _ => (children k).findSome? (recordGap st n)

def readFrame (g : Graph) (m : String) : Res Frame := do
  let (unit, items) ← entryItems g
  itemsRead items
  let model ← selectModel m items
  let es := model.entries
  entriesRead es
  let positioned := indexed 0 es
  let domains := es.filterMap fun
    | .atoms t xs _ => some (t.text, xs.map (·.text)) | _ => none
  let variants := items.filterMap fun
    | .type ⟨n, [], .variant cs, _⟩ => some (n.text, cs.map (·.name.text)) | _ => none
  let ctors := items.filterMap fun
    | .type ⟨n, [], .variant cs, _⟩ => some (n.text, cs) | _ => none
  let aliases := items.filterMap fun
    | .type ⟨n, [], .alias t, _⟩ => some (n.text, t) | _ => none
  let bindings := positioned.filterMap fun
    | (i, .const n v _) => some (n.text, i, v) | _ => none
  let consts ← mapM' (fun (c : ConstItem) =>
      match c.value, bindings.find? (·.1 = c.name.text), isNat c.ty with
      | _, _, true => .gap (.construct "Nat constant" c.span)
      | none, some (_, i, v), false => .ok (c.name.text, i, v)
      | some _, _, false => .gap (.construct "constant value on the declaration" c.span)
      | none, none, false => .gap (.name c.name.text))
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
  let structs := items.filterMap fun | .struct s => some s | _ => none
  -- Each implementation's record literals name its own struct; everything else, the state's.
  let bodies := items.flatMap fun
    | .impl i =>
      let own := (structs.find? (·.name.text = i.ty.text)).getD state
      i.items.map fun f => (own, Expr.mk (.block f.body) f.span)
    | .fn f => [(state, Expr.mk (.block f.body) f.span)]
    | _ => []
  match (bodies ++ bindings.map (state, ·.2.2)).findSome? (fun (st, e) => recordGap st 256 e) with
  | some g => .gap g
  | none => pure ()
  let bound ← mapM' (fun (i, h) => do
      let iface ← opt ("effect " ++ i.text) (items.findSome? fun
        | .trait t => if t.keyword == .effect ∧ t.name.text = i.text ∧ t.typeParams = [] then some t else none
        | _ => none)
      let st ← opt ("handler " ++ h.text) (structs.find? fun s => s.name.text = h.text ∧ s.typeParams = [])
      let ops ← opt ("implementation of " ++ i.text) (items.findSome? fun
        | .impl im =>
          if im.ty.text = h.text ∧ im.typeParams = [] ∧ im.traitPath.map (·.segments.map (·.text)) = some [i.text]
          then some im.items else none
        | _ => none)
      pure (i.text, (⟨iface, st, ops⟩ : EffectBinding)))
    (es.filterMap ModelEntry.handler?)
  match (methods ++ functions).find? (fun f => isNat f.ret ∨ f.params.any fun | .mk _ t _ => isNat t) with
  | some f => .gap (.construct "Nat parameter or result" f.span)
  | none => pure ()
  let method := fun (n : String) => opt ("method " ++ n) (methods.find? (·.name.text = n))
  let init ← method im.text
  let next ← method nm.text
  let assumptions ← match settingAt es "assumptions" with
    | none => pure []
    | some (j, v, _) => do
      let xs ← readList v
      mapM' (fun (i, e) => do
          let f ← opt "assumption name" (bare e)
          let fn ← opt ("function " ++ f.text) (functions.find? (·.name.text = f.text))
          pure (⟨.assumptions, j, i, e⟩, fn))
        (indexed 0 xs)
  let requests ← match settingAt es "invariants" with
    | none => pure []
    | some (j, v, _) => do
      let xs ← readList v
      mapM' (fun (i, e) => do
          let (o, mem) ← opt "invariant path" (pair e)
          if o.text ≠ io.text then .gap (.frame "invariant owner") else
          let fn ← method mem.text
          pure (⟨.invariants, j, i, e⟩, fn))
        (indexed 0 xs)
  let deadlock ← match settingAt es "deadlock" with
    | none => pure .absent
    | some (j, .mk (.bool b) vs, _) => pure (.explicit j b vs)
    | some (_, e, _) => .gap (.construct "deadlock" (exprSpan e))
  let constTys := items.filterMap fun | .const c => some (c.name.text, c.ty) | _ => none
  pure { unit, domains, variants, ctors, aliases, consts, constTys, state, methods, functions, init, next,
         assumptions, requests, deadlock, bound }

end SourceSem
