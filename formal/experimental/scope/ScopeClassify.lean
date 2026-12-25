import ScopeFirst
import ScopeInventory

/-!
# The finite safety scope classifier

Source only. The classifier reads the parsed graph, the selected model name and the
command line options. It imports no resolver, translator, evidence, search, certificate
or verdict, and no constructor of `Refusal` mentions one.

The input is flattened into sites in source order. Each site has a local test that admits
it or returns one refusal. Ranks follow the refusal catalog of the scope document
(families X1 to X12). `Scope.classify` then gives disjointness of admission and refusal,
and a unique first refusal for every input that is not admitted.

A site fails at most one test. Where one site breaks rules of two families, its test
reports the one its definition checks first; ranking applies across sites.
-/

namespace Scope
open Surface

/-- One constructor per source rule family, each with its source evidence. -/
inductive Refusal where
  | units (reason : String) (span : Span)
  | frame (entry : Nat) (key : String) (span : Span)
  | order (index : Nat) (span : Span) (expected actual : String)
  | request (entry index : Nat) (key : String) (span : Span)
  | strengthening (entry : Nat) (span : Span)
  | setting (name : String)
  | declaration (key : String) (span : Span)
  | recursion (key : String) (span : Span)
  | forwardCall (caller callee : String) (span : Span)
  | expression (rule : String) (span : Span)
  | constValue (key rule : String) (span : Span)
  | literal (span : Span)
  | bounds (key : String) (span : Span)
  | depth (span : Span)
  | generic (key : String) (span : Span)
  deriving Repr, BEq

/-- Catalog order. -/
def Refusal.rank : Refusal → Nat
  | .units .. => 0 | .frame .. => 1 | .order .. => 2 | .request .. => 3
  | .strengthening .. => 4 | .setting .. => 5 | .declaration .. => 6 | .recursion .. => 7
  | .forwardCall .. => 8 | .expression .. => 9 | .constValue .. => 10 | .literal .. => 11
  | .bounds .. => 12 | .depth .. => 13 | .generic .. => 14

theorem Refusal.rank_lt (r : Refusal) : r.rank < 15 := by cases r <;> simp [Refusal.rank]

/-- The frozen source limits. The depth value is fixed by measurement (scope section 3). -/
structure Limits where
  depth : Nat

/-- The certification request as the command line writes it, option name without dashes. -/
structure Invocation where
  model : String
  options : List (String × String)

/-- The kind of a value, as far as declared source types tell it. Only `-` consults it:
a subtraction is admitted when both operands are integers. -/
inductive Kind where
  | int
  | set
  | map (v : Kind)
  | seq (v : Kind)
  | other
  | unknown
  deriving Repr, DecidableEq

def Kind.join (a b : Kind) : Kind := if a = b then a else .unknown

/-- The kind of a declared type. `ints` names the literal range aliases; `known` names atom
carriers, variants and records. -/
def typeKind (known ints : List String) : Nat → TypeExpr → Kind
  | 0, _ => .unknown
  | k + 1, .mk t _ =>
    match t with
    | .range .. => .int
    | .path ⟨[x], _⟩ [] =>
      if x.text = "Int" ∨ x.text = "Nat" ∨ x.text ∈ ints then .int
      else if x.text = "Bool" ∨ x.text ∈ known then .other
      else .unknown
    | .path ⟨[x], _⟩ [e] =>
      if x.text = "Set" then .set
      else if x.text = "Seq" then .seq (typeKind known ints k e)
      else .unknown
    | .path ⟨[x], _⟩ [_, v] => if x.text = "Map" then .map (typeKind known ints k v) else .unknown
    | _ => .unknown

/-- Source lookups the tests consult. -/
structure Decls where
  state : String
  helpers : List String
  preds : List String
  closed : List String
  ctors : List String
  generic : Option String
  genericFns : List String
  reach : List (String × List String)
  depth : Nat := 0
  known : List String := []
  ints : List String := []
  /-- Declared kinds of state fields, top-level constants and state impl results. -/
  fields : List (String × Kind) := []
  consts : List (String × Kind) := []
  returns : List (String × Kind) := []

def lookupKind (xs : List (String × Kind)) (x : String) : Option Kind :=
  (xs.find? (·.1 = x)).map (·.2)

/-- The kind of an expression, from declared types and the local environment. -/
def kindOf (d : Decls) (env : List (String × Kind)) : Nat → Expr → Kind
  | 0, _ => .unknown
  | k + 1, .mk e _ =>
    let go := kindOf d env k
    let tail : Block → Kind := fun | .mk _ t _ => go t
    match e with
    | .int _ => .int
    | .bool _ | .quant .. | .struct .. | .selfValue => .other
    | .set _ => .set
    | .seq (x :: _) => .seq (go x)
    | .unary .neg a => if go a = .int then .int else .unknown
    | .unary .not _ => .other
    | .binary op a b =>
      match op with
      | .add | .mul | .div | .rem => if go a = .int ∧ go b = .int then .int else .unknown
      | .sub =>
        if go a = .int ∧ go b = .int then .int
        else if go a = .set ∨ go b = .set then .set
        else .unknown
      | .union => if go a = .set ∧ go b = .set then .set else .unknown
      | .intersect => .set
      | .implies | .or | .and | .eq | .ne | .lt | .le | .gt | .ge | .in_ => .other
      | _ => .unknown
    | .path ⟨[x], _⟩ =>
      match lookupKind env x.text, lookupKind d.consts x.text with
      | some v, _ => v
      | none, some v => v
      | none, none => if x.text ∈ d.ctors then .other else .unknown
    | .field (.mk .selfValue _) f => (lookupKind d.fields f.text).getD .unknown
    | .method r m args =>
      if m.text = "len" ∧ args = [] then .int
      else if m.text = "update" then go r
      else match r with
        | .mk .selfValue _ => (lookupKind d.returns m.text).getD .unknown
        | _ => .unknown
    | .call (.mk (.path ⟨[o, h], _⟩) _) _ =>
      if o.text = d.state then (lookupKind d.returns h.text).getD .unknown else .unknown
    -- The generic helper's one function returns its parameter type.
    | .call (.mk (.genericPath ⟨[g], _⟩ [t] (some _)) _) _ =>
      if some g.text = d.generic then typeKind d.known d.ints d.depth t else .unknown
    | .index t _ =>
      match go t with
      | .map v | .seq v => v
      | _ => .unknown
    | .if_ _ t (some o) => (tail t).join (go o)
    | .block b => tail b
    | .mapOf _ v _ => .map (go v)
    | _ => .unknown

/-- The kind of each name a body binds: parameters, `let` bindings and binders. A name
bound twice with different kinds is of unknown kind. -/
def bindKind (env : List (String × Kind)) (x : String) (v : Kind) : List (String × Kind) :=
  match lookupKind env x with
  | some w => (x, w.join v) :: env.filter (·.1 ≠ x)
  | none => (x, v) :: env

def domainKind (d : Decls) (env : List (String × Kind)) : Domain → Kind
  | .type t => typeKind d.known d.ints d.depth t
  | .in_ (.mk (.set (x :: _)) _) => kindOf d env d.depth x
  | .in_ (.mk (.range ..) _) => .int
  | .in_ _ => .unknown

def envOf (d : Decls) (f : FnItem) : List (String × Kind) :=
  let params := f.params.foldl (fun env (Param.mk x t _) => bindKind env x.text (typeKind d.known d.ints d.depth t)) []
  (preorder d.depth (.block f.body)).foldl (fun env v =>
    match v with
    | .node (.stmt (.let_ (.mk (.path ⟨[x], _⟩) _) ty e _)) =>
      bindKind env x.text (match ty with
        | some t => typeKind d.known d.ints d.depth t
        | none => kindOf d env d.depth e)
    | .node (.binder (.mk (.mk (.path ⟨[x], _⟩) _) dom _)) => bindKind env x.text (domainKind d env dom)
    | _ => env) params

inductive Body where
  | helper (index : Nat) (name : String)
  | closedFn (name : String)
  | genericFn (name : String) (params : List String)
  | constValue (key : String)
  | typeOf (key : String)

structure Ctx where
  decls : Decls
  body : Body
  env : List (String × Kind) := []

/-- How a certification runs. `proofOnly` is `--experimental-certify`: the Lean-only
search, no engine. `engineLinked` is `--experimental-certified-run
--experimental-require-certification`: the engine's own explicit search, its result then
checked. A receipt records which one ran. -/
inductive Mode where
  | proofOnly
  | engineLinked
  deriving Repr, DecidableEq

inductive Site where
  | files (count : Nat) (entryFirst : Bool)
  | useItem (span : Span)
  | selection (name : String) (count : Nat)
  | base (b : Option Ident) (span : Span)
  | entry (pos : Nat) (e : ModelEntry) (phase : Option Nat)
  | finish (pos : Nat) (phase : Option Nat) (span : Span)
  | element (o : RequestOcc) (d : Decls)
  | requested (pos : Nat) (any : Bool) (span : Span)
  | option (model : String) (mode : Option Mode) (name value : String)
  | optIn (mode : Option Mode)
  | item (it : Item) (d : Decls) (phase : Nat)
  | member (f : FnItem) (generic : Bool)
  | combination (name : String) (mixed : Bool) (span : Span)
  | node (ctx : Ctx) (n : Node)
  | cut (span : Span)

/-! ## Model entries -/

inductive EntryClass where
  | ordered (c : Nat)
  | request (key : String)
  | strengthening
  | unknown (key : String)
  | declaration (key : String)

def requestKeys : List String :=
  ["constraints", "properties", "fairness", "step_properties", "step_constraints",
   "terminal", "symmetry", "changes", "view", "rankings", "environment", "inputs",
   "contracts", "hidden", "expect", "log", "refines"]

def setClass (k : Ident) (v : Expr) : EntryClass :=
  if k.text = "init" then .ordered 2
  else if k.text = "next" then .ordered 3
  else if k.text = "assumptions" then .ordered 4
  else if k.text = "invariants" then .ordered 5
  else if k.text = "deadlock" then .ordered 6
  else if k.text = "inductive" then
    match v with
    | .mk (.seq []) _ => .request k.text
    | _ => .strengthening
  else if k.text ∈ requestKeys then .request k.text
  else .unknown k.text

def entryClass : ModelEntry → EntryClass
  | .atoms .. => .ordered 0
  | .const .. => .ordered 1
  | .set k v _ => setClass k v
  | .spec .. => .unknown "spec"
  | .refines .. => .request "refines"
  | .type .. => .declaration "type"

def _root_.Surface.ModelEntry.span' : ModelEntry → Span
  | .atoms _ _ s | .const _ _ s | .set _ _ s | .spec _ s | .refines _ s | .type _ _ _ s => s

def _root_.Surface.ModelEntry.key : ModelEntry → String
  | .atoms .. => "type" | .const .. => "const" | .set k _ _ => k.text | .spec .. => "spec"
  | .refines .. => "refines" | .type .. => "type"

/-- `type D = {a, b}; const ...; init; next; assumptions?; invariants?; deadlock?` with
deadlock only after invariants. -/
def allowed : Option Nat → Nat → Bool
  | none, c | some 0, c => c ≤ 2
  | some 1, c => c = 1 ∨ c = 2
  | some 2, c => c = 3
  | some 3, c => c = 4 ∨ c = 5
  | some 4, c => c = 5
  | some 5, c => c = 6
  | some _, _ => false

def expected : Option Nat → String
  | none | some 0 | some 1 => "init"
  | some 2 => "next"
  | some 3 | some 4 => "invariants"
  | some 5 => "deadlock"
  | some _ => "end"

def _root_.Surface.Expr.isRef : Expr → Bool
  | .mk (.path ⟨[_, _], _⟩) _ => true
  | _ => false

def distinct : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

/-- The written value fits its key. -/
def entryShape (pos : Nat) : ModelEntry → Option Refusal
  | .atoms d ls s =>
    if ls ≠ [] ∧ distinct (ls.map (·.text)) then none else some (.frame pos d.text s)
  | .set k v s =>
    if k.text = "init" ∨ k.text = "next" then
      if v.isRef then none else some (.frame pos k.text s)
    else if k.text = "deadlock" then
      match v with
      | .mk (.bool _) _ => none
      | _ => some (.frame pos k.text s)
    else none
  | _ => none

def entryTest (pos : Nat) (e : ModelEntry) (phase : Option Nat) : Option Refusal :=
  match entryClass e with
  | .ordered c =>
    if allowed phase c then entryShape pos e
    else some (.order pos e.span' (expected phase) e.key)
  | .request k => some (.request pos 0 k e.span')
  | .strengthening => some (.strengthening pos e.span')
  | .unknown k => some (.frame pos k e.span')
  | .declaration k => some (.declaration k e.span')

def nextPhase (phase : Option Nat) (e : ModelEntry) : Option Nat :=
  match entryClass e with
  | .ordered c => if allowed phase c then some c else phase
  | _ => phase

def entrySites : Option Nat → List (Nat × ModelEntry) → List Site × Option Nat
  | p, [] => ([], p)
  | p, (j, e) :: rest =>
    let (ss, q) := entrySites (nextPhase p e) rest
    (.entry j e p :: ss, q)

def finishTest (pos : Nat) (phase : Option Nat) (span : Span) : Option Refusal :=
  match phase with
  | some c => if c ≥ 3 then none else some (.order pos span (expected phase) "end")
  | none => some (.order pos span (expected phase) "end")

def elementTest (o : RequestOcc) (d : Decls) : Option Refusal :=
  match o.list, o.key with
  | .invariants, [s, p] => if s = d.state ∧ p ∈ d.preds then none
      else some (.request o.entry o.index "invariants" o.span)
  | .assumptions, [f] => if f ∈ d.closed then none
      else some (.request o.entry o.index "assumptions" o.span)
  | .invariants, _ => some (.request o.entry o.index "invariants" o.span)
  | .assumptions, _ => some (.request o.entry o.index "assumptions" o.span)

/-! ## Options -/

/-- The two flags that together select the strict engine-linked run. -/
def engineFlags : List String := ["experimental-certified-run", "experimental-require-certification"]

/-- The mode an invocation selects, if exactly one. The engine-linked run is admitted only
in its strict form, without the proof-only flag, and with no option repeated. -/
def modeOf (opts : List (String × String)) : Option Mode :=
  let names := opts.map (·.1)
  let proof := names.contains "experimental-certify"
  let run := names.contains "experimental-certified-run"
  let strict := names.contains "experimental-require-certification"
  if proof && !run && !strict then some .proofOnly
  else if !proof && run && strict && distinct names then some .engineLinked
  else none

/-- One option of the invocation, as the certify command parses it. The strategy is
`finite`, or `auto` (also written bare), which resolves to finite exactly when no
`--witness`, no `--family` and no strengthening list is given; all three are refused here,
the strengthening list at its entry. A `model` option must name the selected model.

In the engine-linked mode the collector parses the command with `check`, the run flag,
one file, `--model` and `--root` only, abbreviations off, and fixes every search setting
itself; any other option is an unsupported invocation there. So only the two flags, bare,
`model` naming the selection, and `root` are admitted, which leaves an explicit search with
no witness, family, replay or parametric request. -/
def optionTest (model : String) (mode : Option Mode) (name value : String) : Option Refusal :=
  match mode with
  | some .engineLinked =>
    if name ∈ engineFlags then if value = "" then none else some (.setting name)
    else if name = "model" then if value = model then none else some (.setting name)
    else if name = "root" then none
    else some (.setting name)
  | _ =>
  if name = "experimental-certify" then
    if value = "" ∨ value = "auto" ∨ value = "finite" then none else some (.setting name)
  else if name = "model" then
    if value = model then none else some (.setting name)
  else if name ∈ ["root", "json", "no-cache"] then none
  else if name = "max-distinct" then
    match value.toNat? with
    | some n => if 1 ≤ n ∧ n ≤ 1024 then none else some (.setting name)
    | none => some (.setting name)
  else some (.setting name)

/-! ## Declarations -/

def _root_.Surface.TypeExpr.isBool : TypeExpr → Bool
  | .mk (.path ⟨[b], _⟩ []) _ => b.text = "Bool"
  | _ => false

def _root_.Surface.FnItem.closed (f : FnItem) : Bool :=
  !f.isSpec && f.kind == .fn && f.selfParam.isNone && f.params.isEmpty && f.typeParams.isEmpty &&
    f.ret.isBool

def _root_.Surface.FnItem.pred (f : FnItem) : Bool :=
  !f.isSpec && f.kind == .fn && f.selfParam.isSome && f.params.isEmpty && f.ret.isBool

/-- The class of a declaration in the required order, or none for unordered items. -/
def itemTest (it : Item) (d : Decls) (phase : Nat) : Option Refusal :=
  let ordered (c : Nat) (key : String) (s : Span) : Option Refusal :=
    if c < phase then some (.declaration key s) else none
  -- The generic pair, the state struct and its impl appear at most once each.
  let single (c : Nat) (key : String) (s : Span) : Option Refusal :=
    if c ≤ phase then some (.declaration key s) else none
  match it with
  | .test _ | .use _ | .model _ => none
  | .const c => if c.value.isNone then none else some (.declaration c.name.text c.span)
  | .fn f => if f.closed then none else some (.declaration f.name.text f.span)
  | .type t =>
    if t.typeParams ≠ [] then some (.generic t.name.text t.span) else
    match t.def_ with
    | .atoms => ordered 0 t.name.text t.span
    | .variant _ => ordered 1 t.name.text t.span
    | .alias (.mk (.range ..) _) =>
      if t.typeParams = [] then ordered 0 t.name.text t.span
      else some (.generic t.name.text t.span)
    | .alias _ => some (.declaration t.name.text t.span)
  | .struct s =>
    if s.typeParams.length > 1 then some (.generic s.name.text s.span)
    else if s.derived ≠ [] then some (.declaration s.name.text s.span)
    else if s.typeParams.length = 1 then single 2 s.name.text s.span
    else if s.name.text = d.state ∧ s.derived = [] then single 4 s.name.text s.span
    else some (.declaration s.name.text s.span)
  | .impl i =>
    if i.traitPath.isSome ∨ !i.traitArgs.isEmpty then some (.declaration i.ty.text i.span)
    else if i.typeParams.length > 1 ∨ !i.bounds.isEmpty then some (.generic i.ty.text i.span)
    else if i.typeParams.length = 1 then
      if some i.ty.text = d.generic then
        if i.items.length = 1 then single 3 i.ty.text i.span else some (.generic i.ty.text i.span)
      else some (.generic i.ty.text i.span)
    else if i.ty.text = d.state then single 5 i.ty.text i.span
    else some (.declaration i.ty.text i.span)
  | .trait t => some (.declaration t.name.text t.span)
  | .spec s => some (.declaration s.name.text s.span)
  | .interface i => some (.declaration i.name.text i.span)

def itemClass : Item → Option Nat
  | .type t => match t.def_ with
    | .atoms => some 0
    | .variant _ => some 1
    | .alias _ => some 0
  | .struct s => if s.typeParams.length = 1 then some 2 else some 4
  | .impl i => if i.typeParams.length = 1 then some 3 else some 5
  | .model _ => some 6
  | _ => none

def itemSites (d : Decls) : Nat → List Item → List Site
  | _, [] => []
  | p, it :: rest => .item it d p :: itemSites d (max p ((itemClass it).getD 0)) rest

/-- Exactly one Boolean state, its implementation and a model. Each
    declaration is unique by shape, and the record needs no earlier type.
    Larger units, duplicate declarations and generic pairs keep their phases. -/
def independentRecord : List Item → Bool
  | [.struct s, .impl i, .model _] | [.struct s, .model _, .impl i]
  | [.impl i, .struct s, .model _] | [.impl i, .model _, .struct s]
  | [.model _, .impl i, .struct s] | [.model _, .struct s, .impl i] =>
    s.typeParams.isEmpty && s.derived.isEmpty && !s.fields.isEmpty && s.fields.all (·.ty.isBool) &&
      i.ty.text == s.name.text && i.typeParams.isEmpty && i.bounds.isEmpty &&
      i.traitPath.isNone && i.traitArgs.isEmpty && i.tyArgs.isEmpty
  | _ => false

/-- Preserve source order, including ties. Only the incoming phase changes.
    The ordinary item, member and body tests still apply. -/
def declarationSites (d : Decls) (items : List Item) : List Site :=
  if independentRecord items then items.map (.item · d 0) else itemSites d 0 items

def memberTest (f : FnItem) (generic : Bool) : Option Refusal :=
  if f.isSpec then some (.declaration f.name.text f.span)
  else if f.typeParams ≠ [] then some (.generic f.name.text f.span)
  else if generic && (f.selfParam.isSome || f.kind != .fn) then some (.generic f.name.text f.span)
  else none

/-! ## Expressions and types -/

def i64min : Int := -9223372036854775808
def i64max : Int := 9223372036854775807

def literalTest (n : Int) (s : Span) : Option Refusal :=
  if i64min ≤ n ∧ n ≤ i64max then none else some (.literal s)

def _root_.Surface.Expr.isLiteral : Expr → Bool
  | .mk (.int _) _ => true
  | .mk (.unary .neg (.mk (.int _) _)) _ => true
  | _ => false

def _root_.Surface.Pattern.isName : Pattern → Bool
  | .mk (.path ⟨[_], _⟩) _ => true
  | _ => false

def kindName : ExprKind → String
  | .bool _ => "bool" | .int _ => "int" | .floatLit _ => "float" | .charLit _ => "char"
  | .strLit _ => "string" | .bitVec _ => "bit vector" | .path _ => "path"
  | .genericPath .. => "generic path" | .selfValue => "self" | .hole => "hole"
  | .tuple _ => "tuple" | .set _ => "set" | .setOf .. => "set comprehension"
  | .map _ => "map literal" | .mapOf .. => "table" | .seq _ => "sequence"
  | .seqOf .. => "sequence comprehension" | .struct .. => "record" | .call .. => "call"
  | .method .. => "method" | .field .. => "field" | .component .. => "component"
  | .index .. => "index" | .unary .. => "unary" | .binary .. => "binary" | .range .. => "range"
  | .if_ .. => "if" | .match_ .. => "match" | .guardedMatch .. => "match" | .try_ _ => "try"
  | .block _ => "block" | .within .. => "within" | .quant .. => "quantifier" | .any .. => "any"
  | .random .. => "random" | .closure .. => "closure" | .lambda .. => "closure"

def indexOf (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => if x = y then some 0 else (indexOf x ys).map (· + 1)

def reachOf (d : Decls) (x : String) : List String :=
  ((d.reach.find? (·.1 = x)).map (·.2)).getD []

/-- A call from helper `i` to helper `h`: the same helper, or a later one, is out. -/
def callTest (body : Body) (d : Decls) (h : String) (s : Span) : Option Refusal :=
  match body, indexOf h d.helpers with
  | .helper i name, some j =>
    if j = i then some (.recursion name s)
    else if i < j then
      if name ∈ reachOf d h then some (.recursion name s) else some (.forwardCall name h s)
    else none
  | _, some _ => some (.expression "helper call" s)
  | _, none => some (.expression "call" s)

def bodyExprTest (body : Body) (d : Decls) (env : List (String × Kind)) (k : ExprKind) (s : Span) :
    Option Refusal :=
  match k with
  | .bool _ | .path _ | .selfValue | .set _ | .field .. | .index .. | .unary .. | .if_ ..
  | .block _ | .any .. => none
  | .int n => literalTest n s
  | .seq es =>
    -- Multi-element sequences of integers only, as `Seq<Int>` types are.
    if es.length ≥ 2 ∧ es.all (kindOf d env d.depth · = .int) then none
    else some (.expression "sequence" s)
  | .mapOf _ _ [_] => none
  | .struct _ [] _ _ => none
  | .struct p _ _ _ => some (.generic ((p.segments.map (·.text)).getD 0 "") s)
  | .range lo hi _ => if lo.isLiteral ∧ hi.isLiteral then none else some (.bounds "range" s)
  | .quant .all _ _ | .quant .exists_ _ _ => none
  | .binary op a b =>
    match op with
    | .union =>
      if kindOf d env d.depth a = .set ∧ kindOf d env d.depth b = .set then none
      else some (.expression "set or bit operator" s)
    | .intersect | .xor | .shl | .shr | .concat => some (.expression "set or bit operator" s)
    | .sub =>
      let ka := kindOf d env d.depth a
      let kb := kindOf d env d.depth b
      if ka = .int ∧ kb = .int then none
      else if ka = .set ∨ kb = .set then some (.expression "set difference" s)
      else some (.expression "subtraction operands" s)
    | _ => none
  | .method (.mk .selfValue _) h _ => callTest body d h.text s
  | .method _ m args =>
    if (m.text = "update" ∧ args.length = 2) ∨ (m.text = "len" ∧ args = []) then none
    else some (.expression ("method " ++ m.text) s)
  | .call (.mk (.path p) _) _ =>
    match p.segments.map (·.text) with
    | [o, h] =>
      if o = d.state then callTest body d h s
      else if some o = d.generic ∧ h ∈ d.genericFns then none
      else if h ∈ d.ctors then none
      else some (.expression "call" s)
    | [c] => if c ∈ d.ctors then none else some (.expression "call" s)
    | _ => some (.expression "call" s)
  | .call (.mk (.genericPath ..) _) _ => none
  | .genericPath p ts m =>
    let open_ := match body with
      | .genericFn _ ps => ts.any fun
          | .mk (.path ⟨[x], _⟩ []) _ => x.text ∈ ps
          | _ => false
      | _ => false
    -- Closed scalar specializations only.
    let scalar := ts.all fun t => typeKind d.known d.ints d.depth t = .int || t.isBool
    match p.segments.map (·.text), m with
    | [g], some f => if some g = d.generic ∧ f.text ∈ d.genericFns ∧ !open_ ∧ scalar then none
        else some (.generic g s)
    | _, _ => some (.generic "specialization" s)
  | k => some (.expression (kindName k) s)

/-- A constant value: literals, names of atoms and constants, arithmetic, Boolean
operations, literal sets of names and set union. Variant constructors, set difference and
every other operator are refused. -/
def constExprTest (key : String) (d : Decls) (k : ExprKind) (s : Span) : Option Refusal :=
  let name (x : Ident) : Option Refusal :=
    if x.text ∈ d.ctors then some (.constValue key "variant" s) else none
  match k with
  | .bool _ => none
  | .int n => literalTest n s
  | .path ⟨[x], _⟩ => name x
  | .unary _ _ => none
  | .binary op a b =>
    let ka := kindOf d [] d.depth a
    let kb := kindOf d [] d.depth b
    match op with
    | .add | .mul | .div | .rem | .and | .or => none
    | .sub =>
      if ka = .set ∨ kb = .set then some (.expression "set difference" s)
      else if ka = .int ∧ kb = .int then none
      else some (.constValue key "operator" s)
    | .union => if ka = .set ∧ kb = .set then none else some (.constValue key "operator" s)
    | _ => some (.constValue key "operator" s)
  | .set es =>
    if es.all fun | .mk (.path ⟨[x], _⟩) _ => x.text ∉ d.ctors | _ => false then none
    else some (.constValue key "set" s)
  | k => some (.constValue key (kindName k) s)

/-- Under a type, expressions are range endpoints. -/
def typeExprTest (key : String) (k : ExprKind) (s : Span) : Option Refusal :=
  match k with
  | .int n => literalTest n s
  | .unary .neg (.mk (.int _) _) => none
  | _ => some (.bounds key s)

/-- Sequences hold integers only. -/
def typeTest (ints : List String) (key : String) (k : TypeExprKind) (s : Span) : Option Refusal :=
  match k with
  | .path ⟨[x], _⟩ [e] =>
    if x.text = "Seq" ∧ typeKind [] ints 2 e ≠ .int then some (.declaration "Seq" s) else none
  | .path _ _ | .range .. => none
  | .tuple _ => some (.declaration key s)
  | .fnType .. | .anyTrait .. => some (.declaration key s)

/-- A binder ranges over a fixed domain: a type (an atom domain or a literal range), a
literal set, or a range with literal endpoints. A state collection is not fixed. -/
def fixedDomain : Domain → Bool
  | .type _ => true
  | .in_ (.mk (.set _) _) => true
  | .in_ (.mk (.range lo hi _) _) => lo.isLiteral && hi.isLiteral
  | .in_ _ => false

def nodeTest (c : Ctx) (n : Node) : Option Refusal :=
  match c.body, n with
  | .constValue key, .expr (.mk k s) => constExprTest key c.decls k s
  | .constValue key, n => some (.constValue key "form" n.span)
  | .typeOf key, .expr (.mk k s) => typeExprTest key k s
  | .typeOf key, .ty (.mk k s) => typeTest c.decls.ints key k s
  | .typeOf key, n => some (.declaration key n.span)
  | b, .expr (.mk k s) => bodyExprTest b c.decls c.env k s
  | _, .ty (.mk k s) => typeTest c.decls.ints "" k s
  | _, .block _ | _, .arg _ | _, .stmt (.require ..) => none
  | _, .stmt (.let_ p _ _ s) => if p.isName then none else some (.expression "pattern" s)
  | _, .stmt (.requireLet _ _ s) => some (.expression "require let" s)
  | _, .binder (.mk p d s) =>
    if !p.isName then some (.expression "pattern" s)
    else if fixedDomain d then none else some (.expression "binder domain" s)

def siteTest : Site → Option Refusal
  | .files n first => if n = 1 ∧ first then none else some (.units "files" default)
  | .useItem s => some (.units "use" s)
  | .selection name n => if n = 1 then none else some (.frame 0 name default)
  | .base b s => match b with
    | some _ => some (.frame 0 "base" s)
    | none => none
  | .entry j e p => entryTest j e p
  | .finish j p s => finishTest j p s
  | .element o d => elementTest o d
  | .requested j a s => if a then none else some (.request j 0 "invariants" s)
  | .option m k n v => optionTest m k n v
  | .optIn k => if k.isSome then none else some (.setting "experimental-certify")
  | .item it d p => itemTest it d p
  | .member f g => memberTest f g
  | .combination name mixed s => if mixed then some (.generic name s) else none
  | .node c n => nodeTest c n
  | .cut s => some (.depth s)

/-! ## Sites of one input -/

def visits (c : Ctx) (depth : Nat) (n : Node) : List Site :=
  (preorder depth n).map fun
    | .node n => .node c n
    | .cut s => .cut s

def modelsNamed (items : List Item) (name : String) : List ModelItem :=
  items.filterMap fun
    | .model m => if m.name.text = name then some m else none
    | _ => none

def stateImpl (items : List Item) (state : String) : List FnItem :=
  (items.findSome? fun
    | .impl i => if i.ty.text = state ∧ i.typeParams = [] ∧ i.traitPath.isNone then some i.items else none
    | _ => none).getD []

def genericStruct (items : List Item) : Option String :=
  items.findSome? fun
    | .struct s => if s.typeParams.length = 1 then some s.name.text else none
    | _ => none

def genericImpl (items : List Item) : List FnItem :=
  (items.findSome? fun
    | .impl i => if i.typeParams.length = 1 then some i.items else none
    | _ => none).getD []

def selfCallees (state : String) (helpers : List String) (depth : Nat) (f : FnItem) : List String :=
  (preorder depth (.block f.body)).filterMap fun
    | .node (.expr (.mk (.method (.mk .selfValue _) h _) _)) =>
      if h.text ∈ helpers then some h.text else none
    | .node (.expr (.mk (.call (.mk (.path ⟨[o, h], _⟩) _) _) _)) =>
      if o.text = state ∧ h.text ∈ helpers then some h.text else none
    | _ => none

def closure (edges : List (String × List String)) : Nat → List String → List String
  | 0, xs => xs
  | k + 1, xs =>
    let ys := xs ++ (xs.flatMap fun x => ((edges.find? (·.1 = x)).map (·.2)).getD [])
    closure edges k ys.eraseDups

def declsOf (depth : Nat) (items : List Item) (m : ModelItem) : Decls :=
  let state := (stateName m).getD ""
  let members := stateImpl items state
  let helpers := members.map (·.name.text)
  let edges := members.map fun f => (f.name.text, selfCallees state helpers depth f)
  let known := items.filterMap fun
    | .type t => some t.name.text
    | .struct st => some st.name.text
    | _ => none
  let ints := items.filterMap fun
    | .type ⟨n, [], .alias (.mk (.range ..) _), _⟩ => some n.text
    | _ => none
  { state, helpers
    preds := (members.filter FnItem.pred).map (·.name.text)
    closed := (items.filterMap fun | .fn f => if f.closed then some f.name.text else none | _ => none)
    ctors := items.flatMap fun
      | .type ⟨_, _, .variant cs, _⟩ => cs.map (·.name.text)
      | _ => []
    generic := genericStruct items
    genericFns := (genericImpl items).map (·.name.text)
    reach := helpers.map fun h =>
      (h, closure edges helpers.length (((edges.find? (·.1 = h)).map (·.2)).getD []))
    depth
    known := known
    ints := ints
    fields := (structFields items state).map fun fd => (fd.name.text, typeKind known ints depth fd.ty)
    consts := items.filterMap fun
      | .const c => some (c.name.text, typeKind known ints depth c.ty)
      | _ => none
    returns := members.map fun f => (f.name.text, typeKind known ints depth f.ret) }

def signature (f : FnItem) : List TypeExpr := f.params.map (fun (Param.mk _ t _) => t) ++ [f.ret]

/-- The sites of the bodies, signatures and declared types of one item. -/
def itemBodySites (lim : Limits) (d : Decls) : Item → List Site
  | .impl i =>
    (i.tyArgs.flatMap fun t => visits ⟨d, .typeOf i.ty.text, []⟩ lim.depth (.ty t)) ++
    if i.typeParams.length = 1 then
      i.items.flatMap fun f =>
        .member f true :: sigSites lim d f ++
          visits ⟨d, .genericFn f.name.text (i.typeParams.map (·.text)), envOf d f⟩ lim.depth (.block f.body)
    else
      (indexed 0 i.items).flatMap fun (j, f) =>
        .member f false :: sigSites lim d f ++
          visits ⟨d, .helper j f.name.text, envOf d f⟩ lim.depth (.block f.body)
  | .fn f => sigSites lim d f ++ visits ⟨d, .closedFn f.name.text, envOf d f⟩ lim.depth (.block f.body)
  | .struct st =>
    (st.fields.flatMap fun fd => visits ⟨d, .typeOf fd.name.text, []⟩ lim.depth (.ty fd.ty)) ++
      st.derived.flatMap fun f =>
        .member f false :: sigSites lim d f ++
          visits ⟨d, .closedFn f.name.text, envOf d f⟩ lim.depth (.block f.body)
  | .type ⟨_, _, .variant cs, _⟩ => cs.flatMap fun c =>
      match c.payload with
      | .none => []
      | .positional ts => ts.flatMap fun t => visits ⟨d, .typeOf c.name.text, []⟩ lim.depth (.ty t)
      | .named fs => fs.flatMap fun fd => visits ⟨d, .typeOf c.name.text, []⟩ lim.depth (.ty fd.ty)
  | .type ⟨n, _, .alias t, _⟩ => visits ⟨d, .typeOf n.text, []⟩ lim.depth (.ty t)
  | .const c => visits ⟨d, .typeOf c.name.text, []⟩ lim.depth (.ty c.ty) ++
      (c.value.map fun v => visits ⟨d, .constValue c.name.text, []⟩ lim.depth (.expr v)).getD []
  | _ => []
where
  sigSites (lim : Limits) (d : Decls) (f : FnItem) : List Site :=
    (signature f).flatMap fun t => visits ⟨d, .typeOf f.name.text, []⟩ lim.depth (.ty t)

/-- Every body, signature and declared type of the entry unit, whatever its item, so that
no source occurrence of an admitted item goes untested. `ScopeCoverage` proves it. -/
def bodySites (lim : Limits) (items : List Item) (m : ModelItem) (d : Decls) : List Site :=
  items.flatMap (itemBodySites lim d) ++
  (m.entries.flatMap fun
    | .const n v _ => visits ⟨d, .constValue n.text, []⟩ lim.depth (.expr v)
    | _ => [])

def modelSites (lim : Limits) (items : List Item) (m : ModelItem) : List Site :=
  let inv := inventory lim.depth items m
  let d := declsOf lim.depth items m
  let (entries, phase) := entrySites none (indexed 0 m.entries)
  let any := !inv.invariants.isEmpty || !inv.generated.isEmpty || inv.deadlock.enabled
  let mixed := d.generic.isSome && (!inv.bindings.isEmpty || !inv.assumptions.isEmpty)
  [.base m.base m.span] ++ entries ++ [.finish m.entries.length phase m.span] ++
    (inv.assumptions ++ inv.invariants).map (.element · d) ++
    [.requested m.entries.length any m.span] ++
    declarationSites d items ++
    [.combination (d.generic.getD "") mixed m.span] ++
    bodySites lim items m d

/-- Every site of one input, in catalog-independent source order. -/
def sites (lim : Limits) (g : Graph) (call : Invocation) : List Site :=
  let items := (g.files.head?.map (·.ast.items)).getD []
  let first := match g.files with
    | f :: _ => decide (f.path = g.entry)
    | [] => false
  let models := modelsNamed items call.model
  [.files g.files.length first] ++
    items.filterMap (fun | .use u => some (.useItem u.span) | _ => none) ++
    [.selection call.model models.length] ++
    call.options.map (fun (n, v) => .option call.model (modeOf call.options) n v) ++
    [.optIn (modeOf call.options)] ++
    (match models with
     | [m] => modelSites lim items m
     | _ => [])

def _root_.Surface.Item.span' : Item → Span
  | .test t => t.span | .use u => u.span | .const c => c.span | .type t => t.span
  | .struct s => s.span | .trait t => t.span | .impl i => i.span | .fn f => f.span
  | .spec s => s.span | .model m => m.span | .interface i => i.span

/-- Where a site sits in the source. Invocation sites come first; the checks that close a
model's entry list sit at its end. -/
def Site.pos : Site → Nat
  | .files .. | .selection .. | .option .. | .optIn _ => 0
  | .useItem s | .base _ s | .cut s => s.lo
  | .finish _ _ s | .requested _ _ s | .combination _ _ s => s.hi
  | .entry _ e _ => e.span'.lo
  | .element o _ => o.span.lo
  | .item it _ _ => it.span'.lo
  | .member f _ => f.span.lo
  | .node _ n => n.span.lo

/-- Insert a site before the first site at the same or a later position. -/
def insertSite (x : Site) : List Site → List Site
  | [] => [x]
  | y :: ys => if x.pos ≤ y.pos then x :: y :: ys else y :: insertSite x ys

/-- The catalog in source order. The sort is stable, so sites at one position keep their
traversal order, a node before its children. It is an insertion sort, structurally
recursive so that the kernel evaluates it; `ordered_eq_mergeSort` proves it equal to the
library's stable merge sort, which the kernel cannot unfold. -/
def ordered : List Site → List Site
  | [] => []
  | x :: xs => insertSite x (ordered xs)

theorem insertSite_split {x : Site} :
    ∀ {l₁ l₂ : List Site}, (∀ b ∈ l₁, ¬ x.pos ≤ b.pos) → (∀ c ∈ l₂, x.pos ≤ c.pos) →
      insertSite x (l₁ ++ l₂) = l₁ ++ x :: l₂
  | [], [], _, _ => rfl
  | [], c :: cs, _, h₂ => by simp [insertSite, h₂ c (List.mem_cons_self ..)]
  | b :: bs, _, h₁, h₂ => by
    have hb := h₁ b (List.mem_cons_self ..)
    simp only [List.cons_append, insertSite, hb, ite_false]
    rw [insertSite_split (fun b' m => h₁ b' (List.mem_cons_of_mem _ m)) h₂]

theorem ordered_eq_mergeSort (xs : List Site) :
    ordered xs = xs.mergeSort fun a b => a.pos ≤ b.pos := by
  have trans : ∀ a b c : Site, decide (a.pos ≤ b.pos) = true → decide (b.pos ≤ c.pos) = true →
      decide (a.pos ≤ c.pos) = true := by
    intro a b c h h'; simp only [decide_eq_true_eq] at *; omega
  have total : ∀ a b : Site, (decide (a.pos ≤ b.pos) || decide (b.pos ≤ a.pos)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  induction xs with
  | nil => simp [ordered]
  | cons a l ih =>
    obtain ⟨l₁, l₂, h₁, h₂, h₃⟩ := List.mergeSort_cons trans total a l
    have s := List.pairwise_mergeSort trans total (a :: l)
    rw [h₁, List.pairwise_append] at s
    have after : ∀ c ∈ l₂, a.pos ≤ c.pos := fun c m => by
      simpa using List.rel_of_pairwise_cons s.2.1 m
    have before : ∀ b ∈ l₁, ¬ a.pos ≤ b.pos := fun b m => by simpa using h₃ b m
    rw [ordered, ih, h₂, h₁, insertSite_split before after]

theorem mem_ordered {x : Site} {xs : List Site} : x ∈ ordered xs ↔ x ∈ xs := by
  rw [ordered_eq_mergeSort, List.mem_mergeSort]

def catalog (lim : Limits) (g : Graph) (call : Invocation) : Catalog Site Refusal where
  occs := ordered (sites lim g call)
  test := siteTest
  rank := Refusal.rank
  ranks := 15
  bounded := Refusal.rank_lt

/-- The fragment, as a source predicate. -/
def InScope (lim : Limits) (g : Graph) (call : Invocation) : Prop := Admitted (catalog lim g call)
def SourceWitnessed (lim : Limits) (g : Graph) (call : Invocation) (r : Refusal) : Prop :=
  Scope.Witnessed (catalog lim g call) r
def SourceFirst (lim : Limits) (g : Graph) (call : Invocation) (r : Refusal) : Prop :=
  Scope.FirstRefusal (catalog lim g call) r

inductive Outcome where
  | inScope (inv : Inventory)
  | refused (r : Refusal)

def classifyInput (lim : Limits) (g : Graph) (call : Invocation) : Outcome :=
  match first (catalog lim g call) with
  | some r => .refused r
  | none =>
    let items := (g.files.head?.map (·.ast.items)).getD []
    match modelsNamed items call.model with
    | [m] => .inScope (inventory lim.depth items m)
    | _ => .refused (.frame 0 call.model default)

theorem scope_classify (lim : Limits) (g : Graph) (call : Invocation) :
    (InScope lim g call ↔ ¬ ∃ r, SourceWitnessed lim g call r) ∧
    (InScope lim g call ∨ ∃ r, SourceFirst lim g call r ∧ ∀ r', SourceFirst lim g call r' → r' = r) :=
  Scope.classify (catalog lim g call)

theorem scope_disjoint {lim g call r} (h : InScope lim g call) : ¬ SourceFirst lim g call r :=
  fun f => Scope.disjoint _ h f

theorem classify_refused {lim g call r} : classifyInput lim g call = .refused r ↔ SourceFirst lim g call r := by
  constructor
  · intro h
    unfold classifyInput at h
    cases e : first (catalog lim g call) with
    | some r' =>
      rw [e] at h
      cases h
      exact first_sound _ e
    | none =>
      rw [e] at h
      simp only at h
      exfalso
      have adm := first_none _ e
      have sel := adm (.selection call.model
        (modelsNamed ((g.files.head?.map (·.ast.items)).getD []) call.model).length)
        (by simp [catalog, sites, mem_ordered])
      simp only [catalog, siteTest] at sel
      generalize modelsNamed ((g.files.head?.map (·.ast.items)).getD []) call.model = ms at h sel
      match ms with
      | [] => simp at sel
      | [_] => simp at h
      | _ :: _ :: _ => simp at sel
  · intro h
    unfold classifyInput
    rw [(first_iff _).mpr h]

theorem classify_inScope {lim g call} :
    (∃ inv, classifyInput lim g call = .inScope inv) ↔ InScope lim g call := by
  constructor
  · rintro ⟨inv, h⟩
    unfold classifyInput at h
    cases e : first (catalog lim g call) with
    | some r => simp [e] at h
    | none => exact first_none _ e
  · intro adm
    cases o : classifyInput lim g call with
    | inScope inv => exact ⟨inv, rfl⟩
    | refused r => exact (scope_disjoint adm (classify_refused.mp o)).elim

end Scope
