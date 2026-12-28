import V11Constrain

/-!
# Local handlers

A model with an effect says `type Counter = Cell;`. Its state holds instances of the effect in fields of
type `any Counter` or `Map<K, any Counter>`, and its actions run operations on them. `readC` has no
meaning for any of that. This file gives one, for the effects of one file and without type parameters.
Pinned plain traits with actions use the same substitution. A plain trait allows declared borrows
instead of field access and adds no operation marks to the F0014 commit check.

`normalize` first checks the source as written, and then puts the handler in the place of its effect. What
comes out is an ordinary graph, and `readC` reads it as it reads any other. The check comes first because
the substitution forgets what it needs: once `any Counter` is `Cell`, an action that looks into the
handler is as good as one that does not. The rules are those of the Rust front end, or stricter:

- actions, step predicates and functions they call cannot inspect an instance. A function outside that
  set may observe a handler field or ask whether an action is enabled. It cannot take the whole instance;
- an instance is used once on every path. What an operation returns replaces its receiver, and goes back to
  the field, and to the key, that the receiver came from;
- constructors run in the `init` of the model and nowhere else;
- after an operation nothing may disable the step. `V11HandleCommit` proves what that gives.

A spec of the same file may be refined. Neither the spec nor its state names a handler, and a map is a function of
the state like any other, so it reads ordinary fields alone.

What this file has no reading for is refused, with a reason. A refusal is no verdict.
-/

namespace F0.V11.Handle
open Surface

/-- Every element passes. The first that does not gives the reason. -/
def checkAll {α} (f : α → Check Unit) : List α → Check Unit
  | [] => .ok ()
  | x :: xs => match f x with
    | .ok _ => checkAll f xs
    | .error e => .error e

/-! ## Walking a tree

One function lists the parts of a node, and a rule looks at one node at a time. There is no default case, so
a new constructor cannot be passed over. -/

inductive Node where
  | type (t : TypeExpr)
  | expr (e : Expr)
  | pattern (p : Pattern)

def ofArg : Arg → Node
  | .mk _ e => .expr e

def ofBinder : Binder → List Node
  | .mk p (.in_ e) _ => [.pattern p, .expr e]
  | .mk p (.type t) _ => [.pattern p, .type t]

def ofStmt : Stmt → List Node
  | .let_ p t e _ => .pattern p :: t.toList.map .type ++ [.expr e]
  | .require e _ => [.expr e]
  | .requireLet p e _ => [.pattern p, .expr e]

def ofBlock : Block → List Node
  | .mk ss e _ => ss.flatMap ofStmt ++ [.expr e]

def ofArm : Arm → List Node
  | .mk p e _ => [.pattern p, .expr e]

def ofParam : Param → Node
  | .mk _ t _ => .type t

/-- What a node is made of. `self` in `self.f` and `self.f(..)` is no part: a rule sees the whole. -/
def parts : Node → List Node
  | .type (.mk k _) => match k with
    | .path _ ts | .anyTrait _ ts | .tuple ts => ts.map .type
    | .fnType ts t => ts.map .type ++ [.type t]
    | .range a b _ => [.expr a, .expr b]
  | .pattern (.mk k _) => match k with
    | .wild | .path _ | .int _ | .bitVec _ | .bool _ => []
    | .positional _ ps | .tuple ps | .or ps => ps.map .pattern
    | .named _ fs _ => fs.filterMap fun (_, p) => p.map .pattern
  | .expr (.mk k _) => match k with
    | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ | .path _ | .selfValue
    | .hole => []
    | .genericPath _ ts _ => ts.map .type
    | .tuple xs | .set xs | .seq xs => xs.map .expr
    | .setOf v bs f | .seqOf v bs f => .expr v :: bs.flatMap ofBinder ++ f.toList.map .expr
    | .map xs => xs.flatMap fun (a, b) => [.expr a, .expr b]
    | .mapOf a b bs => .expr a :: .expr b :: bs.flatMap ofBinder
    | .struct _ ts fs base => ts.map .type ++ fs.filterMap (fun (_, e) => e.map .expr) ++
        base.toList.map .expr
    | .call f xs => .expr f :: xs.map ofArg
    | .method (.mk .selfValue _) _ xs => xs.map ofArg
    | .method r _ xs => .expr r :: xs.map ofArg
    | .field (.mk .selfValue _) _ => []
    | .field e _ | .component e _ _ | .unary _ e | .try_ e => [.expr e]
    | .index a b | .binary _ a b | .range a b _ => [.expr a, .expr b]
    | .if_ c t e => .expr c :: ofBlock t ++ e.toList.map .expr
    | .match_ e as => .expr e :: as.flatMap ofArm
    | .guardedMatch e as => .expr e :: as.flatMap fun (a, g) => ofArm a ++ g.toList.map .expr
    | .block b | .within _ b => ofBlock b
    | .quant _ bs b | .any bs (.block b) => bs.flatMap ofBinder ++ ofBlock b
    | .any bs (.arms es) => bs.flatMap ofBinder ++ es.map .expr
    | .random _ e b => .expr e :: ofBlock b
    | .closure ps e => ps.map ofParam ++ [.expr e]
    | .lambda _ ps t e => ps.flatMap (fun | .mk p t _ => .pattern p :: t.toList.map .type) ++
        t.toList.map .type ++ [.expr e]

/-- The names that a node itself writes. A field without a value is a name as well. -/
def names : Node → List String
  | .type (.mk k _) => match k with
    | .path p _ | .anyTrait p _ => texts p
    | .fnType .. | .tuple _ | .range .. => []
  | .pattern (.mk k _) => match k with
    | .path p | .positional p _ => texts p
    | .named p fs _ => texts p ++ fs.filterMap fun (x, q) => if q.isNone then some x.text else none
    | .wild | .int _ | .bitVec _ | .bool _ | .tuple _ | .or _ => []
  | .expr (.mk k _) => match k with
    | .path p => texts p
    | .genericPath p _ x => texts p ++ x.toList.map (·.text)
    | .struct p _ fs _ => texts p ++ fs.filterMap fun (x, e) => if e.isNone then some x.text else none
    | _ => []

/-- The rule holds of the node and of everything inside it. Too deep a tree is refused. -/
def every (rule : Node → Bool) : Nat → Node → Bool
  | 0, _ => false
  | n + 1, x => rule x && (parts x).all (every rule n)

/-! ## The declarations of the effects -/

/-- An operation: does it make an instance, and does it return a value with its instance? -/
structure Op where
  name : String
  ctor : Bool
  pair : Bool
  deriving DecidableEq

structure Effect where
  name : String
  ops : List Op
  deriving DecidableEq

/-- `type effect = handler;`, at this place of the model. -/
structure Binding where
  effect : String
  handler : String
  position : Nat
  deriving DecidableEq

/-- A field of the state that holds one instance, or one for each key. -/
structure Slot where
  field : String
  effect : String
  key : Option TypeExpr

def plain? : TypeExpr → Option String
  | .mk (.path ⟨[x], _⟩ []) _ => some x.text
  | _ => none

/-- A plain trait can return the instance after the data. Effects require it first. -/
private def instanceLast (k : TraitKeyword) (m : TraitMethod) : Bool :=
  match m.ret with
  | .mk (.tuple [_, t]) _ => k == .trait && plain? t == some "Self"
  | _ => false

/-- An operation of an effect, by its declaration. Without `self` it makes an instance. -/
def opOf (k : TraitKeyword) (m : TraitMethod) : Check Op := do
  let move := k == .trait && m.selfParam.any (·.mode == .move)
  ensure (!m.isSpec && (m.kind == .action || move)) s!"effect operation {m.name.text} is no action"
  match m.selfParam, m.ret with
  | none, t => do
    ensure (plain? t == some "Self") s!"constructor {m.name.text} returns no Self"
    return ⟨m.name.text, true, false⟩
  | some s, .mk (.tuple [t, _]) _ => do
    ensure (s.mode == .move && (plain? t == some "Self" || instanceLast k m))
      s!"operation {m.name.text} returns no Self"
    return ⟨m.name.text, false, true⟩
  | some s, t => do
    ensure (s.mode == .move && plain? t == some "Self") s!"operation {m.name.text} returns no Self"
    return ⟨m.name.text, false, false⟩

/-- A plain trait can make a fresh instance with a function. Effects require actions. -/
def functionCtor (m : TraitMethod) : Bool :=
  m.kind == .fn && !m.isSpec && m.selfParam.isNone && plain? m.ret == some "Self"

/-- A spec function of a plain trait can observe the value directly.
The client walk still rejects every spec read in an action. -/
def isRead (t : TraitItem) (m : TraitMethod) : Bool :=
  m.selfParam.any fun r => r.mode == .borrow || (t.keyword == .trait && m.isSpec && m.kind == .fn)

def effectOf (t : TraitItem) : Check Effect := do
  ensure t.typeParams.isEmpty s!"generic effect {t.name.text}"
  ensure t.laws.isEmpty s!"laws of effect {t.name.text}"
  ensure (distinct (t.items.map (·.name.text))) s!"operation of {t.name.text} declared twice"
  -- Reads do not commit. A plain trait has move rules but no operation marks.
  let mut ops := []
  for m in t.items do
    if t.keyword == .trait && functionCtor m then continue
    if isRead t m then
      ensure (!m.isSpec || m.kind == .fn) s!"spec action {m.name.text}"
    else
      let op ← opOf t.keyword m
      if t.keyword == .effect then ops := op :: ops
  return ⟨t.name.text, ops.reverse⟩

/-! ## What the source declares -/

structure World where
  effects : List Effect
  traits : List TraitItem
  /-- A concrete implementation of exactly one plain trait can wrap another
  concrete implementation of the same trait. Neither is an effect slot. -/
  plainImpls : List (String × String)
  /-- Unselected effect implementations paired with the concrete handler in use. -/
  unselected : List (String × String)
  /-- Structs that implement the model's effects, including unselected handlers. -/
  handlers : List String
  /-- Those that implement one effect only. Their operations keep their names apart without it. -/
  single : List String
  bindings : List Binding
  /-- The struct of the state, and the action that makes the first one. -/
  owner : String
  init : String
  /-- The local spec supplying only this model's init and next paths. -/
  behavior : Option String
  /-- State fields in declaration order, including data between slots. -/
  stateFields : List String
  /-- The derived fields of the state. -/
  derived : List String
  slots : List Slot
  /-- The actions of the state. -/
  actions : List String
  /-- Top-level actions without `self`. -/
  freeActions : List String
  /-- Qualified and dot calls can both invoke actions with or without a declared self. -/
  implActions : List String
  /-- Client actions returning the next state with a separate value. -/
  paired : List String
  /-- This method and every method it can reach avoid handler fields. -/
  dataOnly : String → Bool
  /-- Safe to call after a possible plain trait move. -/
  canFollow : String → Bool
  /-- No state method or model setting names this method. -/
  unreferenced : String → Bool
  /-- The functions of the state that a model of the file lists in `step_properties` or
  `step_constraints`. -/
  steps : List String
  /-- State methods outside the call graph of actions and step predicates. -/
  observers : List String
  /-- Actions that no setting or function of this model can reach. -/
  unused : List String
  /-- Unreached outside declarations and uncalled inherent methods on handlers. -/
  dormant : List String
  /-- Whether a named choice domain is known to contain a value in this model. -/
  inhabited : TypeExpr → Bool

/-- The names that nothing but the rules below may write. -/
def World.secret (w : World) : List String := w.owner :: w.traits.map (·.name.text) ++ w.handlers

def World.slot? (w : World) (f : String) : Option Slot := w.slots.find? (·.field == f)
def World.plainTrait? (w : World) (name : String) : Option TraitItem :=
  w.traits.find? fun t => t.keyword == .trait && t.name.text == name

def World.op? (w : World) (effect op : String) : Option Op := do
  if let some t := w.plainTrait? effect then
    let m ← t.items.find? (·.name.text == op)
    if functionCtor m then return ⟨m.name.text, true, false⟩
    return ← (opOf t.keyword m).toOption
  (← w.effects.find? (·.name == effect)).ops.find? (·.name == op)

private def World.traitFunction (w : World) (effect name : String) : Bool :=
  (w.plainTrait? effect).any fun t => t.items.any fun m => m.name.text == name && m.kind == .fn

def World.handler? (w : World) (effect : String) : Option String :=
  (w.bindings.find? (·.effect == effect)).map (·.handler)

/-- Code outside the state and the handlers does not name either. -/
def World.outside (w : World) (x : Node) : Bool := (names x).all (!w.secret.contains ·)

/-- Plain implementations of the same trait may use each other as concrete
values. Only an unselected effect implementation may wrap the selected one.
The reverse direction would let a client reach a second implementation. -/
def World.peer (w : World) (own other : String) : Bool :=
  match w.plainImpls.lookup own with
  | some t => w.plainImpls.lookup other == some t
  | none => w.unselected.lookup own == some other

def World.inside (w : World) (own : String) (x : Node) : Bool :=
  (names x).all fun y => y == own || !w.secret.contains y || w.peer own y

/-- Pure code of the client. `hidden` has the locals that hold or held an instance. The state itself is no
value here: only its fields without instances and its functions can be read. -/
def World.pure (w : World) (hidden : List String) (x : Node) : Bool :=
  (match x with
    | .expr (.mk k _) => match k with
      | .selfValue | .hole | .genericPath .. | .within .. | .random .. | .lambda .. | .any .. => false
      | .field (.mk .selfValue _) f => (w.slot? f.text).isNone
      | .method (.mk .selfValue _) m _ => !w.actions.contains m.text
      | _ => true
    | _ => true) &&
  (names x).all fun y => !w.secret.contains y && !hidden.contains y && y != "Self" &&
    y != "enabled" && y != "steps_to" && y != "one_of"

/-- What is read from the state that a step leads to, by the name `y` that a step predicate gives it: a field
or a function, with the arguments. -/
def projected (y : String) : Node → Option (Ident × Bool × List Node)
  | .expr (.mk (.field (.mk (.path ⟨[x], _⟩) _) f) _) => if x.text == y then some (f, false, []) else none
  | .expr (.mk (.method (.mk (.path ⟨[x], _⟩) _) f xs) _) =>
    if x.text == y then some (f, true, xs.map ofArg) else none
  | _ => none

/-- `y` is a parameter of a closure, whose name no other rule sees. -/
def hides (y : String) : Node → Bool
  | .expr (.mk (.closure ps _) _) => ps.any fun | .mk x _ _ => x.text == y
  | _ => false

/-- The code of a step predicate, where `y` is the state that the step leads to. It is as opaque as `self`:
only its fields without instances and its functions can be read. Every other use of the name is refused, and
nothing inside may take it. So `y` is the parameter wherever it occurs. -/
def World.both (w : World) (y : String) : Nat → Node → Bool
  | 0, _ => false
  | n + 1, x => match projected y x with
    | some (f, false, _) => (w.slot? f.text).isNone
    | some (m, true, xs) => !w.actions.contains m.text && xs.all (w.both y n)
    | none => w.pure [y] x && !hides y x && (parts x).all (w.both y n)

def slotOf (f : FieldDecl) : Option Slot :=
  match f.ty with
  | .mk (.anyTrait ⟨[x], _⟩ []) _ => some ⟨f.name.text, x.text, none⟩
  | .mk (.path ⟨[c], _⟩ [k, .mk (.anyTrait ⟨[x], _⟩ []) _]) _ =>
    if c.text == "Map" then some ⟨f.name.text, x.text, some k⟩ else none
  | _ => none

/-! ## An action of the client -/

/-- Where an instance came from: the field, and the name of the key. -/
abbrev Home := String × Option String

/-- A local that holds an instance. A constructor's result has no home yet. -/
structure Held where
  name : String
  effect : String
  home : Option Home
  /-- A tuple local can hold a different instance at each position. -/
  component : Option Nat

structure Walk where
  /-- The latest name owns the state. Older names can still project data. -/
  states : List String := []
  /-- The state has moved into a return value, leaving no current owner. -/
  returned : Bool := false
  held : List Held := []
  /-- Locals whose instance has moved on. -/
  spent : List String := []
  /-- The slots whose instance is out. -/
  taken : List Home := []
  /-- An operation has run, so nothing may disable the step any more. -/
  after : Bool := false
  /-- Only the dynamic commit check for a choice can be vacuous. Linear
  ownership and the static restrictions on guards still apply. -/
  unused : Bool := false

def Walk.hidden (s : Walk) : List String := s.held.map (·.name) ++ s.spent ++ s.states

def Walk.current (s : Walk) : Expr → Bool
  | .mk .selfValue _ => !s.returned && s.states.isEmpty
  | .mk (.path ⟨[x], _⟩) _ => !s.returned && s.states.head? == some x.text
  | _ => false

/-- Only the current instance can be read. After a move it is the returned
local, never the original field or an earlier local. -/
def Walk.readMethod? (w : World) (s : Walk) (r : Expr) (name : String) : Option TraitMethod := do
  let effect ← match r with
    | .mk (.field base f) _ => do
      guard (s.current base)
      let slot ← w.slot? f.text
      guard (slot.key.isNone && !s.taken.any (·.1 == f.text))
      pure slot.effect
    | .mk (.path ⟨[x], _⟩) _ => do
      let h ← s.held.find? fun h => h.name == x.text && h.component.isNone
      pure h.effect
    | _ => none
  let t ← w.traits.find? (·.name.text == effect)
  t.items.find? fun m => m.name.text == name && isRead t m

/-- An observer may probe a state action or a declared operation on an unkeyed
instance. The ordinary evaluator tests for a successor and leaves a fault open.
The probe neither consumes the instance nor commits the enclosing step. -/
def World.probe (w : World) (name : String) : Expr → Bool
  | .mk .selfValue _ => name != w.init && w.actions.contains name
  | .mk (.field (.mk .selfValue _) f) _ =>
    (w.slot? f.text).any fun slot =>
      slot.key.isNone && !w.traitFunction slot.effect name && (w.op? slot.effect name).any (!·.ctor)
  | _ => false

/-- Passing the state `r` to a function also passes every plain trait field, so each must still be in it.
Spock checks these at the call. -/
def Walk.whole (w : World) (s : Walk) (r : Expr) : Bool :=
  w.slots.all fun slot =>
    (w.plainTrait? slot.effect).isNone || (s.current r && !s.taken.any (·.1 == slot.field))

/-- Spock reads a derived field by such a call. -/
def Walk.derived (w : World) (s : Walk) (r : Expr) (f : String) : Bool :=
  !w.derived.contains f || s.whole w r

def Walk.reads (w : World) (s : Walk) (observer : Bool) : Nat → Node → Bool
  | 0, _ => false
  | n + 1, x =>
    let descend := Walk.reads w s observer n
    match x with
    | .expr (.mk (.call (.mk (.path ⟨[f], _⟩) _)
        [.mk none (.mk (.method r m args) _)]) _) =>
      if f.text == "enabled" then observer && w.probe m.text r && args.all (descend ∘ ofArg)
      else w.pure s.hidden x && (parts x).all descend
    | .expr (.mk (.field (r@(.mk (.path ⟨[y], _⟩) _)) f) _) =>
      if s.states.contains y.text then (w.slot? f.text).isNone && s.derived w r f.text
      else w.pure s.hidden x && (parts x).all descend
    | .expr (.mk (.field (r@(.mk .selfValue _)) f) _) => w.pure s.hidden x && s.derived w r f.text
    | .expr (.mk (.method (r@(.mk .selfValue _)) m _) _) =>
      -- Passing self passes it whole, even when the helper only projects data.
      w.pure s.hidden x && ((s.current r && s.taken.isEmpty) ||
        (s.whole w r && w.dataOnly m.text)) && (parts x).all descend
    | .expr (.mk (.method r m args) _) =>
      match s.readMethod? w r m.text with
      | some method =>
        method.kind == .fn && (observer || !method.isSpec) && args.all (descend ∘ ofArg)
      | none => w.pure s.hidden x && (parts x).all descend
    | .expr (.mk (.field (.mk (.field (r@(.mk .selfValue _)) f) _) _) _) =>
      s.derived w r f.text &&
        (w.slot? f.text).all fun slot => observer && slot.key.isNone && (w.plainTrait? slot.effect).isNone
    | _ => w.pure s.hidden x && (parts x).all descend

def Walk.pure (w : World) (s : Walk) (what : String) (x : Node) : Check Unit :=
  ensure (s.reads w false deep x) s!"{what} reads a handler, a state or an action"

/-- Bind a name to something that is no instance. It may not hide an instance that is still held, nor a key
to which one has to go back, and no source name begins with `?`. -/
def Walk.bind (s : Walk) (x : String) : Check Walk := do
  ensure (!s.states.contains x) s!"{x} already names a state"
  ensure (!s.held.any (·.name == x)) s!"{x} hides an instance"
  ensure (!s.taken.any (·.2 == some x)) s!"{x} hides the key of an instance"
  ensure (x.toList.head? != some '?' && x != "self") s!"name {x}"
  return { s with spent := s.spent.filter (· != x) }

def Walk.hold (s : Walk) (h : Held) : Check Walk := do
  let s ← s.bind h.name
  return { s with held := h :: s.held }

/-- The instance that a local holds. It is gone from there afterwards. -/
def Walk.use (s : Walk) (x : String) (component : Option Nat := none) : Check (Held × Walk) := do
  let selected := fun (h : Held) => h.name == x && h.component == component
  let some h := s.held.find? selected |
    throw (if s.spent.contains x then s!"{x} is stale" else s!"{x} holds no instance")
  return (h, { s with held := s.held.filter (!selected ·), spent := x :: s.spent })

/-- As in Spock's `bind_pattern` and the elaborator's `binding`, every unqualified
name in a let or a binder binds. Match arms have their own rule. -/
def irrefutable : Nat → Pattern → Option (List String)
  | 0, _ => none
  | n + 1, .mk k _ => match k with
    | .wild => some []
    | .path ⟨[x], _⟩ => some [x.text]
    | .tuple ps => (ps.mapM (irrefutable n)).map List.flatten
    | _ => none

def name? : Pattern → Option String
  | .mk (.path ⟨[x], _⟩) _ => some x.text
  | _ => none

def local? : Expr → Option String
  | .mk (.path ⟨[x], _⟩) _ => some x.text
  | _ => none

/-- What a pattern of an arm writes, constructors included. -/
def written : Nat → Pattern → List String
  | 0, _ => []
  | n + 1, .mk k s => names (.pattern (.mk k s)) ++ match k with
    | .positional _ ps | .tuple ps | .or ps => ps.flatMap (written n)
    | .named _ fs _ => fs.flatMap fun (_, p) => p.toList.flatMap (written n)
    | _ => []

/-- The instance that an operation runs on, if the receiver is one. -/
def Walk.receiver (w : World) (s : Walk) : Expr → Check (Option (String × Option Home × Walk))
  | .mk (.component (.mk (.path ⟨[x], _⟩) _) i _) _ => do
    if !s.hidden.contains x.text then return none
    let (h, s) ← s.use x.text (some i)
    return some (h.effect, h.home, s)
  | .mk (.path ⟨[x], _⟩) _ =>
    if s.hidden.contains x.text then do
      let (h, s) ← s.use x.text
      return some (h.effect, h.home, s)
    else return none
  | .mk (.field base f) _ => match w.slot? f.text with
    | none => return none
    | some slot => do
      if !s.current base then return none
      ensure slot.key.isNone s!"{f.text} has one instance for each key"
      ensure (!s.taken.any (·.1 == f.text)) s!"the instance of {f.text} is used twice"
      let home := (f.text, none)
      return some (slot.effect, some home, { s with taken := home :: s.taken })
  | .mk (.index (.mk (.field base f) _) k) _ => match w.slot? f.text with
    | none => return none
    | some slot => do
      if !s.current base then return none
      ensure slot.key.isSome s!"{f.text} has no keys"
      ensure (!s.taken.any (·.1 == f.text)) s!"an instance of {f.text} is used twice"
      let some x := local? k | throw s!"the key of {f.text} is no name"
      s.pure w "a key" (.expr k)
      let home := (f.text, some x)
      return some (slot.effect, some home, { s with taken := home :: s.taken })
  | _ => return none

/-- A conditional can move one plain trait instance when every arm takes the same
slot or its current local. Check each arm from the incoming state, then keep one
move. No arm binds a local or runs statements before returning its receiver. -/
def Walk.movingReceiver (w : World) (s : Walk) (r : Expr) :
    Check (Option (String × Option Home × Walk)) := do
  let (test, choices) ← match r with
    | .mk (.if_ c (.mk [] a _) (some (.mk (.block (.mk [] b _)) _))) _ =>
      Pure.pure (c, [a, b])
    | .mk (.match_ e arms) _ =>
      if arms.all (fun | .mk p _ _ => (written deep p).isEmpty) then
        Pure.pure (e, arms.map fun | .mk _ b _ => b)
      else return none
    | _ => return ← s.receiver w r
  let a :: rest := choices | return none
  let some (effect, some (field, none), moved) ← s.receiver w a | return none
  if (w.plainTrait? effect).isNone then return none
  s.pure w "a receiver condition" (.expr test)
  for b in rest do
    let some (other, home, _) ← s.receiver w b | return none
    if other != effect || home != some (field, none) then return none
  return some (effect, some (field, none), moved)

/-- The effect of `I::new(..)`. -/
def World.maker? (w : World) : Expr → Option (String × Ident × List Arg)
  | .mk (.call (.mk (.path ⟨[i, c], _⟩) _) xs) _ =>
    if w.effects.any (·.name == i.text) then some (i.text, c, xs) else none
  | _ => none

/-- Explicit field moves and state receivers both move plain trait slots
before later expressions can borrow them. -/
def Walk.moveTrait (w : World) (s : Walk) (slot : Slot) : Walk :=
  if (w.plainTrait? slot.effect).isSome then
    { s with taken := (slot.field, none) :: s.taken }
  else s

/-- Spock checks a state action's arguments after moving its receiver.
Data fields stay readable. Effect reads see the slots before consumption. -/
def Walk.stateArgs (w : World) (s : Walk) (xs : List Arg) : Check Unit := do
  let moved := w.slots.foldl (Walk.moveTrait w) s
  for .mk _ x in xs do moved.pure w "an argument" (.expr x)

/-- Move a complete state, never a state whose instance is still in hand. -/
def Walk.moveState (s : Walk) (p : Pattern) : Check Walk := do
  ensure (s.held.isEmpty && s.taken.isEmpty) "a step while an instance is out"
  let some x := name? p | throw "a state needs a name"
  ensure (!s.spent.contains x) s!"{x} already names an instance"
  let s ← s.bind x
  return { s with states := x :: s.states }

private def nonemptyLiteral : Expr → Bool
  | .mk (.set (_ :: _)) _ => true
  | _ => false

/-- Plain trait actions leave no operation marks for the compiled commit
check. Reject a later call if it or a transitive callee could disable the step. -/
def Walk.follow (w : World) (s : Walk) (m : Ident) : Check Unit := do
  if s.after then
    ensure (w.canFollow m.text) s!"{m.text} may stop after a trait move"

/-- Check any non-state action call form that `V11Elab.Rec.action?` accepts. -/
def Walk.followCall (w : World) (s : Walk) : Expr → Check Unit
  | .mk (.call (.mk (.path ⟨[f], _⟩) _) _) _ =>
    if f.text != "one_of" && w.freeActions.contains f.text then s.follow w f else .ok ()
  | .mk (.call (.mk (.path ⟨[_, f], _⟩) _) _) _ =>
    if w.implActions.contains f.text then s.follow w f else .ok ()
  | .mk (.method _ m _) _ =>
    if w.implActions.contains m.text then s.follow w m else .ok ()
  | _ => .ok ()

/-- Tuple destructuring evaluates the values before binding any of the names.
In particular, a swap must read both old locals and move each exactly once. -/
def Walk.unpack (w : World) (s : Walk) (ys : List String) (ps : List Pattern) (xs : List Expr) :
    Check Walk := do
  ensure (ps.length == xs.length) "tuple arity"
  ensure (distinct ys) "a name bound twice"
  let mut cur := s
  let mut moved : List Held := []
  for p in ps, e in xs do
    if let some x := local? e then
      if s.hidden.contains x then
        let (h, next) ← cur.use x
        ensure (w.plainTrait? h.effect).isSome "a value reads a handler, a state or an action"
        let some y := name? p | throw s!"the instance of {x} is dropped"
        moved := { h with name := y } :: moved
        cur := next
        continue
    cur.followCall w e
    cur.pure w "a value" (.expr e)
  let bound ← ys.foldlM Walk.bind cur
  return { bound with held := moved ++ bound.held }

/-- Packing plain trait locals moves them all before introducing the tuple name.
The stored instances can then be consumed in any order. -/
def Walk.pack (w : World) (s : Walk) (name : String) (xs : List String) : Check Walk := do
  let mut cur := s
  let mut saved : List Held := []
  for (x, i) in xs.zipIdx do
    let (h, next) ← cur.use x
    ensure (w.plainTrait? h.effect).isSome "a tuple holds an effect"
    saved := { h with name, component := some i } :: saved
    cur := next
  let bound ← cur.bind name
  return { bound with held := saved ++ bound.held }

def Walk.stmt (w : World) (init : Bool) (s : Walk) : Stmt → Check Walk
  | .require c _ => do
    ensure (!s.after) "a guard after an operation"
    s.pure w "a guard" (.expr c)
    return s
  | .requireLet p e _ => do
    ensure (!s.after) "a partial match after an operation"
    s.pure w "a guard" (.expr e)
    s.pure w "a pattern" (.pattern p)
    (written deep p).foldlM Walk.bind s
  | .let_ p t e _ => do
    if !init && s.current e then
      ensure t.isNone "the type of a state"
      return ← s.moveState p
    if let some (effect, c, xs) := w.maker? e then
      ensure (init && t.isNone) "a constructor outside init"
      let some op := w.op? effect c.text | throw s!"{effect} has no {c.text}"
      ensure op.ctor s!"{c.text} is no constructor"
      s.follow w c
      for .mk _ x in xs do s.pure w "an argument" (.expr x)
      let some x := name? p | throw "a constructor's result binds a name"
      return ← s.hold ⟨x, effect, none, none⟩
    if let .mk (.method r m xs) _ := e then
      if !init && s.current r && w.actions.contains m.text then
        ensure (m.text != w.init && t.isNone) "a state action"
        s.follow w m
        s.stateArgs w xs
        let s := { s with after := true }
        if w.paired.contains m.text then
          let .mk (.tuple [p, q]) _ := p | throw "the action returns two values"
          let some ys := irrefutable deep q | throw "a partial match after an action"
          ensure (distinct ys) "a name bound twice"
          return ← ys.foldlM Walk.bind (← s.moveState p)
        return ← s.moveState p
      if let some read := s.readMethod? w r m.text then
        let some ys := irrefutable deep p | throw "a let with a partial pattern"
        if let some t := t then s.pure w "a type" (.type t)
        ensure (!read.isSpec) "a spec read in an action"
        if read.kind == .action then s.follow w m
        -- A read action stays an action. The commit check still requires
        -- progress if a previous operation has already run.
        for .mk _ x in xs do s.pure w "an argument" (.expr x)
        return ← ys.foldlM Walk.bind s
      if let some (effect, home, s') ← s.movingReceiver w r then
        ensure t.isNone "the type of an operation's result"
        let some op := w.op? effect m.text | throw s!"{effect} has no {m.text}"
        ensure (!op.ctor) s!"{m.text} is a constructor"
        -- A function moves the instance like an action, but only an action commits.
        let function := w.traitFunction effect m.text
        unless function do s.follow w m
        for .mk _ x in xs do s'.pure w "an argument" (.expr x)
        let s := if function then s' else { s' with after := true }
        if op.pair then
          let plain := w.plainTrait? effect
          let last := plain.any fun t =>
            t.items.any fun f => f.name.text == m.text && instanceLast t.keyword f
          if let some x := name? p then
            if plain.isSome then
              return ← s.hold ⟨x, effect, home, some (if last then 1 else 0)⟩
          let .mk (.tuple [a, b]) _ := p | throw s!"{m.text} returns two values"
          let (p, q) := if last then (b, a) else (a, b)
          let some x := name? p | throw s!"the instance that {m.text} returns is dropped"
          let some ys := irrefutable deep q | throw "a partial match after an operation"
          ensure (distinct (x :: ys)) "a name bound twice"
          let s ← ys.foldlM Walk.bind s
          return ← s.hold ⟨x, effect, home, none⟩
        else
          let some x := name? p | throw s!"the instance that {m.text} returns is dropped"
          return ← s.hold ⟨x, effect, home, none⟩
    if let (none, some name, .mk (.tuple es) _) := (t, name? p, e) then
      if let some xs := es.mapM local? then
        if !xs.isEmpty && xs.all s.hidden.contains then return ← s.pack w name xs
    if let some x := local? e then
      if s.hidden.contains x then
        ensure t.isNone "the type of an instance"
        let (h, s) ← s.use x
        let some y := name? p | throw s!"the instance of {x} is dropped"
        -- An effect alias cannot reuse a handler name until a data
        -- binding shadows it. This includes moving x to x itself.
        if (w.plainTrait? h.effect).isNone then
          ensure (!s.spent.contains y) s!"{y} already names an instance"
        return ← s.hold { h with name := y }
    let some ys := irrefutable deep p | throw "a let with a partial pattern"
    if let some t := t then s.pure w "a type" (.type t)
    if let (none, .mk (.tuple ps) _, .mk (.tuple xs) _) := (t, p, e) then
      if xs.any (fun x => (local? x).any s.hidden.contains) then
        return ← s.unpack w ys ps xs
    match e with
    | .mk (.call (.mk (.path ⟨[f], _⟩) _) xs) _ =>
      if f.text == "one_of" then
        if s.after then
          let [.mk none set] := xs | throw "a choice after an operation"
          ensure (nonemptyLiteral set) "a choice after an operation"
        for .mk _ x in xs do s.pure w "a choice" (.expr x)
      else
        s.followCall w e
        s.pure w "a value" (.expr e)
    | _ =>
      s.followCall w e
      s.pure w "a value" (.expr e)
    ys.foldlM Walk.bind s

/-- Unkeyed fields of the same plain trait can exchange instances. An
effect or a keyed slot retains its original identity. -/
private def World.exchange (w : World) (src dst : Slot) : Bool :=
  src.key.isNone && dst.key.isNone && src.effect == dst.effect && (w.plainTrait? src.effect).isSome

/-- Place an instance held by a local in a field of the result. -/
def Walk.give (w : World) (s : Walk) (slot : Slot) (value : Expr) : Check Walk := do
  let put := fun (x : String) (key : Option String) => do
    let (h, s) ← s.use x
    ensure (h.effect == slot.effect) s!"{x} is no instance of {slot.effect}"
    ensure (h.home == some (slot.field, key)) s!"{x} does not belong into {slot.field}"
    return s
  match slot.key, value with
  | none, _ => do
    let some x := local? value | throw s!"{slot.field} takes an instance"
    let some h := s.held.find? (fun h => h.name == x && h.component.isNone) | throw s!"{x} holds no instance"
    let exchange := h.home.any fun (f, k) => k.isNone && (w.slot? f).any (w.exchange · slot)
    if (h.home.isNone || exchange) && h.effect == slot.effect then return (← s.use x).2
    put x none
  | some _, .mk (.method (.mk (.field base f) _) u [.mk _ k, .mk _ h]) _ => do
    ensure (s.current base) "a stale state"
    let (some k, some x) := (local? k, local? h) | throw s!"{slot.field} takes an instance"
    ensure (f.text == slot.field && u.text == "update") s!"another field in {slot.field}"
    put x (some k)
  | some t, .mk (.mapOf k h [.mk p (.type u) _]) _ => do
    let (some k, some x, some q) := (local? k, local? h, name? p) | throw s!"{slot.field} takes an instance"
    ensure (k == q && k != x && sameType "Self" deep t u) s!"the keys of {slot.field}"
    let (h, s) ← s.use x
    ensure (h.effect == slot.effect && h.home.isNone) s!"{x} does not belong into {slot.field}"
    return s
  | _, _ => throw s!"{slot.field} takes an instance"

/-- Every instance must reach the result exactly once, including fields carried by the base. -/
def Walk.finish (w : World) (init : Bool) (s : Walk) (p : Path) (ts : List TypeExpr)
    (fs : List (Ident × Option Expr)) (base : Option Expr) : Check Unit := do
  ensure (ts.isEmpty && (texts p == ["Self"] || texts p == [w.owner])) "a step gives a state"
  ensure (distinct (fs.map (·.1.text))) "a field given twice"
  match base with
  | some r => ensure (!init && s.current r) "a step changes self, and init does not"
  | none =>
    ensure (fs.length == w.stateFields.length) "a state literal needs every field"
    for (f, _) in fs do
      ensure (w.stateFields.contains f.text) s!"unknown state field {f.text}"
  -- Spock checks plain trait moves on the lowered expression. A full
  -- literal is positional there, but an update retains written order.
  -- The effect-only source walk checks the fields as written.
  let fields ← if base.isNone && w.slots.any (fun slot => (w.plainTrait? slot.effect).isSome) then do
      w.stateFields.mapM fun name => do
        let some field := fs.find? (·.1.text == name) | throw s!"missing field {name}"
        return field
    else Pure.pure fs
  let mut s := s
  for (f, e) in fields do
    let value := e.getD (.mk (.path ⟨[f], f.span⟩) f.span)
    match w.slot? f.text with
    | some slot =>
      if let some (effect, c, xs) := w.maker? value then
        let some t := w.plainTrait? effect | throw s!"{slot.field} takes an instance"
        ensure (init && slot.key.isNone && slot.effect == effect &&
          t.items.any fun m => m.name.text == c.text && functionCtor m) s!"{slot.field} takes an instance"
        for .mk _ x in xs do s.pure w "an argument" (.expr x)
      else if let .mk (.field r src) _ := value then
        let some source := w.slot? src.text | throw s!"{slot.field} takes an instance"
        ensure (!init && s.current r && (src.text == slot.field || w.exchange source slot))
          s!"{slot.field} takes an instance"
        ensure (!s.taken.any (·.1 == src.text)) s!"{src.text} keeps a stale instance"
        s := s.moveTrait w source
      else s ← s.give w slot value
    | none => s.pure w "a field" (.expr value)
  for slot in w.slots do
    unless fs.any (·.1.text == slot.field) do
      ensure (!init) s!"{slot.field} gets no instance"
      ensure (!s.taken.any (·.1 == slot.field)) s!"{slot.field} keeps a stale instance"
  ensure s.held.isEmpty "an instance is dropped"

/-- Every successful path transfers all instances to the result. Only the
names in scope on entry survive the branch, all as former owners. -/
def Walk.transferred (s : Walk) : Walk :=
  { s with returned := true, held := [], spent := s.held.map (·.name) ++ s.spent }

/-- What a step ends with. Each branch is a path of its own. -/
def Walk.tail (w : World) (init : Bool) : Nat → Walk → Expr → Check Walk
  | 0, _, _ => throw "depth"
  | n + 1, s, .mk k loc => do
    let block := fun (s : Walk) => fun
      | Block.mk ss e _ => do discard <| Walk.tail w init n (← ss.foldlM (Walk.stmt w init) s) e
    let idle := ensure (!init && s.held.isEmpty && s.taken.isEmpty) "a step while an instance is out"
    match k with
    | .block b => block s b
    | .if_ c t (some e) => do
      s.pure w "a condition" (.expr c)
      block s t
      discard <| Walk.tail w init n s e
    | .match_ e as => do
      s.pure w "a match" (.expr e)
      for .mk p b _ in as do
        s.pure w "a pattern" (.pattern p)
        discard <| Walk.tail w init n (← (written deep p).foldlM Walk.bind s) b
    | .any bs body => do
      -- Match Spock's restriction on set syntax. For named types, also
      -- discharge the dynamic commit check before erasing the effect.
      if s.after then
        ensure (bs.all fun
          | .mk _ (.in_ e) _ => nonemptyLiteral e
          | .mk _ (.type (t@(.mk (.path _ _) _))) _ => s.unused || w.inhabited t
          | _ => false) "a choice after an operation"
      let s ← bs.foldlM (fun s b => do
        for x in ofBinder b do s.pure w "a choice" x
        let .mk p _ _ := b
        let some ys := irrefutable deep p | throw "a choice with a partial pattern"
        ys.foldlM Walk.bind s) s
      match body with
      | .arms es => do
        ensure (!es.isEmpty) "a choice of nothing"
        for e in es do discard <| Walk.tail w init n s e
      | .block b => block s b
    | .tuple [state, value] => do
      ensure (!init) "init returns a pair"
      -- In an effectful pair the state must occupy a handler position
      -- directly. A branch can return a pair in each arm instead.
      if w.slots.any (fun slot => (w.plainTrait? slot.effect).isNone) then
        match state with
        | .mk .selfValue _ | .mk (.path _) _ | .mk (.struct ..) _ => Pure.pure ()
        | _ => throw "a pair must give the state directly"
      let moved ← Walk.tail w init n s state
      moved.pure w "an action result" (.expr value)
    | .method r m xs => do
      ensure (s.current r && w.actions.contains m.text && m.text != w.init) s!"{m.text} is no step"
      idle
      s.follow w m
      s.stateArgs w xs
    | .selfValue | .path _ => do
      ensure (s.current (.mk k loc)) "a step gives a state"
      idle
    | .struct p ts fs base => s.finish w init p ts fs base
    | _ => throw "a step gives a state"
    return s.transferred

/-! ## The whole file -/

def clean (what : String) (rule : Node → Bool) (xs : List Node) : Check Unit :=
  ensure (xs.all (every rule deep)) s!"{what} names a handler, an effect or the state"

def ofFn (f : FnItem) : List Node := f.params.map ofParam ++ .type f.ret :: ofBlock f.body

/-- Overestimate calls by every method name and every path, including references passed as
values. An incomplete walk authorizes no observer. -/
def references : Nat → Node → Option (List String)
  | 0, _ => none
  | n + 1, x => do
    let here := match x with
      | .expr (.mk (.method _ m _) _) => [m.text]
      | _ => names x
    return here ++ (← (parts x).mapM (references n)).flatten

/-- Remove the current callers and continue with their references. Each nonempty round
removes at least one declaration, including when helpers call each other. -/
def unreached : Nat → List String → List (String × List String) → List String
  | 0, _, _ => []
  | n + 1, roots, pending =>
    let (found, rest) := pending.partition fun (x, _) => roots.contains x
    if found.isEmpty then pending.map (·.1) else unreached n (found.flatMap (·.2)) rest

def observersOf (methods : List FnItem) (roots : List String) : List String :=
  let calls := methods.mapM fun f => do
    let refs ← (ofFn f).mapM (references deep)
    pure (f.name.text, refs.flatten)
  match calls with
  | none => []
  | some edges => unreached (methods.length + 1) roots edges

/-- Spock's commit check looks for stops even in branches that are never
taken. Inspect each block before `parts` flattens its statements. -/
private def noStop (inhabited : TypeExpr → Bool) (x : Node) : Bool :=
  let straight := fun
    | Block.mk ss _ _ => ss.all fun
      | .let_ p _ _ _ => (irrefutable deep p).isSome
      | _ => false
  match x with
  | .expr (.mk k _) => match k with
    | .block b => straight b
    | .if_ _ b e => straight b && e.isSome
    | .any bs body =>
      (bs.all fun
        | .mk _ (.in_ e) _ => nonemptyLiteral e
        | .mk _ (.type t) _ => inhabited t) &&
      (match body with
        | .arms es => !es.isEmpty
        | .block b => straight b)
    | .call (.mk (.path ⟨[f], _⟩) _) xs =>
      f.text != "one_of" || (match xs with
        | [.mk none e] => nonemptyLiteral e
        | _ => false)
    | .guardedMatch .. | .within .. | .random .. | .try_ .. => false
    | _ => true
  | _ => true

/-- A choice that follows an operation can violate the commit rule only if
the selected model can run it. Keep every function as a root, including
observers that use `enabled`, as well as every reference in the settings.
The compiled program must still pass `committed`. -/
def unusedActions (methods : List FnItem) (es : List ModelEntry) : List String :=
  let settings := es.flatMap fun
    | .set _ v _ | .const _ v _ => [Node.expr v]
    | _ => []
  match settings.mapM (references deep) with
  | none => []
  | some refs =>
    let functions := (methods.filter (·.kind == .fn)).map (·.name.text)
    observersOf methods (functions ++ refs.flatten)

/-- Temporal formulas name state predicates or bind the state in a closure. Keep
the same restrictions on the bound state as on a step's second state. The
temporal reader still has to interpret the formula itself. -/
def World.formula (w : World) : Nat → Node → Bool
  | 0, _ => false
  | n + 1, x => match x with
    | .expr (.mk (.path ⟨[owner, f], _⟩) _) =>
      if owner.text == w.owner then w.observers.contains f.text else w.pure [] x
    | .expr (.mk (.closure [p] body) _) =>
      if plain? (paramType p) == some w.owner then w.both (paramName p) n (.expr body)
      else every (w.pure []) (n + 1) x
    | _ => w.pure [] x && (parts x).all (w.formula n)

def ofDecls (fs : List FieldDecl) : List Node := fs.map (.type ·.ty)

def ofType (t : TypeItem) : List Node := match t.def_ with
  | .atoms => []
  | .alias t => [.type t]
  | .variant cs => cs.flatMap fun c => match c.payload with
    | .none => []
    | .positional ts => ts.map .type
    | .named fs => ofDecls fs

def entryNodes : ModelEntry → List Node
  | .set _ e _ => [.expr e]
  | .const x e s => [.expr (.mk (.path ⟨[x], s⟩) s), .expr e]
  | .atoms x _ s => [.type (.mk (.path ⟨[x], s⟩ []) s)]
  | .type p ts t s => [.type (.mk (.path p ts) s), .type t]
  | .spec p s => [.expr (.mk (.path p) s)]
  | .refines rs s => rs.flatMap fun r => [.expr (.mk (.path r.spec) s), .expr (.mk (.path r.map) s)]

/-- F0014 rev 2.12. Follow references from every model and spec. Keep the state,
handlers, field types and constant initializers as roots too. A method name reaches
every owner, a constructor reaches its variant and an incomplete walk excuses nothing. -/
def dormantOf (items : List Item) (owner : String) (handlers : List String) : List String := Id.run do
  let mut roots : List Node := []
  let mut pending : List (String × List Node) := []
  let mut constructors : List (String × List String) := []
  for item in items do
    match item with
    | .model m => roots := m.entries.flatMap entryNodes ++ roots
    | .spec s => roots := s.entries.flatMap entryNodes ++ roots
    | .struct s => roots := ofDecls s.fields ++ s.derived.flatMap ofFn ++ roots
    | .trait t =>
      roots := t.laws.flatMap ofFn ++ roots
      for m in t.items do roots := m.params.map ofParam ++ .type m.ret :: roots
    | .impl i =>
      roots := (i.tyArgs ++ i.traitArgs).map Node.type ++ roots
      for f in i.items do
        if i.traitPath.isSome || i.ty.text == owner || handlers.contains i.ty.text then
          roots := ofFn f ++ roots
          -- Keep the body as a root even when nothing calls the method.
          -- A name reached through another handler or a helper is not dormant.
          if i.traitPath.isNone && handlers.contains i.ty.text then
            pending := (f.name.text, []) :: pending
        else
          pending := (f.name.text, .type (.mk (.path ⟨[i.ty], i.span⟩ []) i.span) :: ofFn f) :: pending
    | .fn f => pending := (f.name.text, ofFn f) :: pending
    | .const c =>
      roots := c.value.toList.map Node.expr ++ roots
      pending := (c.name.text, [.type c.ty]) :: pending
    | .type t =>
      pending := (t.name.text, ofType t) :: pending
      if let .variant cs := t.def_ then
        for c in cs do constructors := (c.name.text, [t.name.text]) :: constructors
    | .test _ | .use _ | .interface _ => pure ()
  let some refs := roots.mapM (references deep) | return []
  let some edges := pending.mapM (fun (x, ns) => do
    let names ← ns.mapM (references deep)
    pure (x, names.flatten)) | return []
  let edges := constructors ++ edges
  return unreached (edges.length + 1) refs.flatten edges

/-- The name of the second state, if `f` is `fn(self, next: State) -> Bool` and a model lists it as a step
predicate. No other function takes a second state. -/
def World.second? (w : World) (f : FnItem) : Option String :=
  match f.kind, f.selfParam, f.params with
  | .fn, some _, [.mk y t _] =>
    if w.steps.contains f.name.text && (plain? t == some "Self" || plain? t == some w.owner) &&
        plain? f.ret == some "Bool" then some y.text else none
  | _, _, _ => none

def World.client (w : World) (f : FnItem) : Check Unit := do
  let x := f.name.text
  ensure (!f.isSpec && f.typeParams.isEmpty) s!"generic {x}"
  let s : Walk ← (f.params.map paramName).foldlM Walk.bind {}
  if let some y := w.second? f then
    return ← ensure ((ofBlock f.body).all (w.both y deep)) s!"{x} reads a handler, a state or an action"
  for p in f.params do s.pure w s!"a parameter of {x}" (ofParam p)
  match f.kind with
  | .fn => do
    -- An unused identity has no call at which a handler can escape.
    if f.selfParam.isSome && f.params.isEmpty &&
        (plain? f.ret == some w.owner || plain? f.ret == some "Self") && w.unreferenced x then
      if let .mk [] (.mk .selfValue _) _ := f.body then return
    s.pure w x (.type f.ret)
    if f.selfParam.isSome && w.observers.contains x then
      ensure ((ofBlock f.body).all (s.reads w true deep)) s!"{x} reads a handler, a state or an action"
    else if f.selfParam.isNone && f.params.isEmpty && plain? f.ret == some "Temporal" &&
        w.observers.contains x then
      ensure ((ofBlock f.body).all (w.formula deep)) s!"{x} reads a handler, a state or an action"
    else
      for y in ofBlock f.body do s.pure w x y
  | .action => do
    let init := x == w.init
    ensure (f.selfParam.isSome != init && f.selfParam.all (·.mode == .move)) s!"signature of {x}"
    let state ← match f.ret with
      | .mk (.tuple [t, value]) _ => do
        ensure (!init) "init returns a pair"
        s.pure w "an action result" (.type value)
        Pure.pure t
      | t => Pure.pure t
    ensure (plain? state == some "Self" || plain? state == some w.owner) s!"signature of {x}"
    match Walk.tail w init deep { s with unused := w.unused.contains x } (.mk (.block f.body) f.span) with
    | .ok _ => return
    | .error e => throw s!"{x}: {e}"

/-- A getter can run on any field read, even in an action. Check it before
substitution, without granting observer access or passing self to a helper. -/
def World.getter (w : World) (f : FnItem) : Check Unit := do
  let data := fun
    | Node.expr (.mk (.method (.mk .selfValue _) _ _) _) => false
    | x => w.pure [] x
  ensure (f.kind == .fn && !f.isSpec && f.typeParams.isEmpty && f.params.isEmpty && f.selfParam.isSome &&
    (ofFn f).all (every data deep)) s!"derived field {f.name.text}: expected only data reads from self"

def World.item (w : World) (traits : List TraitItem) : Item → Check Unit
  | .test _ | .model _ => return
  | .use _ => throw "effects with imports"
  -- The state of a spec, its actions and its functions are declarations like any other.
  | .spec s => do
    if w.behavior == some s.name.text then return
    ensure (s.entries.all fun | .set .. | .const .. | .atoms .. => true | _ => false) s!"a binding in {s.name.text}"
    clean s!"spec {s.name.text}" w.outside <| s.entries.flatMap fun
      | .set _ e _ | .const _ e _ => [.expr e]
      | _ => []
  | .interface i => throw s!"interface {i.name.text}"
  | .const c => clean c.name.text w.outside <| c.value.toList.map .expr ++
      if w.dormant.contains c.name.text then [] else [.type c.ty]
  | .type t => unless w.dormant.contains t.name.text do clean t.name.text w.outside (ofType t)
  | .trait t => clean t.name.text (fun x => w.outside x && !(names x).contains "Self") <|
      t.items.flatMap fun m => m.params.map ofParam ++
        if isRead t m then [.type m.ret]
        else match m.ret with
          | .mk (.tuple [a, b]) _ => [.type (if instanceLast t.keyword m then a else b)]
          | _ => []
  | .struct s => do
    if s.name.text == w.owner then
      ensure s.typeParams.isEmpty s!"generic {s.name.text}"
      checkAll w.getter s.derived
    else if w.handlers.contains s.name.text then
      ensure (s.typeParams.isEmpty && s.derived.isEmpty) s!"generic {s.name.text}"
    clean s.name.text w.outside (s.derived.flatMap ofFn ++
      if s.name.text == w.owner then s.fields.flatMap fun f => match slotOf f with
        | some slot => slot.key.toList.map .type
        | none => [.type f.ty]
      else s.fields.flatMap fun f =>
        if (plain? f.ty).any (w.peer s.name.text) then [] else [.type f.ty])
  | .impl i => match i.traitPath with
    | some p => do
      let some t := traits.find? (texts p == [·.name.text]) | throw "impl of no effect"
      conforms t i
      if i.ty.text == w.owner then
        -- A local effect implemented by the state but unused in this model.
        -- Check the whole block as client code, including the extra constructor.
        return ← checkAll (fun f =>
          let context := if t.items.any (·.name.text == f.name.text) then { w with init := f.name.text } else w
          context.client f) i.items
      if i.items.any (·.isSpec) then
        -- A public borrow can be called from a guard. It must not expose a spec
        -- method through its own body, even via another implementation method.
        let roots := (i.items.filter (!·.isSpec)).map (·.name.text)
        let hidden := observersOf i.items roots
        ensure (i.items.all fun f => !f.isSpec || hidden.contains f.name.text)
          s!"{i.ty.text} exposes a spec method"
      clean s!"{t.name.text} for {i.ty.text}" (w.inside i.ty.text) (i.items.flatMap ofFn)
    | none =>
      if i.ty.text == w.owner then do
        ensure (i.typeParams.isEmpty && i.tyArgs.isEmpty) s!"generic impl {w.owner}"
        checkAll w.client i.items
      else do
        let restricted := (w.plainImpls.lookup i.ty.text).isSome || w.bindings.any fun b =>
          b.handler == i.ty.text && w.traits.any fun t =>
            t.name.text == b.effect && (t.keyword == .trait || t.items.any (·.isSpec))
        if restricted then
          ensure (i.items.all fun f =>
            f.kind == .fn && !f.isSpec && f.selfParam.any (·.mode == .borrow) &&
            w.dormant.contains f.name.text &&
            w.traits.all fun t => t.items.all (·.name.text != f.name.text))
            s!"inherent methods beside a trait or spec read on {i.ty.text}"
        if w.handlers.contains i.ty.text then
          clean i.ty.text (w.inside i.ty.text) (i.items.flatMap ofFn)
        else
          clean i.ty.text w.outside ((i.items.filter (!w.dormant.contains ·.name.text)).flatMap ofFn)
  | .fn f => unless w.dormant.contains f.name.text do clean f.name.text w.outside (ofFn f)

def isBinding : ModelEntry → Bool
  | .type .. => true
  | _ => false

/-- The bindings of a model, each with its place. Another form of `type` has no reading here. -/
def bindingsOf (es : List ModelEntry) : Check (List Binding) :=
  (es.zipIdx.filter (isBinding ·.1)).mapM fun (e, i) => match e.handler? with
    | some (x, h) => .ok ⟨x.text, h.text, i⟩
    | none => .error "generic binding"

/-- The path that a setting names. -/
def pathAt (es : List ModelEntry) (key : String) : Check (String × String) := do
  let some (e, _) := SourceSem.setting es key | throw s!"no {key}"
  let some (o, f) := SourceSem.pair e | throw s!"{key} is no path"
  return (o.text, f.text)

/-- The functions of `owner` that some model of the file lists as step predicates, as Rust collects them. A
function that this model does not list is checked like the others, and nothing here calls it. -/
def stepsOf (owner : String) (items : List Item) : List String :=
  items.flatMap fun
    | .model x => x.entries.flatMap fun
      | .set k v _ => if k.text == "step_properties" || k.text == "step_constraints" then
          (match v with | .mk (.seq xs) _ => xs | v => [v]).filterMap fun e => match SourceSem.pair e with
            | some (o, f) => if o.text == owner then some f.text else none
            | none => none
        else []
      | _ => []
    | _ => []

/-- A request names a spec of this file by itself, and a map with its owner. What each has to be is for
`World.item` and for the reader of the requests. -/
def isLocal (items : List Item) (r : Refinement) : Bool :=
  match texts r.spec, texts r.map with
  | [s], [_, _] => items.any fun | .spec x => x.name.text == s | _ => false
  | _, _ => false

def traitsOf (items : List Item) : List TraitItem :=
  items.filterMap fun | .trait t => some t | _ => none

/-- Local effects are lifted to interfaces before Rust checks the selected model.
A state implementation of an unbound constructor interface supplies state methods,
not a handler. A field of that interface still needs a binding. -/
def modelTraits (items : List Item) (x : ModelItem) : List TraitItem := Id.run do
  let traits := traitsOf items
  let .ok (owner, _) := pathAt x.entries "init" | return traits
  return traits.filter fun t =>
    let targets := items.filterMap fun
      | .impl i => if i.traitPath.any (texts · == [t.name.text]) then some i.ty.text else none
      | _ => none
    let bound := x.entries.any fun e => e.handler?.any fun (a, _) => a.text == t.name.text
    let constructors := match effectOf t with
      | .ok _ => !t.items.isEmpty && t.items.all (·.selfParam.isNone)
      | .error _ => false
    !(t.keyword == .effect && constructors && !bound && targets == [owner])

/-- Use the same type and size readers as the binder, including the selected
model's constants. An unresolved domain gives no permission to drop a result. -/
private def inhabitedDomain (items : List Item) (es : List ModelEntry) (t : TypeExpr) : Bool := Id.run do
  let .ok (_, env) := environment items es | return false
  let .ok ty := typeOf env depth t | return false
  let .ok n := size env depth ty | return false
  return n != 0

/-- Use the same two endpoints for the action walk as the linker. Keep the spec
reference in the model, with its original position. Refinement specs and specs
with further settings do not get this exception to handler isolation. -/
def behaviorOf (items : List Item) (es : List ModelEntry) : Check (Option String × List ModelEntry) := do
  let refs := es.filterMap fun | .spec p _ => some (texts p) | _ => none
  if refs.isEmpty then return (none, es)
  let [[name]] := refs | throw "a spec of another file"
  ensure (es.all fun
    | .set k _ _ => !["init", "next", "fairness"].contains k.text
    | .refines .. => false
    | _ => true) "conflicting spec"
  let [s] := items.filterMap (fun
    | .spec s => if s.name.text == name then some s else none
    | _ => none) | throw "a spec of another file"
  ensure (s.entries.length == 2 && s.entries.all fun
    | .set k _ _ => k.text == "init" || k.text == "next"
    | _ => false) "expected init and next in spec"
  return (some name, es ++ s.entries)

/-- What the file declares, as this model reads it. -/
def worldOf (items : List Item) (x : ModelItem) : Check World := do
  let traits := modelTraits items x
  ensure (!traits.isEmpty) "no effect"
  ensure (traits.all fun t => t.keyword == .effect || t.items.any (·.kind == .action)) "a trait that is no effect"
  let effects ← traits.mapM effectOf
  let structs := items.filterMap fun | .struct s => some s | _ => none
  let types := items.filterMap fun | .type t => some t.name.text | _ => none
  ensure (distinct ((traitsOf items).map (·.name.text) ++ structs.map (·.name.text) ++ types)) "a type declared twice"
  let impls := items.filterMap fun
    | .impl i => i.traitPath.bind fun p =>
      if traits.any (fun t => texts p == [t.name.text]) then some (texts p, i.ty.text) else none
    | _ => none
  let handlers := (impls.map (·.2)).eraseDups
  let single := handlers.filter fun h => Nat.beq (impls.countP (·.2 == h)) 1
  ensure (handlers.all fun h => structs.any (·.name.text == h)) "a handler that is no struct"
  ensure x.base.isNone "a model with a base"
  let (behavior, settings) ← behaviorOf items x.entries
  ensure (x.entries.all fun | .refines rs _ => rs.all (isLocal items) | _ => true)
    "a spec of another file"
  let bindings ← bindingsOf x.entries
  ensure (distinct (bindings.map (·.effect))) "an effect bound twice"
  ensure (distinct (bindings.map (·.handler))) "a handler bound twice"
  ensure (effects.all fun e => bindings.any (·.effect == e.name)) "an effect is not bound"
  ensure (bindings.all fun b => effects.any (·.name == b.effect)) "a binding of no effect"
  ensure (bindings.all fun b => Nat.beq (impls.countP (· == ([b.effect], b.handler))) 1) "a binding to no handler"
  let (owner, init) ← pathAt settings "init"
  let (owner', next) ← pathAt settings "next"
  ensure (owner == owner' && init != next) "init and next"
  let some state := structs.find? (·.name.text == owner) | throw "the state is no struct"
  ensure (!handlers.contains owner) "the state is a handler"
  let slots := state.fields.filterMap slotOf
  ensure (slots.all fun s => traits.any fun t =>
    t.name.text == s.effect && (s.key.isNone || t.keyword == .effect)) "a field of no effect"
  let stateFields := state.fields.map (·.name.text)
  ensure (distinct stateFields) "a field declared twice"
  let methods := items.flatMap fun
    | .impl i => if i.ty.text == owner then i.items else []
    | _ => []
  let actions := (methods.filter (·.kind == .action)).map (·.name.text)
  let hasPlain := slots.any fun s => traits.any fun t =>
    t.keyword == .trait && t.name.text == s.effect
  let freeActions := items.filterMap fun
    | .fn f => if f.kind == .action && f.selfParam.isNone then some f.name.text else none
    | _ => none
  let implActions := (items.flatMap fun
    | .impl i => i.items
    | _ => []).filter (·.kind == .action)
  let allActions := (items.flatMap fun
    | .impl i => i.items
    | .fn f => [f]
    | .struct s => s.derived
    | _ => []).filter (·.kind == .action)
  let inhabited := inhabitedDomain items x.entries
  let steps := stepsOf owner items
  return {
    effects, handlers, single, bindings, owner, init, behavior, stateFields, slots, actions, steps
    derived := state.derived.map (·.name.text)
    freeActions, implActions := implActions.map (·.name.text)
    paired := methods.filterMap fun f => match f.kind, f.ret with
      | .action, .mk (.tuple [_, _]) _ => some f.name.text
      | _, _ => none
    dataOnly := fun name =>
      -- Reuse the conservative call graph. Even an indirect read of a
      -- handler requires an intact receiver.
      let outside := observersOf methods [name]
      let data := fun
        | Node.expr (.mk (.field (.mk .selfValue _) f) _) => !slots.any (·.field == f.text)
        | _ => true
      methods.any (·.name.text == name) && methods.all fun f =>
        outside.contains f.name.text || (ofFn f).all (every data deep)
    canFollow := fun name =>
      -- Include all implementations of a method, including wrappers.
      if !hasPlain then true else
      let outside := observersOf allActions [name]
      allActions.any (·.name.text == name) && allActions.all fun f =>
        outside.contains f.name.text || every (noStop inhabited) deep (.expr (.mk (.block f.body) f.span))
    unreferenced := fun name =>
      let nodes := methods.flatMap ofFn ++ settings.flatMap fun
        | .set _ e _ | .const _ e _ => [Node.expr e]
        | _ => []
      let maps := x.entries.flatMap fun
        | .refines rs _ => rs.flatMap fun r => texts r.map
        | _ => []
      !maps.contains name && nodes.all fun node => (references deep node).any fun ns => !ns.contains name
    traits := traitsOf items
    plainImpls := impls.filterMap fun
      | ([t], h) => if single.contains h && traits.any (fun x => x.name.text == t && x.keyword == .trait)
          then some (h, t) else none
      | _ => none
    unselected := impls.filterMap fun
      | ([t], h) => do
        guard (single.contains h && traits.any fun x => x.name.text == t && x.keyword == .effect)
        let b ← bindings.find? (·.effect == t)
        guard (h != b.handler && single.contains b.handler)
        -- Rust's file-local carrier check recognizes concrete bindings anywhere in
        -- the file. A module imported as a unit has no client binding in that file.
        -- Import.nameOf qualifies each declaration there with the module path.
        let moduleOf := fun (x : String) => x.toList.reverse.dropWhile (· != ':')
        let path := moduleOf t
        let imported := !path.isEmpty && moduleOf h == path && moduleOf b.handler == path
        guard (imported || items.any fun
          | .model m => m.entries.any fun e => e.handler?.any fun (i, y) => i.text == t && y.text == h
          | _ => false)
        return (h, b.handler)
      | _ => none
    observers := observersOf methods (actions ++ steps)
    unused := unusedActions methods settings
    dormant := dormantOf items owner handlers
    inhabited }

/-! ## The substitution -/

/-- The name of the pair that an operation returns. No source can write it. -/
def pairName : String := "?t"

def World.place (w : World) (effect : String) : String := (w.handler? effect).getD effect

/-- State fields and constant annotations are read eagerly. Resolve a bound
instance also inside collection and tuple types. Leave unknown types to the reader. -/
def World.fieldType (w : World) : Nat → TypeExpr → TypeExpr
  | 0, t => t
  | n + 1, .mk (.path p ts) s => .mk (.path p (ts.map (w.fieldType n))) s
  | n + 1, .mk (.tuple ts) s => .mk (.tuple (ts.map (w.fieldType n))) s
  | _ + 1, t@(.mk (.anyTrait ⟨[x], a⟩ []) s) =>
    match w.handler? x.text with
    | some h => .mk (.path ⟨[{ x with text := h }], a⟩ []) s
    | none => t
  | _ + 1, t => t

/-- `I::new(..)` becomes `H::new(..)`. -/
def World.maker (w : World) : Expr → Expr
  | .mk (.call (.mk (.path ⟨[i, c], a⟩) b) xs) s =>
    .mk (.call (.mk (.path ⟨[{ i with text := w.place i.text }, c], a⟩) b) xs) s
  | e => e

def World.returnsPair (w : World) (op : String) : Bool :=
  w.paired.contains op || w.effects.any fun e => (w.op? e.name op).any (·.pair)

/-- An action's result binds one name. So `let (h, r) = x.op(..);` binds the pair, and then takes it apart
with a match that covers every pair. -/
def World.stmt (w : World) : Stmt → List Stmt
  | .let_ p t e s =>
    let whole := [Stmt.let_ p t (w.maker e) s]
    match p, e with
    | .mk (.tuple _) a, .mk (.method _ m _) _ => if w.returnsPair m.text then
        [.let_ (.mk (.path ⟨[⟨pairName, a⟩], a⟩) a) t e s,
         .let_ p none (.mk (.path ⟨[⟨pairName, a⟩], a⟩) a) s] else whole
    | _, _ => whole
  | s => [s]

def World.tail (w : World) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, .mk k s =>
    let block := fun
      | Block.mk ss e a => Block.mk (ss.flatMap w.stmt) (w.tail n e) a
    .mk (match k with
      | .struct p ts fs none =>
        -- finish admitted a call in a slot only for a plain trait function in init.
        .struct p ts (fs.map fun (f, v) =>
          (f, if (w.slot? f.text).isSome then v.map w.maker else v)) none
      | .block b => .block (block b)
      | .if_ c t e => .if_ c (block t) (e.map (w.tail n))
      | .match_ e as => .match_ e (as.map fun | .mk p b a => .mk p (w.tail n b) a)
      | .any bs (.arms es) => .any bs (.arms (es.map (w.tail n)))
      | .any bs (.block b) => .any bs (.block (block b))
      | k => k) s

def World.body (w : World) (f : FnItem) : FnItem :=
  match f.kind, f.body with
  | .action, .mk ss e a => { f with body := .mk (ss.flatMap w.stmt) (w.tail deep e) a }
  | .fn, _ => f

/-- What becomes of a declaration. An effect goes, since the handlers now stand in its place. A handler that this
model does not bind stays as well, and no step reaches it. The linker of a file with specs reads no
`impl I for H`, so that one also stops being about the effect. -/
def World.image (w : World) (m : String) : Item → Option Item
  | .trait _ => none
  | .const c => some (.const { c with ty := w.fieldType deep c.ty })
  | .struct s => some <| .struct <| if s.name.text == w.owner then
      { s with fields := s.fields.map fun f => { f with ty := w.fieldType deep f.ty } } else s
  | .impl i => some <| .impl <|
    if i.ty.text == w.owner then { i with traitPath := none, items := i.items.map w.body }
    else match i.traitPath with
      | some p => if w.bindings.any (fun b => texts p == [b.effect] && i.ty.text == b.handler) ||
          w.single.contains i.ty.text then
          { i with traitPath := none } else i
      | none => i
  | .model x => some <| .model <| if x.name.text == m then
      { x with entries := x.entries.filter (!isBinding ·) } else x
  | x => some x

/-- The normal form of a model, with what it was made from. -/
structure Normal where
  /-- The file as the graph names it. -/
  path : String
  owner : String
  init : String
  bindings : List Binding
  effects : List Effect
  /-- The entries of the normal model, and the place in the source of each. -/
  entries : List ModelEntry
  kept : List Nat
  graph : Graph

def keptOf (es : List ModelEntry) : List Nat := (es.zipIdx.filter (!isBinding ·.1)).map (·.2)

def modelsOf (m : String) (items : List Item) : List ModelItem :=
  items.filterMap fun | .model x => if x.name.text == m then some x else none | _ => none

def normalize (g : Graph) (m : String) : Check Normal := do
  let [f] := g.files | throw "effects in several files"
  let [x] := modelsOf m f.ast.items | throw "no such model"
  let w ← worldOf f.ast.items x
  checkAll (w.item (traitsOf f.ast.items)) f.ast.items
  return {
    path := f.path, owner := w.owner, init := w.init, bindings := w.bindings, effects := w.effects
    entries := x.entries.filter (!isBinding ·), kept := keptOf x.entries
    graph := { g with files := [{ f with ast := ⟨f.ast.items.filterMap (w.image m)⟩ }] } }

end F0.V11.Handle
