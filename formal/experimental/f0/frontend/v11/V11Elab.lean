import V11Core
import V11FloatLiteral

/-!
# From linked source to the typed core

One pass resolves names, checks types and fixes every `Nat` boundary. It never evaluates a
state, so an ill-typed, non-exhaustive or unsupported construct is refused before exploration
and cannot stand in for a fault. Types follow the Rust lowering: ranges and `Nat` are integers
wherever they are read, and a value stored where the declared type says `Nat` is checked there.
-/

namespace F0.V11
open Surface
open SourceSem (Gap)

abbrev M := Except Gap

def no {α} (why : String) (s : Span) : M α := .error (.construct why s)

inductive Decl where
  | atoms (labels : List String)
  | struct (fields : List FieldDecl)
  | variant (ctors : List CtorDecl)

/-- A function or action, with the type its `impl` block is for (empty outside one). -/
structure Callable where
  owner : String
  item : FnItem

structure Env where
  decls : List (String × Decl)
  aliases : List (String × TypeExpr)
  genericAliases : List (String × List String × TypeExpr) := []
  consts : List (String × Ty × V) := []
  /-- Constants without a scalar value, including function literals. Never fall through to another lookup. -/
  waiting : List String := []
  /-- Only the values that a model gives to constants can name its atoms. -/
  modelValue : Bool := false
  /-- In code that the program does not reach, the parameters that hold a function. `Bounds.held` reads each as a free
  function, so nothing else may answer to its name. -/
  held : List String := []
  funcs : List Callable
  acts : List Callable
  /-- Only methods declared by a derived field admit field syntax (F0012). -/
  derived : List (String × String) := []
  owner : String := ""
  /-- Declarations whose values `cmp` does not order as the engine does. See `disordered`. -/
  disordered : List Nat := []
  /-- The source declares `Result`, `Ok` or `Err`. Do not use the built-in `Result`. -/
  ownResult : Bool := false
  /-- The source alias owns the name `Char`, including in qualified calls. -/
  ownChar : Bool := false
  /-- Type annotations named `Rational` denote the source struct in this environment. -/
  ownRational : Bool := false
  /-- Use the current declarations, including any relabeled atoms. The evaluator
  uses the earlier environment for calls so a helper cannot request itself. -/
  boundCall : List (String × Decl) → Expr → M Int := fun _ => fun | .mk _ s => no "range bound" s

abbrev Locals := List (String × Ty)

def position (p : String → Bool) : List String → Option Nat
  | [] => none
  | x :: xs => if p x then some 0 else (position p xs).map (· + 1)

def lookup {α} (x : String) : List (String × α) → Option α
  | [] => none
  | (y, a) :: rest => if x == y then some a else lookup x rest

/-! ## Types -/

def Ty.integral : Ty → Bool
  | .int | .nat | .range _ _ => true
  | _ => false

def isame (a b : Int) : Bool := match icmp a b with | .eq => true | _ => false

/-- How deep a type or a pattern may nest: as deep as the engine lets an expression (`MAX_EXPR_DEPTH` in
`spock_syntax/src/parser.rs`). Past it the source is refused. `patDepth` and `typeDepth` are more than this. -/
def depth : Nat := 12000

/-- One type, with no conversion between the integer types. -/
def sameTy : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | n + 1, a, b => match a, b with
    | .never, .never | .bool, .bool | .int, .int | .nat, .nat | .rat, .rat => true
    | .range a b, .range c d => isame a c && isame b d
    | .bits s w, .bits s' w' => s == s' && Nat.beq w w'
    | .char, .char | .text, .text => true
    | .float w, .float w' => Nat.beq w w'
    | .data i, .data j => Nat.beq i j
    | .opt a, .opt b | .set a, .set b | .seq a, .seq b => sameTy n a b
    | .res a b, .res c d | .map a b, .map c d => sameTy n a c && sameTy n b d
    | .tuple as, .tuple bs =>
      Nat.beq as.length bs.length && (as.zip bs).all fun (a, b) => sameTy n a b
    | _, _ => false

/-- The common type of two uses, or nothing if they cannot meet. Different integer types meet
at `Int`. Like Spock's `compatible`, `Result` is invariant in both parameters. -/
def unify : Nat → Ty → Ty → Option Ty
  | 0, _, _ => none
  | n + 1, a, b => match a, b with
    | .never, t | t, .never => some t
    | .bool, .bool => some .bool
    | .rat, .rat => some .rat
    | .char, .char => some .char
    | .text, .text => some .text
    | .float w, .float w' => if Nat.beq w w' then some (.float w) else none
    | .nat, .nat => some .nat
    | .range a b, .range c d => some (if isame a c && isame b d then .range a b else .int)
    | .bits s w, .bits s' w' => if s == s' && w == w' then some (.bits s w) else none
    | .data i, .data j => if i == j then some (.data i) else none
    | .opt a, .opt b => (unify n a b).map .opt
    | .res t e, .res t' e' => if sameTy n t t' && sameTy n e e' then some (.res t e) else none
    | .set a, .set b => (unify n a b).map .set
    | .seq a, .seq b => (unify n a b).map .seq
    | .map k v, .map k' v' => do pure (.map (← unify n k k') (← unify n v v'))
    | .tuple as, .tuple bs =>
      if as.length == bs.length then
        ((as.zip bs).mapM fun (a, b) => unify n a b).map .tuple
      else none
    | a, b => if a.integral && b.integral then some .int else none

def anyIn (p : Ty → Bool) : Nat → Ty → Bool
  | 0, _ => true
  | n + 1, t => p t || match t with
    | .opt t | .set t | .seq t => anyIn p n t
    | .map k v | .res k v => anyIn p n k || anyIn p n v
    | .tuple ts => ts.any (anyIn p n)
    | _ => false

def Ty.hasNat (t : Ty) : Bool := anyIn (fun | .nat => true | _ => false) depth t

/-- Nothing in the type is still open. -/
def Ty.decided (t : Ty) : Bool := !anyIn (fun | .never => true | _ => false) depth t

/-- What a sibling is read against when an earlier one has this type: `Nat` widens to `Int`, so
that `if c { n } else { -1 }` is an `Int`. -/
def sibling : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => match t with
    | .nat => .int
    | .opt t => .opt (sibling n t)
    | .set t => .set (sibling n t)
    | .seq t => .seq (sibling n t)
    | .map k v => .map (sibling n k) (sibling n v)
    | .tuple ts => .tuple (ts.map (sibling n))
    | t => t

/-- What a value is read against when it is only looked up in a collection of `t`. A negative
`Int` is absent from a set of `Nat`s. Inside a compound type it still crosses the boundary. -/
def probe : Ty → Ty
  | .nat => .int
  | .set .nat => .set .int
  | t => t

/-- `needs_coerce`: the value has to be rebuilt, or an integer checked. -/
def Ty.rebuilt : Nat → Ty → Ty → Bool
  | 0, _, _ => true
  | n + 1, a, b => !sameTy depth a b && match a, b with
    | a, .nat => a.integral
    | .opt _, .opt _ => true
    | .set a, .set b | .seq a, .seq b => Ty.rebuilt n a b
    | .map k v, .map k' v' => Ty.rebuilt n k k' || Ty.rebuilt n v v'
    | .tuple as, .tuple bs => Nat.beq as.length bs.length && (as.zip bs).any fun (a, b) => Ty.rebuilt n a b
    | _, _ => false

/-- `compatible`: a value of the first type goes where the second is expected. -/
def Ty.fits : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | n + 1, a, b => sameTy depth a b || match a, b with
    | .never, _ => true
    | .opt a, .opt b | .set a, .set b => Ty.fits n a b
    | .seq a, .seq b => Ty.fits n a b && !Ty.rebuilt n a b
    | .map k v, .map k' v' => Ty.fits n k k' && !Ty.rebuilt n k k' && Ty.fits n v v'
    | .tuple as, .tuple bs => Nat.beq as.length bs.length && (as.zip bs).all fun (a, b) => Ty.fits n a b
    | a, b => a.integral && b.integral

/-- A callback parameter and what the callback is applied to. Spock checks only that the declared type fits
the actual one, and then converts the other way. It leaves the elements of a sequence and the keys of a map
unchecked there, which no term of this core says. So both ways must fit, and the conversion is the usual one. -/
def Ty.meets (declared actual : Ty) : Bool := Ty.fits depth declared actual && Ty.fits depth actual declared

/-- The type of a construct that Spock gives the type its context wants, such as a literal or a `match`. An
integer that nobody has stored as the wanted `Nat` yet keeps its own type, so that whoever wants it does. -/
def Ty.expected (want have_ : Ty) : Ty := match want with
  | .nat => have_
  | want => if want.decided then want else have_

/-- Closed, named arguments only. Source identifiers cannot contain the delimiters.
Self and parameters of a generic alias need substitution before a lookup. -/
def instanceName (owner : String) (args : List String) : String :=
  owner ++ "<" ++ String.intercalate "," args ++ ">"

def dataArgs (args : List TypeExpr) : Option (List String) :=
  args.mapM fun
    | .mk (.path ⟨[x], _⟩ []) _ => if x.text == "Self" then none else some x.text
    | _ => none

def dataName (owner : String) (args : List TypeExpr) : Option String :=
  (dataArgs args).map (instanceName owner)

/-- Does a declared type hold a value that `cmp` orders in its own way, also through
declarations and aliases? Skip a name already being checked. Treat unread types as unordered. -/
def disordered (env : Env) : Nat → List String → TypeExpr → Bool
  | 0, _, _ => true
  | n + 1, seen, .mk k _ =>
    let go := disordered env n
    match k with
    | .path ⟨[x], _⟩ ts =>
      let name := if ts.isEmpty then x.text else (dataName x.text ts).getD x.text
      ts.any (go seen) ||
      (!seen.contains name &&
        let seen := name :: seen
        match lookup name env.decls, lookup x.text env.aliases with
        | some (.struct fs), _ => fs.any (go seen ·.ty)
        | some (.variant cs), _ => cs.any fun c => match c.payload with
          | .none => false
          | .positional ts => ts.any (go seen)
          | .named fs => fs.any (go seen ·.ty)
        | some (.atoms _), _ => false
        | none, some t => go seen t
        | none, none => (lookup x.text env.genericAliases).any fun (_, body) => go seen body)
    | .tuple ts => ts.any (go seen)
    | .range .. => false
    | _ => true

def disorderedDecls (env : Env) : List Nat :=
  env.decls.zipIdx.filterMap fun ((x, _), i) =>
    if disordered env depth [] (.mk (.path ⟨[⟨x, default⟩], default⟩ []) default) then some i
    else none

/-- A choice or a fault under a quantifier can depend on iteration order.
Strings compare by scalar. For rationals and floats see `ratTag_lt` and
`Ieee.cmp_toV`. Refuse declarations whose order we cannot determine. -/
def ordered (env : Env) (t : Ty) : Bool :=
  !anyIn (fun
    | .data i => env.disordered.contains i
    | _ => false) depth t

def setOf (env : Env) (t : Ty) (s : Span) : M Ty :=
  if ordered env t then pure (.set t) else no "unordered element" s

def mapOf (env : Env) (k v : Ty) (s : Span) : M Ty :=
  if ordered env k then pure (.map k v) else no "unordered element" s

/-- Use a value where `want` is declared. -/
def coerce (want have_ : Ty) (c : Core) (s : Span) : M Core :=
  match unify depth want have_ with
  | none => no "type mismatch" s
  | some _ =>
    if !want.hasNat then pure c else
    match want, have_, c with
    | .nat, .nat, _ => pure c
    | .nat, _, .lit (.int z) => if isNeg z then pure (.store want c) else pure c
    | _, _, _ => pure (.store want c)

/-- The type of a value read where `want` is written, as Spock's `expr` leaves it. The value keeps its own type
unless the conversion rebuilds it. So `let x: Int = n` gives a `Nat` if `n` is one, and `x` has the methods of
`Nat`. -/
def Ty.settle (want have_ : Ty) (s : Span) : M Ty := do
  let some t := unify depth want have_ | no "type mismatch" s
  if !want.decided then return t
  if !have_.decided then return want
  unless Ty.fits depth have_ want do no "type mismatch" s
  return if Ty.rebuilt depth have_ want then want else have_

/-- What a declared type may call in a range bound: nothing. Spock lowers the fields, constructors and aliases before
it knows a function, and a signature before the functions after it. -/
def noCall : List (String × Decl) → Expr → M Int := fun _ => fun | .mk _ s => no "range bound" s

/-- The environment in which a declared type is read. -/
def Env.declared (env : Env) : Env := { env with boundCall := noCall }

/-- An integer over literals, evaluated constants and closed calls, for a range bound. Spock evaluates each bound as a
constant, so every operand and every result on the way must fit in 64 signed bits, not only the last one. -/
def bound (env : Env) : Nat → Expr → M Int
  | 0, _ => .error .fuel
  | n + 1, .mk k s => do
    let z ← match k with
      | .int z => pure z
      | .path ⟨[x], _⟩ => match lookup x.text env.consts with
        | some (t, .int z) => if t.integral then pure z else no "range bound type" s
        | _ => throw (.name x.text)
      | .call .. => env.boundCall env.decls (.mk k s)
      | .unary .neg e => do pure (-(← bound env n e))
      | .binary .add a b => do pure ((← bound env n a) + (← bound env n b))
      | .binary .sub a b => do pure ((← bound env n a) - (← bound env n b))
      | .binary .mul a b => do pure ((← bound env n a) * (← bound env n b))
      | _ => no "range bound" s
    if ile (lowest true 64) z && ile z (highest true 64) then pure z else no "range bound overflow" s

def fixedWidth : String → Option (Bool × Nat)
  | "u8" => some (false, 8) | "u16" => some (false, 16)
  | "u32" => some (false, 32) | "u64" => some (false, 64)
  | "i8" => some (true, 8) | "i16" => some (true, 16)
  | "i32" => some (true, 32) | "i64" => some (true, 64)
  | _ => none

def declAt (env : Env) (x : String) : Option Nat := position (· == x) (env.decls.map (·.1))

/-- Resolve arguments in the caller, then read each alias body with only its own parameters.
Removing that alias while reading its body rejects cycles but permits nested uses in arguments. -/
def resolveType (env : Env) (params : List (String × Ty)) : Nat → TypeExpr → M Ty
  | 0, _ => .error .fuel
  | n + 1, .mk k s => match k with
    | .path ⟨[x], _⟩ [] => do
      -- As in Spock's ty_inner, a parameter hides every type of its name, also a built-in one.
      if let some t := lookup x.text params then return t
      -- Spock reads an integer width before consulting local type declarations.
      if let some (sg, w) := fixedWidth x.text then return .bits sg w
      let name := if x.text == "Self" then env.owner else x.text
      match declAt env name, lookup name env.aliases with
      | some i, _ => pure (.data i)
      | none, some t => do
        let ty ← resolveType { env.declared with owner := "" } [] n t
        -- Named range domains must stay inhabited, including when a model
        -- constant sets an endpoint. Inline bounds can still describe an empty set.
        if let .range lo hi := ty then
          unless ile lo hi do no "empty range" s
        return ty
      | none, none => match name with
        | "Bool" => pure .bool
        | "Int" => pure .int
        | "Nat" => pure .nat
        | "Rational" => pure .rat
        | "Char" => pure .char
        | "String" => pure .text
        | "f8" => pure (.float 8)
        | "f16" => pure (.float 16)
        | "f32" => pure (.float 32)
        | "f64" => pure (.float 64)
        | _ => no "type" s
    | .path ⟨[x], _⟩ args => do
      let ts ← args.mapM (resolveType env params n)
      -- With arguments, `Self` is neither the receiver nor a type that the source can declare here.
      if x.text == "Self" then no "type" s
      if let some (names, body) := lookup x.text env.genericAliases then
        unless names.length == ts.length do no "type alias arity" s
        let remaining := env.genericAliases.filter (·.1 != x.text)
        return ← resolveType { env.declared with owner := "", genericAliases := remaining } (names.zip ts) n body
      match x.text, ts with
      | "Set", [t] => setOf env t s
      | "Seq", [t] => pure (.seq t)
      | "Option", [t] => pure (.opt t)
      | "Result", [k, v] =>
        if env.ownResult then no "reserved name" s else pure (.res k v)
      | "Map", [k, v] => mapOf env k v s
      | _, _ => do
        unless params.isEmpty do no "type" s
        let some i := (dataName x.text args).bind (declAt env) | no "type" s
        pure (.data i)
    | .tuple ts => .tuple <$> ts.mapM (resolveType env params n)
    | .range a b inc => do
      let lo ← bound env n a
      let hi ← bound env n b
      -- Both written bounds must load. Only the implicit predecessor of the least
      -- Int needs a different representation, as in Spock's empty_before_min.
      if !inc && isame hi (lowest true 64) then pure (.range 1 0)
      else pure (.range lo (if inc then hi else hi - 1))
    | _ => no "type" s

def typeOf (env : Env) : Nat → TypeExpr → M Ty := resolveType env []

/-- The declaration in front of `{ .. }`. Spock follows no alias there. `Self` is the receiver, so outside an `impl`
it names no declaration, even beside a `type Self`. -/
def declNamed (env : Env) (x : String) : Option Nat := declAt env (if x == "Self" then env.owner else x)

/-- The struct or variant in front of a member, as in `Color::Red`. `Self` is the receiver only where it stands alone.
Before a member it is a type of that name, like any other name. -/
def qualifier (env : Env) (x : String) : Option Nat :=
  match declAt env x, lookup x env.aliases with
  | some i, _ => some i
  | none, some t => match typeOf { env.declared with owner := "" } depth t with | .ok (.data i) => some i | _ => none
  | none, none => none

def decl (env : Env) (i : Nat) : M Decl :=
  match nth env.decls i with | some (_, d) => pure d | none => .error (.frame "declaration")

def fieldTypes (env : Env) (fs : List FieldDecl) : M (List (String × Ty)) :=
  fs.mapM fun f => do pure (f.name.text, ← typeOf env.declared depth f.ty)

/-- The struct in front of `{ .. }`, in a literal or a pattern. -/
def structNamed (env : Env) (p : Path) : Option Nat := match p.segments with
  | [x] => declNamed env x.text
  | _ => none

/-- Constructor argument types, with names where the payload has them. -/
def payload (env : Env) : Payload → M (List (String × Ty))
  | .none => pure []
  | .positional ts => ts.mapM fun t => do pure ("", ← typeOf env.declared depth t)
  | .named fs => fieldTypes env fs

def signature (env : Env) (i : Nat) : M (List (List (String × Ty))) := do
  match ← decl env i with
  | .atoms ls => pure (ls.map fun _ => [])
  | .struct fs => pure [← fieldTypes env fs]
  | .variant cs => cs.mapM (payload env ·.payload)

/-! ## The elements of a type -/

/-- The most values of a type that the engine lists: `MAX_ELEMENTS` in `spock_engine/src/rt.rs`. -/
def mostValues : Nat := 16777216

/-- The number of values of a type, or a gap where the engine refuses to list them (`values_of` and `product` in
`spock_engine/src/compile.rs`): a range, a product or the maps past `mostValues`, and the sets of more than 20 values. -/
def size (env : Env) : Nat → Ty → M Nat
  | 0, _ => .error .fuel
  | n + 1, t => do
    let cap := fun k => if Nat.ble k mostValues then pure k else throw (.frame "binder budget")
    let many := fun (ts : List Ty) => do cap ((← ts.mapM (size env n)).foldl (· * ·) 1)
    match t with
    | .bool => pure 2
    | .range a b => cap (b + 1 - a).toNat
    | .opt t => do pure (1 + (← size env n t))
    | .tuple ts => many ts
    | .data i => (← signature env i).foldlM (fun acc ts => do pure (acc + (← many (ts.map (·.2))))) 0
    | .set t => do
      let k ← size env n t
      if Nat.ble k 20 then pure (2 ^ k) else throw (.frame "binder budget")
    | .map k v => do
      let k ← size env n k
      let v ← size env n v
      -- Two choices for a key or more, so that no large power is ever taken.
      if Nat.beq v 0 then pure 1 else
      if Nat.ble k 24 then cap ((v + 1) ^ k) else throw (.frame "binder budget")
    | _ => throw (.frame "binder type")

/-- The maps with `n` of the keys, each with one of the values, in the order of map values. -/
def someMaps (vs : List V) : Nat → List V → List (List V)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | n + 1, k :: ks => (vs.flatMap fun v => (someMaps vs n ks).map (pairOf k v :: ·)) ++ someMaps vs (n + 1) ks

/-- Every element, in the order of values. -/
def elementsOf (env : Env) : Nat → Ty → M (List V)
  | 0, _ => .error .fuel
  | n + 1, t => do
    let many := fun (ts : List Ty) => do pure (product (← ts.mapM (elementsOf env n)))
    match t with
    | .bool => pure [.bool false, .bool true]
    | .range a b => pure ((List.range (b + 1 - a).toNat).map fun k => .int (a + Int.ofNat k))
    | .opt t => do pure (.con 0 [] :: (← elementsOf env n t).map fun v => .con 1 [v])
    | .tuple ts => do pure ((← many ts).map (V.con 0))
    | .data i => do
      let rows ← (← signature env i).zipIdx.mapM fun (ts, i) => do
        pure ((← many (ts.map (·.2))).map (V.con i))
      pure rows.flatten
    | .set t => do pure (subsets (← elementsOf env n t))
    -- A map of this type need not have every key.
    | .map k v => do
      let ks ← elementsOf env n k
      let vs ← elementsOf env n v
      pure ((List.range (ks.length + 1)).flatMap fun n => (someMaps vs n ks).map V.list)
    | _ => throw (.frame "binder type")

def domainOf (env : Env) (t : Ty) : M Core := do
  let _ ← size env depth t
  pure (.lit (.list (← elementsOf env depth t)))

/-- The parser reads `-` before a float or fixed-width literal as part of it. -/
def unsignedText (raw : String) : Bool × String := match raw.toList with
  | '-' :: cs => (true, String.ofList cs)
  | _ => (false, raw)

/-- As in the bit-vector codec, a separator consumes the preceding digit
and requires another digit before the suffix or another separator. -/
private def fixedDigits : List Char → Nat → Bool → Option (Nat × List Char)
  | [], _, _ => none
  | c :: cs, n, prevDigit =>
    if c.isDigit then fixedDigits cs (10 * n + (c.toNat - '0'.toNat)) true
    else if !prevDigit then none
    else if c == '_' then fixedDigits cs n false
    else some (n, c :: cs)

/-- Expressions and patterns use the same literal. Apply the sign before checking
the bounds so that the minimum signed value fits at its declared width. -/
def fixedLit (raw : String) (s : Span) : M (V × Ty) := do
  let (negative, body) := unsignedText raw
  let some (n, suffix) := fixedDigits body.toList 0 false | no "literal" s
  let some (sg, w) := fixedWidth (String.ofList suffix) | no "literal" s
  let z := if negative then -Int.ofNat n else Int.ofNat n
  let .ok v := fit sg w z | no "literal" s
  return (v, .bits sg w)

/-- Spock removes trailing fractional zeros before checking the scale and
the magnitude. Integer zeros still count towards the magnitude. -/
private def trimFraction : Nat → Nat → Nat × Nat
  | 0, n => (n, 0)
  | k + 1, n => if Nat.beq (n % 10) 0 then trimFraction k (n / 10) else (n, k + 1)

/-- Read a decimal in a Rational context exactly, without rounding through a float. -/
def decimal (raw : String) (s : Span) : M (Core × Ty) := do
  let (negative, body) := unsignedText raw
  let some (whole, _, rest) := Ieee.someDigits body.toList 0 | no "literal" s
  let some (n, places, rest) := (match rest with
    | '.' :: cs => Ieee.someDigits cs whole
    | _ => some (whole, 0, rest)) | no "literal" s
  let some (exponent, []) := Ieee.exponent rest | no "literal" s
  if Nat.beq places 0 && exponent.isNone then no "literal" s
  let e := exponent.getD 0
  let .ok _ := fit true 32 e | no "literal" s
  if Nat.beq n 0 then return (.lit (ratValue 0 1), .rat)
  let (n, places) := trimFraction places n
  let scale := e - Int.ofNat places
  -- Rational::parse_decimal forms the magnitude and power of ten in i128.
  -- Check before exponentiating, even for a very large negative exponent.
  unless Nat.ble scale.natAbs 38 do no "literal" s
  let .ok _ := fit true 128 (Int.ofNat n) | no "literal" s
  let num := (if negative then -Int.ofNat n else Int.ofNat n) * 10 ^ scale.toNat
  let .ok v := ratMk num (10 ^ (-scale).toNat) | no "literal" s
  return (.lit v, .rat)

/-- A float literal, rounded once. A suffix says its type, then the expected type, else it is `f64`. A
suffix that is not the expected type is a type mismatch where the literal is used. -/
def floatLit (raw : String) (want : Option Nat) (s : Span) : M (Core × Ty) :=
  let (negative, raw) := unsignedText raw
  match Ieee.literal (want.bind floatWidth) raw with
  | .ok (w, b) => pure (.lit (Ieee.toV w (if negative then Ieee.neg w b else b)), .float w.bits)
  | .error .syntax => no "literal" s

/-! ## Patterns -/

def spreadOr : Nat → Pat → List Pat
  | 0, p => [p]
  | n + 1, p => match p with | .or ps => ps.flatMap (spreadOr n) | p => [p]

/-- Do the rows cover every tuple of values of these types? The usual matrix argument: split
the first column by its type's constructors, or by its default rows when it has no finite
set of constructors. -/
def covers (env : Env) : Nat → List Ty → List (List Pat) → M Bool
  | 0, _, _ => .error .fuel
  | _ + 1, _, [] => pure false
  | _ + 1, [], _ :: _ => pure true
  | n + 1, t :: ts, rows => do
    let rows := rows.flatMap fun
      | p :: ps => (spreadOr depth p).map (· :: ps)
      | [] => []
    -- A column of binders and wildcards cannot distinguish rows. Splitting it would
    -- unfold a recursive type forever, e.g. a closure holding another of its own type.
    if !rows.isEmpty && rows.all (fun | .wild :: _ | .bind :: _ => true | _ => false) then
      return ← covers env n ts (rows.map List.tail)
    let split := fun (sig : List (List Ty)) =>
      sig.zipIdx.foldlM (init := true) fun ok (args, i) => do
        if !ok then pure false else
        covers env n (args ++ ts) (rows.filterMap fun
          | .con j ps :: rest => if Nat.beq i j then some (ps ++ rest) else none
          | .wild :: rest | .bind :: rest => some (args.map (fun _ => Pat.wild) ++ rest)
          | _ => none)
    match t with
    | .bool => [true, false].foldlM (init := true) fun ok b => do
      if !ok then pure false else
      covers env n ts (rows.filterMap fun
        | .lit (.bool c) :: rest => if b == c then some rest else none
        | .wild :: rest | .bind :: rest => some rest
        | _ => none)
    | .opt t => split [[], [t]]
    | .res t e => split [[t], [e]]
    | .tuple us => split [us]
    | .data i => do split ((← signature env i).map (·.map (·.2)))
    | _ => covers env n ts (rows.filterMap fun
        | .wild :: rest | .bind :: rest => some rest
        | _ => none)

def exhaustive (env : Env) (t : Ty) (ps : List Pat) (s : Span) : M Unit := do
  unless ← covers env budget [t] (ps.map ([·])) do no "match is not exhaustive" s

/-- The names that Spock's `resolve_ctor` reads by the expected type alone. -/
def optionName (x : String) : Bool := x == "Some" || x == "None"

/-- A constructor by name: the expected type's own, else the only one of that name. A bare
`Some` or `None` is only ever the expected type's own. -/
def ctorNamed (env : Env) (hint : Option Ty) (x : String) : Option (Nat × Nat × Payload) :=
  let at_ := fun (i : Nat) (d : Decl) => match d with
    | .variant cs => (position (· == x) (cs.map (·.name.text))).bind fun j =>
        (nth cs j).map fun c => (i, j, c.payload)
    | _ => none
  let own := match hint with
    | some (.data i) => (nth env.decls i).bind fun (_, d) => at_ i d
    | _ => none
  match own with
  | some r => some r
  | none => if optionName x then none else
    -- A constructor with no expected type must not borrow the arguments
    -- of an unrelated use of the generic declaration.
    match env.decls.zipIdx.filterMap fun ((name, d), i) =>
      if name.toList.contains '<' then none else at_ i d with
    | [r] => some r
    | _ => none

def ctorPath (env : Env) (hint : Option Ty) (p : Path) : Option (Nat × Nat × Payload) :=
  match p.segments with
  | [x] => ctorNamed env hint x.text
  | [t, x] => (qualifier env t.text).bind fun i =>
    match ctorNamed env (some (.data i)) x.text with
    | some (j, r) => if i == j then some (j, r) else none
    | none => none
  | _ => none

/-- Alternatives bind the same names at exactly the same types. With `Nat` against `Int`, one
arm body would read an unchecked `Int` as a `Nat`. -/
def sameNames : Locals → Locals → Bool
  | [], [] => true
  | (x, t) :: xs, (y, u) :: ys => x == y && sameTy depth t u && sameNames xs ys
  | _, _ => false

def distinct : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

/-- Has a linker put a file in front of the name? A `#` of the source can only stand first. -/
def qualified (x : String) : Bool := (x.toList.drop 1).any fun c => c == '#' || c == ':'

/-- Taking a ghost field `#x` apart binds `x`. The engine refuses ghost fields. -/
def bare (x : String) : String :=
  match x.toList with | '#' :: cs => String.ofList cs | _ => x

/-- Exhaustiveness sees the original pattern. If an alternative binds out of order,
match the adapted value instead, so that the same local slots work for every branch. -/
structure MatchPat where
  shape : Pat
  test : Pat
  adapt : Option (Core → Core) := none

def MatchPat.plain (p : Pat) : MatchPat := { shape := p, test := p }

def MatchPat.input (p : MatchPat) (e : Core) : Core :=
  match p.adapt with
  | none => e
  | some f => f e

/-- Adapt only the fields of a matching constructor. The last field bound is local zero. -/
def MatchPat.con (tag : Nat) (ps : List MatchPat) : MatchPat :=
  let shape := Pat.con tag (ps.map (·.shape))
  if ps.all (·.adapt.isNone) then .plain shape else
  let fields := ps.reverse.zipIdx.reverse.map fun (p, i) => p.input (.var i)
  { shape, test := .con tag (ps.map (·.test))
    adapt := some fun e => .match_ e [
      (.con tag (ps.map fun _ => .bind), none, .con tag fields),
      (.bind, none, .var 0)] }

/-- Evaluate the scrutinee once. Each adapted arm tests its own field of the tuple.
Only pattern matching and repacking happen here, never guards or arm bodies. -/
def prepareArms {α} (e : Core) (rows : List (MatchPat × α)) : Core × List (Pat × α) := Id.run do
  if rows.all (·.1.adapt.isNone) then
    return (e, rows.map fun (p, a) => (p.test, a))
  let inputs := Core.var 0 :: rows.filterMap fun (p, _) => p.adapt.map (· (.var 0))
  let mut next := 1
  let mut arms := []
  for (p, a) in rows do
    let i := if p.adapt.isSome then next else 0
    if p.adapt.isSome then next := next + 1
    let pats := (List.replicate inputs.length Pat.wild).set i p.test
    arms := (Pat.con 0 pats, a) :: arms
  return (.let_ e (.con 0 inputs), arms.reverse)

/-- The first successful alternative supplies the values in the first alternative's
name order. A failed guard then proceeds to the next arm, never another alternative. -/
def alternatives (rs : List (MatchPat × Locals)) (s : Span) : M (MatchPat × Locals) := do
  let (_, bs) :: rest := rs | no "empty alternative" s
  let shape := Pat.or (rs.map (·.1.shape))
  if rest.all (sameNames bs ·.2) && rs.all (·.1.adapt.isNone) then
    return (.plain shape, bs)
  unless distinct (bs.map (·.1)) do no "repeated name" s
  let rows : List (MatchPat × Option Core × Core) ← rs.mapM fun (p, xs) => do
    unless xs.length == bs.length do no "alternatives bind different names" s
    let slots := xs.reverse.zipIdx
    let values ← bs.mapM fun (x, t) => do
      let some ((_, u), i) := slots.find? (·.1.1 == x) | no "alternatives bind different names" s
      unless sameTy depth t u do no "alternatives bind different names" s
      pure (Core.var i)
    pure (p, none, Core.con 1 values)
  let adapt := fun e =>
    let (input, arms) := prepareArms e rows
    Core.match_ input (arms ++ [(.wild, none, .con 0 [])])
  return ({ shape, test := .con 1 (bs.map fun _ => .bind), adapt := some adapt }, bs)

/-- A bare constructor requires zero fields, including declarations written with `()` or `{}`. -/
private def fieldless : Payload → Bool
  | .none | .positional [] | .named [] => true
  | _ => false

/-- A pattern against a type, with the names it binds in the order the matcher pushes them. -/
def pattern (env : Env) : Nat → Ty → Pattern → M (MatchPat × Locals)
  | 0, _, _ => .error .fuel
  | n + 1, t, .mk k s => do
    let row := fun (ts : List Ty) (ps : List Pattern) => do
      unless ts.length == ps.length do no "pattern arity" s
      let rs ← (ts.zip ps).mapM fun (t, p) => pattern env n t p
      pure (rs.map (·.1), rs.flatMap (·.2))
    -- Spock only resolves constructor patterns against variant types. On
    -- other types a bare name binds, except for declared uppercase constructors.
    if let .path ⟨[x], _⟩ := k then
      let variant := match t with
        | .opt _ | .res .. => true
        | .data i => match nth env.decls i with | some (_, .variant _) => true | _ => false
        | _ => false
      -- The linker took this name for a constructor, so the arm would read another local under its own name.
      let binds := fun (_ : Unit) => do
        if qualified x.text then no "constructor of another type" s
        pure (MatchPat.plain .bind, [(x.text, t)])
      unless variant do
        if x.text.toList.head?.any Char.isUpper && env.decls.any (fun
            | (_, .variant cs) => cs.any (·.name.text == x.text)
            | _ => false) then no "constructor of another type" s
        return ← binds ()
    match k with
    | .wild => pure (.plain .wild, [])
    | .bool b => match t with | .bool => pure (.plain (.lit (.bool b)), []) | _ => no "pattern type" s
    | .int z => match t with
      | .rat => do
        -- Spock lowers an integer pattern on a Rational to the exact value z/1.
        let .ok v := ratMk z 1 | no "pattern literal" s
        pure (.plain (.lit v), [])
      | .bits sg w => do
        let .ok v := fit sg w z | no "literal" s
        pure (.plain (.lit v), [])
      | _ => if t.integral then pure (.plain (.lit (.int z)), []) else no "pattern type" s
    | .bitVec raw => match raw.toList, t with
      -- Surface.Json retains the leading quote in the raw pattern slot. The values are those that `charLit` and
      -- `strLit` build. Only a built-in character or string has these types: under a source alias `Char` the name
      -- resolves to the aliased range, which the next arm refuses.
      | ['\'', c], .char => pure (.plain (.lit (.int (Int.ofNat c.toNat))), [])
      | '"' :: cs, .text => pure (.plain (.lit (.ofString (String.ofList cs))), [])
      | '\'' :: _, _ | '"' :: _, _ => no "pattern type" s
      | _, _ => do
        -- Surface.Json preserves Float in the raw slot with a leading F.
        let (v, u) ← match raw.toList with
          | 'F' :: cs => do
            let text := String.ofList cs
            let (.lit v, u) ← (match t with
              | .rat => decimal text s
              | .float w => floatLit text (some w) s
              | _ => no "pattern type" s) | no "literal" s
            pure (v, u)
          | _ => fixedLit raw s
        unless sameTy depth t u do no "pattern type" s
        pure (.plain (.lit v), [])
    | .tuple ps => match t with
      | .tuple ts => do let (ps, bs) ← row ts ps; pure (.con 0 ps, bs)
      | _ => no "pattern type" s
    | .or ps => alternatives (← ps.mapM (pattern env n t)) s
    | .path p => match t, p.segments with
      | .opt _, [x] =>
        if x.text == "None" then pure (.con 0 [], []) else
        if x.text.toList.head?.any Char.isUpper then no "unknown constructor" s else
        if (ctorPath env none p).isSome then no "constructor of another type" s else
        if qualified x.text then no "constructor of another type" s else
        pure (.plain .bind, [(x.text, t)])
      | _, _ => match ctorPath env (some t) p, t, p.segments with
        | some (i, j, load), .data d, _ =>
          if !fieldless load then no "constructor pattern" s
          else if i == d then pure (.con j [], []) else no "constructor of another type" s
        | some _, _, _ => no "constructor pattern" s
        | none, _, [x] =>
          if qualified x.text then no "constructor of another type" s else
          -- The lexer treats only a lone underscore as a wildcard.
          if x.text.toList.head?.any (fun c => c.isLower || c == '?') ||
              (x.text.startsWith "_" && x.text != "_") then
            pure (.plain .bind, [(x.text, t)])
          else no "unknown constructor" s
        | none, _, _ => no "unknown constructor" s
    | .positional p ps => match t with
      | .opt u => match p.segments with
        | [x] => do
          unless x.text == "Some" do no "unknown constructor" s
          let (ps, bs) ← row [u] ps
          pure (.con 1 ps, bs)
        | _ => no "unknown constructor" s
      | .res t e => match p.segments.map (·.text) with
        | ["Ok"] => do let (ps, bs) ← row [t] ps; pure (.con 0 ps, bs)
        | ["Err"] => do let (ps, bs) ← row [e] ps; pure (.con 1 ps, bs)
        | _ => no "unknown constructor" s
      | .data d => match ctorPath env (some t) p with
        | some (i, j, .positional ts) => do
          unless i == d do no "constructor of another type" s
          let (ps, bs) ← row (← ts.mapM (typeOf env depth)) ps
          pure (.con j ps, bs)
        | some _ => no "payload shape" s
        | none => no "unknown constructor" s
      | _ => no "pattern type" s
    | .named p fs rest => do
      let .data d := t | no "pattern type" s
      let (j, decls) ← match ← decl env d, ctorPath env (some t) p with
        | .struct ds, _ =>
          if structNamed env p == some d then pure (0, ds) else no "struct pattern" s
        | _, some (i, j, .named ds) =>
          if i == d then pure (j, ds) else no "constructor of another type" s
        | _, some _ => no "payload shape" s
        | _, none => no "unknown constructor" s
      unless distinct (fs.map (·.1.text)) do no "repeated payload field" s
      for (x, _) in fs do
        unless decls.any (·.name.text == x.text) do no "unknown payload field" x.span
      let rs ← (← fieldTypes env decls).mapM fun (x, t) => do
        match fs.find? (·.1.text == x) with
        | some (_, some p) => pattern env n t p
        -- `C { A }` is `C { A: A }`, and that `A` is read as any other: it can be a constructor.
        | some (f, none) => pattern env n t (.mk (.path ⟨[⟨bare x, f.span⟩], f.span⟩) f.span)
        | none => if rest then pure (.plain .wild, []) else no "missing payload field" s
      pure (.con j (rs.map (·.1)), rs.flatMap (·.2))

/-- Bring a pattern's names into scope. The last one bound is local 0. -/
def bindAll (bs : Locals) (ls : Locals) : Locals := bs.foldl (fun ls b => b :: ls) ls

/-- The names that the pattern of a `let`, a binder or a parameter binds, all of them. The type in front of a pattern
binds nothing, and neither does a field with a pattern of its own. -/
def patternNames : Nat → Pattern → List String
  | 0, _ => []
  | n + 1, .mk k _ => match k with
    | .path ⟨[x], _⟩ => [x.text]
    | .positional _ ps | .tuple ps | .or ps => ps.flatMap (patternNames n)
    | .named _ fs _ => fs.flatMap fun (x, p) => match p with
      | some p => patternNames n p
      | none => [bare x.text]
    | .path _ | .wild | .int _ | .bitVec _ | .bool _ => []

/-- The pattern of a `let`, a binder or a parameter: `bind_pattern` of the engine. A name always binds here, also if a
constructor has it. `pattern` is for arms, which read such a name as the constructor. What the engine binds nothing with
(a constructor, a literal, alternatives) is refused, so this matches every value of the type. -/
def binding (env : Env) : Nat → Ty → Pattern → M (Pat × Locals)
  | 0, _, _ => .error .fuel
  | n + 1, t, .mk k s => match k with
    | .wild => pure (.wild, [])
    | .path ⟨[x], _⟩ => do
      if x.text == "None" then no "reserved name" s
      pure (.bind, [(x.text, t)])
    | .tuple ps => do
      let .tuple ts := t | no "pattern type" s
      unless ts.length == ps.length do no "pattern arity" s
      let rs ← (ts.zip ps).mapM fun (t, p) => binding env n t p
      pure (.con 0 (rs.map (·.1)), rs.flatMap (·.2))
    | .named p fs rest => do
      let .data d := t | no "pattern type" s
      let .struct decls ← decl env d | no "a pattern that binds no name" s
      unless structNamed env p == some d do no "struct pattern" s
      unless distinct (fs.map (·.1.text)) do no "repeated payload field" s
      for (x, _) in fs do
        unless decls.any (·.name.text == x.text) do no "unknown payload field" x.span
      let rs ← (← fieldTypes env decls).mapM fun (x, t) => do
        match fs.find? (·.1.text == x) with
        | some (_, some p) => binding env n t p
        | some (_, none) => pure (Pat.bind, [(bare x, t)])
        | none => if rest then pure (.wild, []) else no "missing payload field" s
      pure (.con 0 (rs.map (·.1)), rs.flatMap (·.2))
    | .path _ | .positional .. | .or _ | .int _ | .bitVec _ | .bool _ => no "a pattern that binds no name" s

/-- `binding`, where no name is bound twice. The engine takes the last one of two. -/
def letPattern (env : Env) (t : Ty) (p : Pattern) (s : Span) : M (Pat × Locals) := do
  let (q, bs) ← binding env depth t p
  unless distinct (bs.map (·.1)) do no "repeated name" s
  pure (q, bs)

/-! ## Expressions -/

def literals : List Core → Option (List V)
  | [] => some []
  | .lit v :: es => (literals es).map (v :: ·)
  | _ => none

/-- Whether an operator would write a set of more than 4,096 elements into the program. It then stays an operator, which has
the same value. So this bounds the text of the program and nothing that a claim says. -/
def tooLong (o : Op) (vs : List V) : Bool :=
  let over := fun k => !Nat.ble k 4096
  match o, vs with
  | .range inc, [.int a, .int b] => over ((if inc then b + 1 else b) - a).toNat
  | .subsets, [.list xs] => over (2 ^ xs.length)
  | .maps, [.list ks, .list vs] => over (vs.length ^ ks.length)
  | _, _ => false

/-- An operator on literals is its result, if it has one. A fault stays where it is written. -/
def mkOp (o : Op) (args : List Core) : Core :=
  match literals args with
  | some vs => if tooLong o vs then .op o args else match apply o vs with
    | .ok v => .lit v
    | _ => .op o args
  | none => .op o args

def mkCon (i : Nat) (args : List Core) : Core :=
  match literals args with | some vs => .lit (.con i vs) | none => .con i args

def mkList (args : List Core) : Core :=
  match literals args with | some vs => .lit (.list vs) | none => .list args

/-- An expression whose type comes only from where it is used. -/
def needsContext : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .mk k _ => match k with
    | .path ⟨[x], _⟩ => x.text == "None"
    | .floatLit raw => (Ieee.parse (unsignedText raw).2).all (·.suffix = .none)
    | .set xs | .seq xs => xs.all (needsContext n)
    | .map [] => true
    | .call (.mk (.path ⟨[q, f], _⟩) _) [_] => q.text == "?" && f.text == "success"
    | .call (.mk (.path ⟨[f], _⟩) _) [.mk _ x] =>
      f.text == "Some" && needsContext n x || f.text == "Ok" || f.text == "Err"
    | .if_ _ (.mk _ t _) (some o) => needsContext n t && needsContext n o
    | .block (.mk [] t _) => needsContext n t
    | _ => false

def integerLiteral : Expr → Bool
  | .mk (.int _) _ | .mk (.unary .neg (.mk (.int _) _)) _ => true
  | _ => false

/-- A comparison of two scalars. `==` on floats is that of IEEE 754. Inside any other value it is
equality of values, as in Rust: the zeros differ, and NaN is itself. -/
def sameOp (t : Ty) (equal : Bool) : Op := match t with
  | .float w => .float w (if equal then .eq else .ne)
  | _ => if equal then .eq else .ne

def floatArith : Arith → Option Ieee.Op
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div | .rem => some .rem
  | .intRem => none

def floatRel : Rel → Ieee.Op
  | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge

/-- The methods of a float with no argument, each with the type it gives. -/
def floatMethod (w : Nat) : String → Option (Ieee.Op × Ty)
  | "is_nan" => some (.isNaN, .bool) | "is_infinite" => some (.isInfinite, .bool)
  | "is_finite" => some (.isFinite, .bool)
  | "abs" => some (.abs, .float w) | "sqrt" => some (.sqrt, .float w)
  | "floor" => some (.floor, .float w) | "ceil" => some (.ceil, .float w)
  | "round" => some (.round, .float w) | "trunc" => some (.trunc, .float w)
  | "to_f8" => some (.cast .f8, .float 8) | "to_f16" => some (.cast .f16, .float 16)
  | "to_f32" => some (.cast .f32, .float 32) | "to_f64" => some (.cast .f64, .float 64)
  | "to_bits" => some (.toBits, .bits false w) | "to_int" => some (.toInt, .int)
  | _ => none

/-- Those with another float of the width as their argument. -/
def floatMethod2 (w : Nat) : String → Option (Ieee.Op × Ty)
  | "min" => some (.min, .float w) | "max" => some (.max, .float w)
  | "total_eq" => some (.totalEq, .bool)
  | _ => none

def floatName : String → Option Nat
  | "f8" => some 8 | "f16" => some 16 | "f32" => some 32 | "f64" => some 64 | _ => none

/-! ### What an expression holds as it is written -/

namespace Bounds

/-- A place that can hold a type. Patterns hold none. -/
inductive Node where
  | type (t : TypeExpr)
  | expr (e : Expr)

def ofArg : Arg → Node | .mk _ e => .expr e

def ofBinder : Binder → Node
  | .mk _ (.in_ e) _ => .expr e
  | .mk _ (.type t) _ => .type t

def ofStmt : Stmt → List Node
  | .let_ _ t e _ => t.toList.map .type ++ [.expr e]
  | .require e _ | .requireLet _ e _ => [.expr e]

def ofBlock : Block → List Node
  | .mk ss e _ => ss.flatMap ofStmt ++ [.expr e]

def ofParam : Param → Node | .mk _ t _ => .type t

/-- The types and expressions directly inside, one arm for each constructor, so that a new one cannot be passed over. -/
def parts : Node → List Node
  | .type (.mk k _) => match k with
    | .path _ ts | .anyTrait _ ts | .tuple ts => ts.map .type
    | .fnType ts t => ts.map .type ++ [.type t]
    | .range a b _ => [.expr a, .expr b]
  | .expr (.mk k _) => match k with
    | .bool _ | .int _ | .floatLit _ | .charLit _ | .strLit _ | .bitVec _ | .path _ | .selfValue | .hole => []
    | .genericPath _ ts _ => ts.map .type
    | .tuple xs | .set xs | .seq xs => xs.map .expr
    | .setOf v bs f | .seqOf v bs f => .expr v :: bs.map ofBinder ++ f.toList.map .expr
    | .map xs => xs.flatMap fun (a, b) => [.expr a, .expr b]
    | .mapOf a b bs => .expr a :: .expr b :: bs.map ofBinder
    | .struct _ ts fs base => ts.map .type ++ fs.filterMap (fun (_, e) => e.map .expr) ++ base.toList.map .expr
    | .call f xs => .expr f :: xs.map ofArg
    | .method r _ xs => .expr r :: xs.map ofArg
    | .field e _ | .component e _ _ | .unary _ e | .try_ e => [.expr e]
    | .index a b | .binary _ a b | .range a b _ => [.expr a, .expr b]
    | .if_ c t e => .expr c :: ofBlock t ++ e.toList.map .expr
    | .match_ e as => .expr e :: as.map fun | .mk _ b _ => .expr b
    | .guardedMatch e as => .expr e :: as.flatMap fun | (.mk _ b _, g) => .expr b :: g.toList.map .expr
    | .block b | .within _ b => ofBlock b
    | .quant _ bs b | .any bs (.block b) => bs.map ofBinder ++ ofBlock b
    | .any bs (.arms es) => bs.map ofBinder ++ es.map .expr
    | .random _ e b => .expr e :: ofBlock b
    | .closure ps e => ps.map ofParam ++ [.expr e]
    | .lambda _ ps t e => ps.flatMap (fun | .mk _ t _ => t.toList.map .type) ++ t.toList.map .type ++ [.expr e]

/-- Is `x` written as a value anywhere inside? A name bound again inside counts too. -/
def uses (x : String) : Nat → Node → M Bool
  | 0, _ => .error .fuel
  | n + 1, e => do
    let here := match e with
      | .expr (.mk (.path ⟨[y], _⟩) _) | .expr (.mk (.genericPath ⟨[y], _⟩ _ _) _) => y.text == x
      | .expr (.mk (.struct _ _ fs _) _) => fs.any fun (y, e) => e.isNone && bare y.text == x
      | _ => false
    if here then pure true else (parts e).anyM (uses x n)

end Bounds

/-- Spock refuses a binder whose domain uses a part of a tuple that an earlier binder takes apart. `names` are these
parts. A later binder of the same name hides one. -/
def apart : List String → List Binder → M Unit
  | _, [] => pure ()
  | names, .mk p d s :: rest => do
    if let .in_ e := d then
      if ← names.anyM (Bounds.uses · depth (.expr e)) then no "a domain that uses a part of a tuple" s
    let own := patternNames depth p
    let names := names.filter (!own.contains ·)
    apart (match p with | .mk (.tuple _) _ => own ++ names | _ => names) rest

/-- The integer literal that Spock's lowering makes of `e`. It folds nothing, so a constant or `2 - 1` is none, though
its value here is known. A block without a `let` is what is in it. -/
def writtenInt : Nat → Expr → M (Option Int)
  | 0, _ => .error .fuel
  | n + 1, .mk k _ => match k with
    | .int z => pure (some z)
    | .block (.mk [] e _) => writtenInt n e
    | _ => pure none

/-- `negative_literal` in Spock's lower/nat.rs: a negative literal, or a minus before a positive one. -/
def writtenNegative : Nat → Expr → M Bool
  | 0, _ => .error .fuel
  | n + 1, .mk k s => match k with
    | .unary .neg e => return (← writtenInt n e).any fun z => isNeg (-z)
    | .block (.mk [] e _) => writtenNegative n e
    | _ => return (← writtenInt (n + 1) (.mk k s)).any isNeg

/-- `f32::nan()` and its like, with the types of the arguments. No source can declare a type with
such a name. -/
def floatMake (w : Nat) : String → Option (Ieee.Op × List Ty)
  | "nan" => some (.nan, []) | "inf" => some (.inf, []) | "neg_inf" => some (.negInf, [])
  | "from_bits" => some (.fromBits, [.bits false w]) | "from_int" => some (.fromInt, [.int])
  | _ => none

structure Rec where
  inf : Locals → Option Ty → Expr → M (Core × Ty)
  act : Locals → Ty → Expr → M Act

def Rec.check (r : Rec) (ls : Locals) (want : Ty) (e : Expr) : M Core := do
  let (c, t) ← r.inf ls (some want) e
  coerce want t c (SourceSem.exprSpan e)

/-- A value read where a type is written, with the type that it then has. `Rec.check` is for the places that
have the written type whatever the value is: parameters, results, fields and constants. -/
def Rec.settle (r : Rec) (ls : Locals) (want : Ty) (e : Expr) : M (Core × Ty) := do
  let s := SourceSem.exprSpan e
  let (c, t) ← r.inf ls (some want) e
  return (← coerce want t c s, ← want.settle t s)

def callable (cs : List Callable) (owner name : String) : Option (Nat × FnItem) :=
  (cs.zipIdx.find? fun (c, _) => c.owner == owner && c.item.name.text == name).map
    fun (c, i) => (i, c.item)

/-- The function or action `x::m`. A declared type owns those of its impl. An alias has its constructors
only. So has `Self`, which is no receiver there: Spock refuses `Self::m` even inside the `impl` that has `m`. -/
def member (env : Env) (cs : List Callable) (x m : String) : Option (Nat × FnItem) :=
  if (declAt env x).isSome then callable cs x m else none

/-- Like the names minted by Specialize, this cannot be a source identifier.
Only direct calls and callbacks may address the compiled literal. -/
def constantFnName (x : String) : String := "constant?" ++ x

def expressionCallable (env : Env) (owner x : String) : Option (Nat × FnItem) :=
  callable env.funcs owner x <|> (do
    guard (owner == "" && env.waiting.contains x)
    callable env.funcs "" (constantFnName x))

def plain (args : List Arg) (s : Span) : M (List Expr) :=
  args.mapM fun | .mk none e => pure e | _ => no "argument label" s

def scopeOf (env : Env) (c : Callable) : Env := { env with owner := c.owner }

/-- Arguments against the declared parameters, read in the callee's scope. -/
def Rec.arguments (r : Rec) (env : Env) (owner : String) (ls : Locals) (f : FnItem)
    (args : List Expr) (s : Span) : M (List Core) := do
  unless f.typeParams.isEmpty do no "generic function" s
  unless args.length == f.params.length do no "argument count" s
  (f.params.zip args).mapM fun (.mk _ t _, e) => do
    r.check ls (← typeOf { env.declared with owner } depth t) e

def result (env : Env) (owner : String) (f : FnItem) : M Ty := typeOf { env.declared with owner } depth f.ret

/-- A declared self occupies the first argument of a qualified call. -/
private def Rec.pathArgs (r : Rec) (env : Env) (owner : String) (ls : Locals) (f : FnItem)
    (args : List Expr) (s : Span) (why : String) : M (List Core) := do
  if f.selfParam.isSome then
    let some d := declAt env owner | no why s
    let recv :: rest := args | no why s
    let c ← r.check ls (.data d) recv
    pure (c :: (← r.arguments env owner ls f rest s))
  else r.arguments env owner ls f args s

/-- With no self, a dot receiver fills the first explicit parameter.
Spock's method_args checks its exact type before the trailing arguments. -/
private def Rec.dotArgs (r : Rec) (env : Env) (owner : String) (ls : Locals) (f : FnItem)
    (t : Ty) (args : List Expr) (s : Span) (why : String) : M (List Core) := do
  let trailing ← if f.selfParam.isSome then pure f else do
    let .mk _ ty _ :: rest := f.params | no why s
    unless sameTy depth t (← typeOf { env with owner } depth ty) do no why s
    pure { f with params := rest }
  r.arguments env owner ls trailing args s

/-- An action call: a method, an associated action or a free action. -/
def Rec.action? (r : Rec) (env : Env) (ls : Locals) : Expr → M (Option (Act × Ty))
  | .mk (.method recv m args) s => do
    unless env.acts.any (·.item.name.text == m.text) do return none
    let (c, t) ← r.inf ls none recv
    let .data d := t | return none
    let some (owner, _) := nth env.decls d | return none
    let some (i, f) := callable env.acts owner m.text | return none
    let vs ← r.dotArgs env owner ls f t (← plain args s) s "action receiver"
    return some (.call i (c :: vs), ← result env owner f)
  | .mk (.call (.mk (.path p) _) args) s => do
    let target := match p.segments with
      | [m] => (callable env.acts "" m.text).map ("", ·)
      | [t, m] => (member env env.acts t.text m.text).map (t.text, ·)
      | _ => none
    let some (owner, i, f) := target | return none
    let args ← plain args s
    let vs ← r.pathArgs env owner ls f args s "action receiver"
    return some (.call i vs, ← result env owner f)
  | _ => return none

/-- The domain `c` of a choice that an action makes, which the source writes as `e`. If that is `maps(keys, values)`, it stays
that operator also where both sets are known. The value is the same. But a map is one choice for each key, and a proof can
follow that only while the keys and the values are apart. -/
def Rec.choice (r : Rec) (ls : Locals) (e : Expr) (c : Core) : M Core :=
  match e, c with
  | .mk (.call (.mk (.path ⟨[f], _⟩) _) [.mk none k, .mk none v]) _, .lit _ => do
    if f.text != "maps" then return c
    let (ck, _) ← r.inf ls none k
    let (cv, _) ← r.inf ls none v
    return .op .maps [ck, cv]
  | _, _ => pure c

/-- As in Spock's map_of, only a single binder used directly as the key gets
the declared key type as context for its set. Tuple keys use ordinary binders. -/
def mapDomainHint (hint : Option Ty) (key : Expr) (bs : List Binder) : Option Ty :=
  match hint, key, bs with
  | some (.map k _), .mk (.path ⟨[x], _⟩) _, [.mk (.mk (.path ⟨[y], _⟩) _) (.in_ _) _] =>
    if x.text == y.text then some (.set k) else none
  | _, _, _ => none

/-- A map's domain read against the declared key type, as Spock's value_domain does with expr. The elements
take the key type where the conversion rebuilds them. A negative literal never becomes a `Nat`. -/
def domainAs (key elem : Ty) (c : Core) (s : Span) : M (Core × Ty) := do
  unless Ty.fits depth elem key do no "type mismatch" s
  if elem matches .never then return (c, key)
  if !Ty.rebuilt depth elem key then return (c, elem)
  if !key.hasNat then return (c, key)
  let parts := match c with
    | .op .toSet [.list es] => es
    | c => [c]
  for part in parts do
    if let .lit v := part then
      let t := if c matches .lit _ then Ty.set key else key
      unless (natural [] typeDepth t v) matches .ok true do no "a negative Nat" s
  if c matches .lit _ then return (c, key)
  return (.store (.set key) c, key)

/-- Binders as nested domains, outermost first, each with a pattern to take its element apart.
Only a comprehension that keeps order, or a sum, may read a sequence. With `acts` they are the choices of an action. -/
def Rec.bindersOf (r : Rec) (env : Env) (sequences acts : Bool) :
    Locals → List Binder → Option Ty → M (List (Core × Option Pat) × Locals)
  | ls, [], _ => pure ([], ls)
  | ls, .mk p d s :: rest, hint => do
    let (dom, t) ← match d with
      | .type t => do
        let t ← typeOf env depth t
        pure (← domainOf env t, t)
      | .in_ e => do
        match ← r.inf ls hint e with
        | (c, .set t) =>
          let (c, t) ← match hint with
            | some (.set k) => domainAs k t c s
            | _ => pure (c, t)
          pure (← if acts then r.choice ls e c else pure c, t)
        | (c, .seq t) => if sequences then pure (c, t) else no "sequence domain" s
        | _ => no "binder domain" s
    let (step, ls) ← match p with
      | .mk (.path ⟨[x], _⟩) _ => pure ((dom, none), (x.text, t) :: ls)
      | .mk (.tuple _) _ => do
        let (q, bs) ← letPattern env t p s
        pure ((dom, some q), bindAll bs (("", t) :: ls))
      | _ => no "a binder is a name or a tuple of names" s
    let (steps, ls) ← r.bindersOf env sequences acts ls rest none
    pure (step :: steps, ls)

def Rec.binders (r : Rec) (env : Env) (sequences : Bool) (ls : Locals) (bs : List Binder)
    (hint : Option Ty := none) : M (List (Core × Option Pat) × Locals) := do
  apart [] bs
  r.bindersOf env sequences false ls bs hint

def nest (f : Core → Core → Core) (steps : List (Core × Option Pat)) (body : Core) : Core :=
  steps.foldr (fun (d, p) b => f d (match p with
    | none => b
    | some p => .match_ (.var 0) [(p, none, b)])) body

def nestAct (steps : List (Core × Option Pat)) (body : Act) : Act :=
  steps.foldr (fun (d, p) b => .any d (match p with
    | none => b
    | some p => .match_ false (.var 0) [(p, none, b)])) body

/-- Two operands and their common type: the one that says its type goes first. Neither is
stored, so neither crosses a `Nat` boundary here. -/
def Rec.pair (r : Rec) (ls : Locals) (a b : Expr) (s : Span) :
    M ((Core × Ty) × (Core × Ty) × Ty) := do
  let meet := fun (x y : Core × Ty) => match unify depth x.2 y.2 with
    | some t => pure (x, y, t)
    | none => no "operand types" s
  -- Only a binary pair lets a leading integer literal borrow the other operand's width.
  if (needsContext depth a || (integerLiteral a && !integerLiteral b)) && !needsContext depth b then
    let y ← r.inf ls none b
    meet (← r.inf ls (some y.2) a) y
  else
    let x ← r.inf ls none a
    meet x (← r.inf ls (some (sibling depth x.2)) b)

/-- Spock's `join_siblings` starts with the item that supplied the context,
not necessarily the first in source order. Only Nat widens, never a range.
Each of the others has the type that reading it against the widened one gives it. -/
private def joinSiblings (first : Ty) (others : List Ty) (s : Span) : M Ty := do
  let want := sibling depth first
  let others ← others.mapM (want.settle · s)
  pure (if others.all (sameTy depth first) then first else want)

/-- Read the item that supplies the type once, without imposing its own sibling
type on it. As in Spock's `same_type`, the resulting values stay in source order.
For example, in `[None, Option::Some(n)]` only `None` needs the inferred type.
Also gives the type that they share. -/
private def readSiblings {α β} (hint : Option Ty) (xs : List α) (value : α → Expr)
    (why : String) (s : Span) (read : Option Ty → α → M (β × Ty)) : M (List β × Ty) := do
  let (before, rest) := if hint.isSome then (xs, []) else xs.span (needsContext depth ∘ value)
  let rs ← match rest with
    | [] => xs.mapM (read hint)
    | x :: after => do
      let first ← read none x
      let other := read (some (sibling depth first.2))
      pure ((← before.mapM other) ++ first :: (← after.mapM other))
  let t ← rs.foldlM (fun t (_, u) => match unify depth t u with
    | some t => pure t
    | none => no why s) Ty.never
  let whole ← match hint, nth rs before.length with
    | some want, _ => do
      for (_, u) in rs do let _ ← want.settle u s
      pure (want.expected t)
    | none, some (_, first) =>
      if first.decided then joinSiblings first ((rs.eraseIdx before.length).map (·.2)) s else pure t
    | none, none => pure t
  pure (rs.map (·.1), whole)

def Rec.items (r : Rec) (ls : Locals) (hint : Option Ty) (xs : List Expr) (s : Span) :
    M (List Core × Ty) := do
  let (cs, t) ← readSiblings hint xs id "element types" s (r.inf ls)
  -- Whoever wants the collection stores all of it, so its element type need not wait for that.
  pure (cs, match hint with | some .nat => .nat | _ => t)

/-- Unlike sets and sequences, maps get no look-ahead. Without an annotation
the first entry must supply both types. Check even entries later overwritten. -/
private def Rec.table (r : Rec) (env : Env) (ls : Locals) (hint : Option Ty)
    (es : List (Expr × Expr)) (s : Span) : M (Core × Ty) := do
  let (k, v) :: rest := es | no "empty map" s
  let (hk, hv) := match hint with | some (.map k v) => (some k, some v) | _ => (none, none)
  let key ← r.inf ls hk k
  let val ← r.inf ls hv v
  unless key.2.decided && val.2.decided do no "map entry needs a type" s
  let nextK := hk.getD (sibling depth key.2)
  let nextV := hv.getD (sibling depth val.2)
  let pairs ← rest.mapM fun (k, v) => do
    pure (← r.inf ls (some nextK) k, ← r.inf ls (some nextV) v)
  let whole := fun (hint : Option Ty) (first : Ty) (others : List Ty) => do
    let want := hint.getD first
    for u in first :: others do unless (unify depth want u).isSome do no "element types" s
    if hint.isNone then joinSiblings first others s else
      for u in first :: others do let _ ← want.settle u s
      pure want
  let tk ← whole hk key.2 (pairs.map (·.1.2))
  let tv ← whole hv val.2 (pairs.map (·.2.2))
  let entries ← ((key, val) :: pairs).mapM fun ((k, a), (v, b)) => do
    let k ← if hk.isSome then coerce tk a k s else pure k
    let v ← if hv.isSome then coerce tv b v s else pure v
    pure (mkCon 0 [k, v])
  pure (mkOp .toMap [mkList entries], ← mapOf env tk tv s)

def arithOf : BinaryOp → Option Arith
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .div => some .div | .rem => some .rem | _ => none

def relOf : BinaryOp → Option Rel
  | .lt => some .lt | .le => some .le | .gt => some .gt | .ge => some .ge | _ => none

/-! Spock indexes a string by Unicode scalar. Use a sequence for operations on
characters, and restore string order when the result is a string. -/
namespace TextCore

def chars (x : Core) : Core := mkOp .textChars [x]
def ofChars (x : Core) : Core := mkOp .textOfChars [x]
def concat (x y : Core) : Core := ofChars (mkOp .concat [chars x, chars y])

private def num (n : Nat) : Core := .lit (.int n)
private def intOp (o : Arith) (a b : Core) : Core := .op (.arith o true 64) [a, b]
private def below (x : Core) (n : Nat) : Core := .op (.rel .lt) [x, num n]

/-- As in Rust's `char::from_u32`, exclude negatives, surrogates and values
above the Unicode range before constructing a character. -/
def fromCode (e : Core) : Core :=
  let x := Core.var 0
  let none_ := Core.lit (.con 0 [])
  let some_ := Core.con 1 [x]
  .let_ e (.ite (below x 0) none_ (.ite (below x 0xD800) some_
    (.ite (below x 0xE000) none_ (.ite (below x 0x110000) some_ none_))))

/-- Encode the scalar bound at slot 0. The low groups have six bits each. -/
def utf8 : Core :=
  let x := Core.var 0
  let group := fun (n : Nat) => intOp .div x (num (64 ^ n))
  let tailByte := fun n => intOp .add (num 0x80) (intOp .rem (group n) (num 64))
  let lead := fun n tag => intOp .add (num tag) (group n)
  .ite (below x 0x80) (.list [x])
    (.ite (below x 0x800) (.list [lead 1 0xC0, tailByte 0])
      (.ite (below x 0x10000) (.list [lead 2 0xE0, tailByte 1, tailByte 0])
        (.list [lead 3 0xF0, tailByte 2, tailByte 1, tailByte 0])))

-- Evaluate both operands once, left to right. Under an index binder
-- the pair moves from slot 0 to slot 1.
private def left (slot : Nat) : Core := .op (.proj 0) [.var slot]
private def right (slot : Nat) : Core := .op (.proj 1) [.var slot]
private def len (x : Core) : Core := .op .len [x]

/-- The first difference decides. Include the end of the shorter string
as a sentinel so even two empty strings have a first stopping position. -/
def compare (o : Rel) (x y : Core) : Core :=
  let limit := fun slot =>
    let a := len (left slot)
    let b := len (right slot)
    Core.ite (.op (.rel .lt) [a, b]) a b
  let i := Core.var 0
  let stop := Core.op .eq [i, limit 1]
  let chars := fun op => Core.op op [.op .at [left 1, i], .op .at [right 1, i]]
  let first := Core.choose (.op (.range true) [num 0, limit 0])
    (.ite stop (.lit (.bool true)) (chars .ne))
  .let_ (.con 0 [x, y]) (.let_ first
    (.ite stop (.op (.rel o) [len (left 1), len (right 1)]) (chars (.rel o))))

def search (method : String) (x y : Core) : Core :=
  let last := intOp .sub (len (left 0)) (len (right 0))
  let atIndex := fun slot i => Core.op .eq
    [.op .slice [left slot, i, intOp .add i (len (right slot))], right slot]
  let test := match method with
    | "starts_with" => atIndex 0 (num 0)
    | "ends_with" => atIndex 0 last
    | _ => .exists_ (.op (.range true) [num 0, last]) (atIndex 1 (.var 0))
  .let_ (.con 0 [x, y]) (.ite (below last 0) (.lit (.bool false)) test)

end TextCore

def Rec.binary (r : Rec) (ls : Locals) (hint : Option Ty) (op : BinaryOp) (a b : Expr) (s : Span) :
    M (Core × Ty) := do
  match op with
  | .and => return (.ite (← r.check ls .bool a) (← r.check ls .bool b) (.lit (.bool false)), .bool)
  | .or => return (.ite (← r.check ls .bool a) (.lit (.bool true)) (← r.check ls .bool b), .bool)
  | .implies => return (.ite (← r.check ls .bool a) (← r.check ls .bool b) (.lit (.bool true)), .bool)
  | .in_ => do
    -- An unsuffixed set literal takes the fixed width of its probe.
    if let .mk (.set xs) _ := b then
      if !xs.isEmpty && xs.all integerLiteral then
        let (ca, ta) ← r.inf ls (some .int) a
        let elem := match ta with | .bits .. => ta | _ => Ty.int
        return (mkOp .mem [← coerce elem ta ca s, ← r.check ls (.set elem) b], .bool)
    if needsContext depth b then
      let (ca, ta) ← r.inf ls none a
      return (mkOp .mem [ca, ← r.check ls (.set ta) b], .bool)
    let (cb, tb) ← r.inf ls none b
    let .set t := tb | no "membership" s
    return (mkOp .mem [← r.check ls (probe t) a, cb], .bool)
  | .eq | .ne => do
    let ((x, _), (y, _), t) ← r.pair ls a b s
    return (mkOp (sameOp t (match op with | .eq => true | _ => false)) [x, y], .bool)
  | _ => pure ()
  -- As in Spock's pair, sibling operands can supply context. Only the
  -- collection operations below also inherit the result annotation.
  let keeps := match op, hint with
    | .union, some (.set _) | .intersect, some (.set _) | .sub, some (.set _)
    | .concat, some (.seq _) => true
    | _, _ => false
  -- `-` and `&` drop elements, but only after each side is read as what is wanted.
  let side := fun t => match op with | .sub | .intersect => probe t | _ => t
  -- The type of the result, as in `binary_values`.
  let kept := fun (l r : Ty) => match op with
    | .sub | .intersect => l
    | _ => if sameTy depth l r then l else sibling depth l
  let ((x, tx), (y, ty), t) ← match keeps, hint with
    | true, some want => do
      -- The right side is read against the type that the left one has then.
      let (x, tx) ← r.settle ls (side want) a
      let (y, ty) ← r.settle ls (side tx) b
      pure ((x, tx), (y, ty), kept tx ty)
    | _, _ => do
      let ((x, tx), (y, ty), t) ← r.pair ls a b s
      let t ← match t with
        | .set _ | .seq _ => do
          if !tx.decided || !ty.decided then pure t else
          -- As in `pair_checked`, two types of which one has to be rebuilt meet at the wider one.
          let meet := Ty.rebuilt depth tx ty || Ty.rebuilt depth ty tx
          let own := fun (u : Ty) => if meet then (sibling depth tx).settle u s else pure u
          pure (kept (← own tx) (← own ty))
        | _ => pure t
      pure ((x, tx), (y, ty), t)
  match t, op with
  | .bits sg w, .intersect => return (mkOp (.bitAnd sg w) [x, y], t)
  | .bits sg w, .union => return (mkOp (.bitOr sg w) [x, y], t)
  | .bits sg w, .xor => return (mkOp (.bitXor sg w) [x, y], t)
  | .bits sg w, .shl => return (mkOp (.shl sg w) [x, y], t)
  | .bits sg w, .shr => return (mkOp (.shr sg w) [x, y], t)
  | .set _, .union => return (mkOp .union [x, y], t)
  | .set _, .intersect => return (mkOp .inter [x, y], t)
  | .set _, .sub => return (mkOp .diff [x, y], t)
  | .set _, .le => return (mkOp .subset [x, y], .bool)
  | .seq _, .concat => return (mkOp .concat [x, y], t)
  | .text, .concat => return (TextCore.concat x y, t)
  | _, _ => match arithOf op, relOf op, t with
    | some o, _, .bits sg w => return (mkOp (.arith o sg w) [x, y], t)
    | some .rem, _, .rat => no "operator" s
    | some o, _, .float w => match floatArith o with
      | some o => return (mkOp (.float w o) [x, y], t)
      | none => no "operator" s
    | some o, _, .rat => return (mkOp (.ratArith o) [x, y], .rat)
    | some o, _, t => do
      unless t.integral do no "operator" s
      -- Naturals stay natural under all of these but `-`. As in Spock's arithmetic_ty, another operand is natural
      -- only as it is written: `x` and `y` can hold the value of a constant or of arithmetic, which are an `Int`.
      let isNat := fun (t : Ty) => match t with | .nat => true | _ => false
      let natural := fun (e : Expr) (t : Ty) => do
        if isNat t then pure true else return (← writtenInt depth e).any (!isNeg ·)
      let keeps := (match o with | .sub => false | _ => true) && (isNat tx || isNat ty)
      let out ← if keeps then do
          pure (if (← natural a tx) && (← natural b ty) then Ty.nat else .int)
        else pure .int
      let o := match o with | .rem => Arith.intRem | o => o
      return (mkOp (.arith o true 64) [x, y], out)
    | _, some o, .rat => return (mkOp (.ratRel o) [x, y], .bool)
    | _, some o, .bits _ _ | _, some o, .char => return (mkOp (.rel o) [x, y], .bool)
    | _, some o, .text => return (TextCore.compare o (TextCore.chars x) (TextCore.chars y), .bool)
    | _, some o, .float w => return (mkOp (.float w (floatRel o)) [x, y], .bool)
    | _, some o, t => do
      unless t.integral do no "operator" s
      return (mkOp (.rel o) [x, y], .bool)
    | _, _, _ => no "operator" s

/-- Fields in declaration order. A spread base is read once. -/
def Rec.record (r : Rec) (ls : Locals) (d : Nat) (tag : Nat) (decls : List (String × Ty))
    (fs : List (Ident × Option Expr)) (base : Option Expr) (s : Span) : M (Core × Ty) := do
  unless distinct (fs.map (·.1.text)) do no "field given twice" s
  for (x, _) in fs do
    unless decls.any (·.1 == x.text) do no "unknown field" x.span
  let fill := fun (ls : Locals) (rest : Option Core) => do
    let vs ← decls.zipIdx.mapM fun ((x, t), i) => match fs.find? (·.1.text == x), rest with
      | some (id, e), _ => r.check ls t (e.getD (.mk (.path ⟨[id], id.span⟩) id.span))
      | none, some b => pure (mkOp (.proj i) [b])
      | none, none => no "missing field" s
    pure (mkCon tag vs)
  match base with
  | none => return (← fill ls none, .data d)
  | some b => do
    let c ← r.check ls (.data d) b
    match c with
    | .var _ | .lit _ => return (← fill ls (some c), .data d)
    | _ => return (.let_ c (← fill (("", .data d) :: ls) (some (.var 0))), .data d)

def Rec.structure_ (r : Rec) (env : Env) (ls : Locals) (hint : Option Ty) (p : Path)
    (fs : List (Ident × Option Expr)) (base : Option Expr) (s : Span) : M (Core × Ty) := do
  -- An implicit literal needs a matching concrete receiver from its context.
  let expected : Option Nat := do
    let [x] := p.segments | none
    let some (.data i) := hint | none
    let some (name, _) := nth env.decls i | none
    guard (name.startsWith (x.text ++ "<"))
    return i
  if let some d := structNamed env p <|> expected then
    if let .struct ds ← decl env d then return ← r.record ls d 0 (← fieldTypes env ds) fs base s
  match ctorPath env hint p, base with
  | some (d, j, .named ds), none => r.record ls d j (← fieldTypes env ds) fs none s
  | _, _ => no "record type" s

/-- The local that a callback is applied to. No source can write this name. Spock reads the body of a
callback as that of a function, so no atom of the model has a name there. -/
def callbackInput : String := "?applied"

/-- A name: a local, a constant, the expected type's constructor, any constructor, and in a value given
by the model an atom. -/
def nameOf (env : Env) (ls : Locals) (hint : Option Ty) (p : Path) (s : Span) : M (Core × Ty) := do
  let absent := (Core.lit (.con 0 []), match hint with | some (.opt t) => Ty.opt t | _ => .opt .never)
  let value := fun (d, j, (load : Payload)) =>
    if fieldless load then pure (Core.lit (.con j []), Ty.data d) else no "constructor arguments" s
  match p.segments with
  | [x] =>
    if let some i := position (· == x.text) (ls.map (·.1)) then
      if let some (_, t) := nth ls i then return (.var i, t)
    -- A parameter that holds a function is no value here, also beside a constant, constructor or atom of its name.
    if env.held.contains x.text then throw (.name x.text)
    if env.waiting.contains x.text then throw (.name x.text)
    if let some (t, v) := lookup x.text env.consts then return (.lit v, t)
    -- A spec cannot name atoms, so elsewhere the name is a constructor or nothing.
    let atomic := env.modelValue && !ls.any (·.1 == callbackInput)
    -- Spock puts an atom before a constructor of the same name. The reader picks neither.
    if atomic && (ctorNamed env hint x.text).isSome &&
        env.decls.any (fun (_, d) => match d with | .atoms ls => ls.contains x.text | _ => false) then
      no "ambiguous atom" s
    if optionName x.text then
      -- A source variant wins only when the expected type declares this constructor.
      if let some (.data d) := hint then
        if let some r := ctorNamed env hint x.text then
          if d == r.1 then return ← value r
      if let (some (.opt _), "None") := (hint, x.text) then return absent
      no s!"{x.text} without an expected type" s
    if let some r := ctorNamed env hint x.text then return ← value r
    -- Without the expected domain of a model binding, a label must
    -- be unique across all atom domains.
    unless atomic do throw (.name x.text)
    let eligible := fun (i : Nat) => match hint with
      | some (.data d) => i == d
      | _ => true
    let atoms := env.decls.zipIdx.filterMap fun ((_, d), i) => match d with
      | .atoms ls => if eligible i then (position (· == x.text) ls).map (i, ·) else none
      | _ => none
    let [(d, j)] := atoms | throw (.name x.text)
    return (.lit (.con j []), .data d)
  | [owner, x] => do
    if owner.text == "?" && x.text == "None" then return absent
    match ctorPath env hint p with
    | some r => value r
    | none => throw (.name x.text)
  | _ => no "path" s

/-- Is this arm, as `leadingTry` writes it, a payload put into an option, and not just the option of `e?`? -/
private def wrapsPayload : Nat → Expr → Bool
  | 0, _ => true
  | n + 1, e => match e with
    | .mk (.block (.mk _ t _)) _ => wrapsPayload n t
    | .mk (.call (.mk (.path ⟨[q, f], _⟩) _) _) _ => q.text == "?" && f.text == "success"
    | .mk (.method _ m _) _ => m.text == "map" || m.text == "and_then"
    | _ => false

def Rec.call (r : Rec) (env : Env) (ls : Locals) (hint : Option Ty) (p : Path) (args : List Expr)
    (s : Span) : M (Core × Ty) := do
  let invoke := fun (owner : String) (i : Nat) (f : FnItem) => do
    pure (Core.call i (← r.pathArgs env owner ls f args s "function receiver"), ← result env owner f)
  let construct := fun (d, j, (load : Payload)) => do
    let .positional ts := load | no "constructor arguments" s
    unless ts.length == args.length do no "constructor arguments" s
    let vs ← (ts.zip args).mapM fun (t, e) => do r.check ls (← typeOf env depth t) e
    pure (mkCon j vs, Ty.data d)
  match p.segments.map (·.text), args with
  | [f], _ => do
    -- Specialize.Ctx.call has already dispatched function-valued locals.
    -- Other locals can supply arguments without hiding the callee, as in f(f).
    -- A local of the name of a parameter that holds a function hides it, and the reader has no such function then.
    if env.held.contains f && ls.any (·.1 == f) then no "call" s
    if let some (i, f) := expressionCallable env "" f then return ← invoke "" i f
    -- Spock treats a bare Some call as Option construction even beside a source
    -- variant named Some. A qualified call still goes through ctorPath below.
    if f != "Some" then
      if let some c := ctorNamed env hint f then return ← construct c
    match f, args with
    | "Some", [e] => do
      let inner := match hint with | some (.opt t) => some t | _ => none
      let (c, t) ← r.inf ls inner e
      let some want := inner | return (mkCon 1 [c], .opt t)
      let t ← want.settle t s
      return (mkCon 1 [c], .opt (if want.decided then want else t))
    | "Ok", [e] => do
      let some (.res t u) := hint | no "result type" s
      return (mkCon 0 [← r.check ls t e], .res t u)
    | "Err", [e] => do
      let some (.res t u) := hint | no "result type" s
      return (mkCon 1 [← r.check ls u e], .res t u)
    | "maps", [k, v] => do
      let (ck, .set tk) ← r.inf ls none k | no "maps" s
      let (cv, .set tv) ← r.inf ls none v | no "maps" s
      return (mkOp .maps [ck, cv], .set (.map tk tv))
    | "enabled", [e] => do
      let some (a, _) ← r.action? env ls e | no "enabled" s
      return (.enabled a, .bool)
    | "steps_to", [e, target] => do
      -- As in Spock's action_to, evaluate the target even if the action is disabled.
      -- Reserve its anonymous slot while reading the call. Inside bind the successor
      -- is slot 0 and the saved target is slot 1. A stutter counts as a match too.
      let some (a, t) ← r.action? env (("", .never) :: ls) e | no "steps_to" s
      let value ← r.check ls t target
      -- action_to emits value equality directly. Even scalar floats distinguish signed zeros
      -- and match NaN with itself here, unlike a source-level float comparison.
      let hit := Core.op .eq [.var 0, .var 1]
      return (.let_ value (.enabled (.bind a (.require hit (.ret (.var 0))))), .bool)
    | _, _ => no "call" s
  -- A plain arm borrows the wrapper from its fallible sibling. Infer the
  -- payload independently so the sibling cannot narrow its arithmetic.
  | ["?", "success"], [e] => do
    let (c, t) ← r.inf ls none e
    match hint with
    | some (.opt _) => pure (mkCon 1 [c], .opt t)
    | some (.res _ u) => pure (mkCon 0 [c], .res t u)
    | _ => no "try operand" s
  | ["?", "Ok"], [e] => do
    let some want := hint | no "try result type" s
    let (c, got) ← r.inf ls none e
    unless sameTy depth want got do no "type mismatch" s
    pure (c, want)
  -- An operand that Spock binds before the expression around it, which then gives it no type.
  | ["?", "own"], [e] => r.inf ls none e
  -- A conditional with a `?` in an arm, as in lower_try_value. It has the wanted type, or else that of the first
  -- arm, and both arms are converted to it. An arm without a `?` takes only its wrapper from the other one.
  -- Unless the arm is `e?` itself, Spock's coerce_try_ok wraps a payload that needs no conversion, such as a `Nat`
  -- for an `Int`, at its own type, and then fails when it runs. Refuse that arm.
  | ["?", "arms"], [.mk (.if_ test (.mk ss yes _) (some no_)) _] => do
    let test ← r.check ls .bool test
    let first := fun h => r.inf ls h (.mk (.block (.mk ss yes (SourceSem.exprSpan yes))) s)
    let as := fun (want : Ty) (arm : Expr) (v : Core × Ty) => do
      let _ ← want.settle v.2 s
      if let (.opt t, .opt u) := (want, v.2) then
        if wrapsPayload depth arm && !sameTy depth t (← t.settle u s) then no "branch types" s
      coerce want v.2 v.1 s
    match hint with
    | some want => return (.ite test (← as want yes (← first hint)) (← as want no_ (← r.inf ls hint no_)), want)
    | none => do
      let wrapper ← if needsContext depth yes then do pure (some (← r.inf ls none no_).2) else pure none
      let (x, t) ← first wrapper
      unless t.decided do no "branch types" s
      return (.ite test x (← as t no_ (← r.inf ls (some (sibling depth t)) no_)), t)
  -- A place where Spock converts the value to exactly the written type before it binds it.
  | ["?", "declared"], [e] => do
    let some want := hint | no "declared type" s
    let (c, got) ← r.inf ls none e
    let _ ← want.settle got s
    pure (c, want.expected got)
  | ["?", "Err"], [e] => do
    let some (.res t u) := hint | no "result type" s
    let (c, got) ← r.inf ls none e
    unless sameTy depth u got do no "error type" s
    pure (mkCon 1 [c], Ty.res t u)
  | ["Option", "Some"], [e] => do
    -- Spock infers this qualified form from the payload only.
    if let some (.opt _) := hint then no "call" s
    let (c, t) ← r.inf ls none e
    return (mkCon 1 [c], .opt t)
  | ["Char", "from_code"], [a] => do
    if env.ownChar then no "reserved name" s
    return (TextCore.fromCode (← r.check ls .int a), .opt .char)
  | ["String", "from_chars"], [a] => do
    return (TextCore.ofChars (← r.check ls (.seq .char) a), .text)
  | [t, m], _ => do
    -- As in Spock, a declared type owns its associated functions.
    if t == "Rational" && !env.ownRational then
      match m, args with
      | "new", [a, b] => return (mkOp .ratNew [← r.check ls .int a, ← r.check ls .int b], .rat)
      | "from_int", [a] => return (mkOp .ratOf [← r.check ls .int a], .rat)
      | _, _ => no "call" s
    if let some (i, f) := member env env.funcs t m then return ← invoke t i f
    if let some c := ctorPath env hint p then return ← construct c
    let some w := floatName t | no "call" s
    let some (o, ts) := floatMake w m | no "call" s
    unless ts.length == args.length do no "argument count" s
    pure (mkOp (.float w o) (← (ts.zip args).mapM fun (t, e) => r.check ls t e), .float w)
  | _, _ => no "call" s

/-! ### Early returns in functions and callbacks -/

/-- Lower a conditional operand without taking any of its
bindings outside the guard. Map the rest of the expression over the first
success. If the rest can also return early, and_then keeps its error. -/
private def guardedOperand (step : String → Expr → Option (List Stmt × Expr × Expr))
    (id : String) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, value => do
    let name := id ++ "/" ++ toString n
    let (before, recv, body) ← step name value
    let s := SourceSem.exprSpan value
    let resume := fun (method : String) (b : Expr) =>
      let pat := Pattern.mk (.path ⟨[⟨name, s⟩], s⟩) s
      let callback := Expr.mk (.lambda .fn [.mk pat none s] none b) s
      Expr.mk (.method recv ⟨method, s⟩ [.mk none callback]) s
    let result := match body with
      | .mk (.path ⟨[x], _⟩) _ => if x.text == name then recv else resume "map" body
      | _ => match guardedOperand step id n body with
        | some more => resume "and_then" more
        | none => resume "map" body
    return if before.isEmpty then result else .mk (.block (.mk before result s)) s

/-- Spock's hoist_plain_or_ctor leaves Ok and Err in the position that
supplies their type. Evaluate a computed payload before the next question
mark, leaving pure leaves and empty literals in context as well. -/
private def priorOperand (name : String) : Nat → Expr → Option Stmt × Expr
  | n + 1, e@(.mk (.call (callee@(.mk (.path ⟨[f], _⟩) _)) [.mk none arg]) s) =>
    if f.text == "Ok" || f.text == "Err" then
      let (bind, value) := priorOperand name n arg
      (bind, .mk (.call callee [.mk none value]) s)
    else save e
  | _, e@(.mk k _) => match k with
    | .bool _ | .int _ | .bitVec _ | .floatLit _ | .charLit _ | .strLit _
    | .path _ | .genericPath .. | .selfValue | .set [] | .seq [] | .map [] => (none, e)
    | _ => save e
where
  save (e : Expr) : Option Stmt × Expr :=
    let span := SourceSem.exprSpan e
    let path : Path := ⟨[⟨name, span⟩], span⟩
    (some (.let_ (.mk (.path path) span) none e span), .mk (.path path) span)

/-- Restore the map entries after visiting keys and values in source order. -/
private def mapEntries : List Expr → Option (List (Expr × Expr))
  | [] => some []
  | k :: v :: rest => (mapEntries rest).map ((k, v) :: ·)
  | [_] => none

/-- Shorthand fields name a local and consume no computed operand. -/
private def recordFields : List (Ident × Option Expr) → List Expr →
    Option (List (Ident × Option Expr))
  | [], [] => some []
  | (x, none) :: fs, vs => (recordFields fs vs).map ((x, none) :: ·)
  | (x, some _) :: fs, v :: vs => (recordFields fs vs).map ((x, some v) :: ·)
  | _, _ => none

/-- Find the first reachable question mark. Earlier eager operands are
bound in source order. Their names include both the nesting depth and
the position, so different operands never share a binding. -/
private def leadingTry (id : String) : Nat → Expr → Option (List Stmt × Expr × Expr)
  | 0, _ => none
  | n + 1, .mk k s => do
    let follow := fun (a : Expr) (resume : Expr → ExprKind) => do
      let (before, e, inner) ← leadingTry id n a
      return (before, e, Expr.mk (resume inner) s)
    let own := fun (value : Expr) =>
      Expr.mk (.call (.mk (.path ⟨[⟨"?", s⟩, ⟨"own", s⟩], s⟩) s) [.mk none value]) s
    let strict := fun (xs : List Expr) (resume : List Expr → Option ExprKind) => do
      let (i, before, e, inner) ← xs.zipIdx.findSome? fun (x, i) =>
        (leadingTry id n x).map fun step => (i, step)
      let mut binds := []
      let mut args := []
      for (a, j) in (xs.take i).zipIdx do
        let name := id ++ "." ++ toString n ++ "." ++ toString j
        let (bind, value) := priorOperand name n a
        if let some st := bind then binds := st :: binds
        args := value :: args
      -- Spock's hoist_subexprs binds an operand with a `?` in it before the expression, so no context reaches it.
      let inner := match inner with
        | .mk (.path _) _ => inner
        | .mk (.call (.mk (.path ⟨[q, f], _⟩) _) _) _ => if q.text == "?" && f.text == "own" then inner else own inner
        | _ => own inner
      let result ← resume (args.reverse ++ inner :: xs.drop (i + 1))
      return (binds.reverse ++ before, e, Expr.mk result s)
    let strictPair := fun (a b : Expr) (resume : Expr → Expr → ExprKind) =>
      strict [a, b] fun
        | [x, y] => some (resume x y)
        | _ => none
    let guarded := guardedOperand (fun key expr => leadingTry key n expr) id n
    let builtin := fun (f : String) (value : Expr) =>
      Expr.mk (.call (.mk (.path ⟨[⟨"?", s⟩, ⟨f, s⟩], s⟩) s) [.mk none value]) s
    let success := builtin "success"
    match k with
    | .try_ e =>
      -- In f(g(x)?)? the inner return can skip the outer call entirely.
      if let some step := follow e ExprKind.try_ then return step
      return ([], e, .mk (.path ⟨[⟨id, s⟩], s⟩) s)
    | .tuple xs => strict xs (some ∘ ExprKind.tuple)
    | .seq xs => strict xs (some ∘ ExprKind.seq)
    | .set xs => strict xs (some ∘ ExprKind.set)
    | .map xs => strict (xs.flatMap fun (k, v) => [k, v]) fun ys =>
        ExprKind.map <$> mapEntries ys
    | .struct p ts fs base =>
      strict (base.toList ++ fs.filterMap (·.2)) fun vs => do
        match base, vs with
        | none, vs => return .struct p ts (← recordFields fs vs) none
        | some _, b :: vs => return .struct p ts (← recordFields fs vs) (some b)
        | some _, [] => none
    | .if_ test (.mk ss yes u) (some other) =>
      -- Keep each arm's bindings local. Match the selected wrapper once,
      -- outside the conditional, before resuming the enclosing expression.
      let left := guarded yes
      let right := match other with
        | .mk (.block (.mk rest no b)) t =>
          (guarded no).map fun v => Expr.mk (.block (.mk rest v b)) t
        | e => guarded e
      if left.isNone && right.isNone then none else
        let yes := Block.mk ss (left.getD (success yes)) u
        let no := right.getD (success other)
        return ([], builtin "arms" (.mk (.if_ test yes (some no)) s), .mk (.path ⟨[⟨id, s⟩], s⟩) s)
    | .range lo hi inclusive => strictPair lo hi fun x y => .range x y inclusive
    | .index a i => strictPair a i ExprKind.index
    | .binary op a b =>
      match op with
      | .and | .or | .implies =>
        if let some step := follow a (fun x => .binary op x b) then return step
        let rhs ← guarded b
        let (test, skipped) := match op with
          | .and => (a, false)
          | .or => (Expr.mk (.unary .not a) s, true)
          | _ => (a, true)
        -- The evaluated arm tells the skipped arm its wrapper and error type.
        let done := success (.mk (.bool skipped) s)
        let e := Expr.mk (.if_ test (.mk [] rhs s) (some done)) s
        return ([], e, .mk (.path ⟨[⟨id, s⟩], s⟩) s)
      | _ => strictPair a b (ExprKind.binary op)
    | .unary op a => follow a fun x => .unary op x
    | .method a m args =>
      let xs ← (plain args s).toOption
      strict (a :: xs) fun
        | recv :: ys => some (.method recv m (ys.map (Arg.mk none)))
        | [] => none
    | .field a f => follow a fun x => .field x f
    | .component a i u => follow a fun x => .component x i u
    | .call (.mk (.path p) u) args =>
      -- Spock moves a whole argument with a question mark out of the call. An action is no value there.
      if ["enabled", "steps_to"].any ([·] == p.segments.map (·.text)) then none
      let xs ← (plain args s).toOption
      strict xs fun ys => some (.call (.mk (.path p) u) (ys.map (Arg.mk none)))
    | _ => none

/-- The operands to bind first, the option or result of the first `?`, and the rest of the expression, in which
the returned name stands for the payload. -/
def firstTry (n : Nat) (e : Expr) : Option (List Stmt × Expr × String × Expr) :=
  let id := "?" ++ toString n
  (leadingTry id depth e).map fun (before, value, rest) => (before, value, id, rest)

/-- Peel one `?` at a time. The first one is matched on as `typed` gives it. The success arm may reach another `?` in the
same expression. Give each payload and its earlier operands fresh names so
the next match cannot capture them. Only success continues the expression. -/
private def expandTry (opt : Bool) (s : Span) (typed : Expr → Expr) (finish : Expr → List Stmt × Expr) :
    Nat → Expr → List Stmt × Expr
  | 0, value => finish value
  | n + 1, value =>
    let id := "?" ++ toString n
    match leadingTry id depth value with
    | none => finish value
    | some (before, e, inner) =>
      let (ss, tail) := expandTry opt s (fun e => e) finish n inner
      let body := if ss.isEmpty then tail else Expr.mk (.block (.mk ss tail s)) s
      (before, tryMatch opt id (typed e) body s)
where
  tryMatch (opt : Bool) (id : String) (e body : Expr) (s : Span) : Expr :=
    let path : Path := ⟨[⟨id, s⟩], s⟩
    let name : Expr := .mk (.path path) s
    let arm := fun (c : String) (body : Expr) =>
      Arm.mk (.mk (.positional ⟨[⟨c, s⟩], s⟩ [.mk (.path path) s]) s) body s
    let builtin := fun (ctor : String) => Expr.mk (.path ⟨[⟨"?", s⟩, ⟨ctor, s⟩], s⟩) s
    if opt then
      let absent : Path := ⟨[⟨"None", s⟩], s⟩
      .mk (.match_ e [arm "Some" body, .mk (.mk (.path absent) s) (builtin "None") s]) s
    else
      .mk (.match_ e [arm "Ok" body,
        arm "Err" (.mk (.call (builtin "Err") [.mk none name]) s)]) s

/-- The value of a `let` whose name has the written type also where the value has another one. No source can
write the qualifier. -/
private def asDeclared (e : Expr) (s : Span) : Expr :=
  .mk (.call (.mk (.path ⟨[⟨"?", s⟩, ⟨"declared", s⟩], s⟩) s) [.mk none e]) s

private def early (opt : Bool) : List Stmt → Expr → List Stmt × Expr
  | [], tail => expandTry opt (SourceSem.exprSpan tail) (fun e => e) (fun x => ([], x)) depth tail
  | .let_ p ann value u :: rest, tail =>
    let (rest, tail) := early opt rest tail
    let sameOk := fun (inner : Expr) (s : Span) =>
      Expr.mk (.call (.mk (.path ⟨[⟨"?", s⟩, ⟨"Ok", s⟩], s⟩) s) [.mk none inner]) s
    -- The arms of an option take the written type before they meet. For a `Result` they must already have it.
    let typed := fun (e : Expr) => match opt, ann, value with
      | true, some t, .mk (.if_ ..) s =>
        let x : Path := ⟨[⟨"?arms", s⟩], s⟩
        let option := TypeExpr.mk (.path ⟨[⟨"Option", s⟩], s⟩ [t]) s
        Expr.mk (.block (.mk [.let_ (.mk (.path x) s) (some option) e s] (.mk (.path x) s) s)) s
      | _, _, _ => e
    let finish := fun (inner : Expr) =>
      let inner := match opt, ann, value with
        | false, some _, .mk (.try_ _) s => sameOk inner s
        | false, some _, .mk (.if_ ..) s => if inner matches .mk (.path _) _ then sameOk inner s else inner
        -- Spock converts the whole option before it takes the payload out.
        | true, some _, .mk (.try_ _) s => asDeclared inner s
        | _, _, _ => inner
      (.let_ p ann inner u :: rest, tail)
    expandTry opt u typed finish depth value
  | st :: rest, tail => let (rest, tail) := early opt rest tail; (st :: rest, tail)

/-- In return position each arm has the function's result type. Lower its
bindings locally, so a skipped arm cannot evaluate or propagate a failure.
Value-position conditionals would instead need to resume a continuation. -/
private def earlyBranches (opt : Bool) : Nat → Expr → Expr
  | n + 1, .mk (.if_ c (.mk ss t b) (some other)) s =>
    let (ss, t) := early opt ss (earlyBranches opt n t)
    .mk (.if_ c (.mk ss t b) (some (earlyBranches opt n other))) s
  | n + 1, .mk (.block (.mk ss t b)) s =>
    let (ss, t) := early opt ss (earlyBranches opt n t)
    .mk (.block (.mk ss t b)) s
  | _, e => e

/-- Does the body of a callback leave early? A `?` in a place that this does not visit is refused later. -/
def leavesEarly : Nat → Expr → Bool
  | 0, _ => true
  | n + 1, e =>
    let at_ := fun e => (leadingTry "?" depth e).isSome
    let lets := fun (ss : List Stmt) => ss.any fun | .let_ _ _ e _ => at_ e | _ => false
    match e with
    | .mk (.if_ _ (.mk ss t _) (some other)) _ => lets ss || leavesEarly n t || leavesEarly n other
    | .mk (.block (.mk ss t _)) _ => lets ss || leavesEarly n t
    | e => at_ e

/-- Lower early returns at the boundary of a function or callback. -/
def returnBlock (env : Env) (ret : Ty) (body : Block) (span : Span) : Expr :=
  let .mk ss tail s := body
  let lower := fun opt => early opt ss (earlyBranches opt depth tail)
  let (ss, tail) := match ret with
    | .opt _ => lower true
    | .res .. => if env.ownResult then (ss, tail) else lower false
    | _ => (ss, tail)
  .mk (.block (.mk ss tail s)) span

/-! ### Methods of `Option` and `Result`

Each is a match on the receiver, which is read once and first. That is how Rust lowers them (`hofs.rs`). -/

/-- Local 0 is the payload, or the pair (key, payload) for a map predicate.
Bind a literal's parameters as a `let` does, or call a named function. Spock calls a literal that leaves early,
and one that it does not apply `inPlace`, as a function, whose parameters have their declared types. -/
def Rec.callback (r : Rec) (env : Env) (ls : Locals) (u : Ty) (want : Option Ty) (f : Expr)
    (key : Option Ty := none) (inPlace : Bool := true) : M (Core × Ty) := do
  let s := SourceSem.exprSpan f
  let finish := fun (want : Option Ty) (c : Core) (t : Ty) => match want with
    | some w => do pure (← coerce w t c s, w)
    | none => pure (c, t)
  let written := fun (ps : List (Pattern × Option TypeExpr)) (ret : Option TypeExpr) (body : Expr) => do
    -- No source can write the name of the payload.
    let payload := Expr.mk (.path ⟨[⟨callbackInput, s⟩], s⟩) s
    -- A parameter called `self` hides one only inside a method. Refuse it where that decides a type.
    let bindsSelf := ps.any fun (p, _) => (patternNames depth p).contains "self"
    let param := fun (p : Pattern) (t : Option TypeExpr) (actual : Ty) (value : Expr) => do
      let some a := t | return Stmt.let_ p none value s
      let declared ← typeOf env depth a
      unless Ty.fits depth declared actual do no "callback parameter type" s
      if sameTy depth declared (← declared.settle actual s) then return Stmt.let_ p t value s
      if bindsSelf then no "callback parameter type" s
      return Stmt.let_ p t (if !inPlace || leavesEarly depth body then asDeclared value s else value) s
    let (params, input) ← match key, ps with
      | none, [(p, t)] => pure ([← param p t u payload], u)
      | some k, [(p, none), (q, none)] =>
        pure ([Stmt.let_ (.mk (.tuple [p, q]) s) none payload s], Ty.tuple [k, u])
      | some k, [(p, a), (q, b)] => do
        -- As in lower_hof_call, coerce each argument when visiting this entry.
        unless distinct (patternNames depth p ++ patternNames depth q) do no "repeated name" s
        pure ([← param p a k (.mk (.component payload 0 s) s),
               ← param q b u (.mk (.component payload 1 s) s)], Ty.tuple [k, u])
      | _, _ => no "callback" s
    let own ← ret.mapM (typeOf env depth)
    -- A failed `?` returns from this callback, inside the parameter binding.
    let resultTy := own.or want
    let body := match resultTy, body with
      | some ret, .mk (.block b) span => returnBlock env ret b span
      | _, _ => body
    let (c, t) ← r.inf ((callbackInput, input) :: ls) resultTy (.mk (.block (.mk params body s)) s)
    let (c, t) ← finish own c t
    finish want c t
  let named_ := fun (owner : String) (found : Option (Nat × FnItem)) => do
    let some (i, f) := found | no "callback" s
    unless f.selfParam.isNone && f.typeParams.isEmpty && !f.isSpec do no "callback" s
    let inputs : List (Ty × Core) := match key with
      | none => [(u, .var 0)]
      | some k => [(k, .op (.proj 0) [.var 0]), (u, .op (.proj 1) [.var 0])]
    unless f.params.length == inputs.length do no "argument count" s
    let args ← (f.params.zip inputs).mapM fun (.mk _ t _, (actual, arg)) => do
      let t ← typeOf { env with owner } depth t
      unless Ty.meets t actual do no "callback parameter type" s
      coerce t actual arg s
    finish want (.call i args) (← result env owner f)
  match f with
  | .mk (.closure ps body) _ =>
    written (ps.map fun | .mk x t a => (.mk (.path ⟨[x], a⟩) a, some t)) none body
  | .mk (.lambda .fn ps ret body) _ => written (ps.map fun | .mk p t _ => (p, t)) ret body
  | .mk (.path p) _ => match p.segments.map (·.text) with
    | [x] => do
      if ls.any (·.1 == x) then no "callback" s
      named_ "" (expressionCallable env "" x)
    | [t, x] => named_ t (member env env.funcs t x)
    | _ => no "callback" s
  | _ => no "callback" s

/-- As in Spock's lower/hofs.rs, the None and Err arms of unwrap_or bind no locals.
Check the default in the caller's scope and evaluate it only in that arm. -/
def Rec.payloadMethod (r : Rec) (env : Env) (ls : Locals) (c : Core) (t : Ty) (name : String) (args : List Expr)
    (s : Span) : M (Core × Ty) := do
  unless t.decided do no "a type that nothing decides" s
  let cases := fun (first second : Pat × Core) (u : Ty) => do
    unless u.decided do no "a type that nothing decides" s
    pure (Core.match_ c [(first.1, none, first.2), (second.1, none, second.2)], u)
  let nothing := Core.lit (.con 0 [])
  let none_ := Pat.con 0 []
  let some_ := Pat.con 1 [.bind]
  let ok := Pat.con 0 [.bind]
  let error := Pat.con 1 [.bind]
  let truth := fun (b : Bool) => Core.lit (.bool b)
  let same := fun (i : Nat) => Core.con i [.var 0]
  match t, name, args with
  | .opt _, "is_none", [] => cases (none_, truth true) (some_, truth false) .bool
  | .opt _, "is_some", [] => cases (none_, truth false) (some_, truth true) .bool
  | .opt u, "unwrap_or", [d] => cases (none_, ← r.check ls u d) (some_, .var 0) u
  | .opt u, "map", [f] => do
    let (y, v) ← r.callback env ls u none f
    cases (none_, nothing) (some_, .con 1 [y]) (.opt v)
  | .opt u, "and_then", [f] => do
    let (y, .opt v) ← r.callback env ls u none f | no "the result of a callback" s
    cases (none_, nothing) (some_, y) (.opt v)
  | .opt u, "filter", [f] => do
    let (y, _) ← r.callback env ls u (some .bool) f
    cases (none_, nothing) (some_, .ite y (same 1) nothing) t
  | .res _ _, "is_ok", [] => cases (ok, truth true) (error, truth false) .bool
  | .res _ _, "is_err", [] => cases (ok, truth false) (error, truth true) .bool
  | .res u _, "unwrap_or", [d] => cases (ok, .var 0) (.con 1 [.wild], ← r.check ls u d) u
  | .res u e, "map", [f] => do
    let (y, v) ← r.callback env ls u none f
    cases (ok, .con 0 [y]) (error, same 1) (.res v e)
  | .res u e, "map_err", [f] => do
    let (y, v) ← r.callback env ls e none f
    cases (ok, same 0) (error, .con 1 [y]) (.res u v)
  | .res u e, "and_then", [f] => do
    let (y, .res v e') ← r.callback env ls u none f | no "the result of a callback" s
    unless sameTy depth e e' do no "the error type of a callback" s
    cases (ok, y) (error, same 1) (.res v e)
  | _, _, _ => no "method" s

/-- Spock rounds to the nearest integer, with ties away from zero. For
the normalized fraction at slot 0, compare |n % d| with d - |n % d|.
The remainder has magnitude below d, so neither taking its absolute
value nor the comparison needs an integer wider than 64 bits. -/
def roundRational : Core :=
  let n := Core.op (.proj 0) [.var 0]
  let d := Core.op (.proj 1) [.var 0]
  let rem := Core.op (.arith .rem true 64) [n, d]
  let negative := fun x => Core.op (.rel .lt) [x, .lit (.int 0)]
  let mag := Core.ite (negative rem) (.op (.neg true 64) [rem]) rem
  let belowHalf := Core.op (.rel .lt) [mag, .op (.arith .sub true 64) [d, mag]]
  .ite belowHalf (.op (.arith .div true 64) [n, d])
    (.ite (negative n) (.op .ratFloor [.var 0]) (.op .ratCeil [.var 0]))

/-- The scalar heads of Spock's inherent impls, including exact aliases.
Keep Int and Nat distinct even where an argument could be coerced. -/
private def scalarOwner (env : Env) (owner : String) : Option Ty := do
  let t ← typeOf env depth (.mk (.path ⟨[⟨owner, default⟩], default⟩ []) default) |>.toOption
  match t with
  | .bool | .int | .nat => some t
  | _ => none

def Rec.method (r : Rec) (env : Env) (ls : Locals) (recv : Expr) (m : Ident) (args : List Expr)
    (s : Span) : M (Core × Ty) := do
  let (c, t) ← r.inf ls none recv
  let one := fun (o : Op) (t : Ty) => pure (mkOp o [c], t)
  let declared := fun (owner : String) => do
    let some (i, f) := callable env.funcs owner m.text | no "method" s
    let vs ← r.dotArgs env owner ls f t args s "method receiver"
    pure (Core.call i (c :: vs), ← result env owner f)
  match t, m.text, args with
  | .data d, _, _ => do
    let some (owner, _) := nth env.decls d | no "method" s
    declared owner
  | .opt _, name, _ | .res _ _, name, _ => r.payloadMethod env ls c t name args s
  | .set _, "len", [] | .seq _, "len", [] | .map _ _, "len", [] => one .len .int
  | .set _, "is_empty", [] | .seq _, "is_empty", [] | .map _ _, "is_empty", [] => one .isEmpty .bool
  | .text, "len", [] => pure (mkOp .len [TextCore.chars c], .int)
  | .text, "is_empty", [] => pure (mkOp .isEmpty [TextCore.chars c], .bool)
  | .text, "chars", [] => pure (TextCore.chars c, .seq .char)
  | .text, "concat", [a] => return (TextCore.concat c (← r.check ls .text a), .text)
  | .text, "contains", [a] | .text, "starts_with", [a] | .text, "ends_with", [a] =>
    let other ← r.check ls .text a
    return (TextCore.search m.text (TextCore.chars c) (TextCore.chars other), .bool)
  | .text, "bytes", [] => pure (.collect (TextCore.chars c) TextCore.utf8, .seq (.bits false 8))
  | .text, "byte_len", [] => pure (.op .len [.collect (TextCore.chars c) TextCore.utf8], .int)
  | .char, "code", [] => pure (c, .int)
  | .char, "is_ascii", [] => pure (mkOp (.rel .lt) [c, .lit (.int 128)], .bool)
  | .char, "len_utf8", [] => pure (.let_ c (.op .len [TextCore.utf8]), .int)
  | .char, "to_string", [] => pure (mkCon 0 [c], .text)
  | .set _, "subsets", [] => one .subsets (.set t)
  | .set (.set u), "flatten", [] => one .flatten (.set u)
  | .set (.tuple [a, b]), "domain", [] | .set (.tuple [a, b]), "range", []
  | .set (.tuple [a, b]), "transpose", [] => do
    let x := Core.op (.proj 0) [.var 0]
    let y := Core.op (.proj 1) [.var 0]
    let (value, elem) := match m.text with
      | "domain" => (x, a)
      | "range" => (y, b)
      | _ => (Core.con 0 [y, x], Ty.tuple [b, a])
    pure (.op .toSet [.collect c (.list [value])], ← setOf env elem s)
  | .set (.tuple [a, b]), "join", [e] => do
    -- Spock binds the second relation inside the first. An empty left
    -- side never evaluates e. The equality is on values, as in steps_to.
    let (d, .set (.tuple [k, v])) ← r.inf (("", .tuple [a, b]) :: ls) none e | no "relation" s
    unless (unify depth b k).isSome do no "relation" s
    let linked := Core.op .eq [.op (.proj 1) [.var 1], .op (.proj 0) [.var 0]]
    let pair := Core.con 0 [.op (.proj 0) [.var 1], .op (.proj 1) [.var 0]]
    let row := Core.ite linked (.list [pair]) (.list [])
    pure (.op .toSet [.collect c (.collect d row)], ← setOf env (.tuple [a, v]) s)
  | .set (.tuple [a, b]), "rclosure", [e] => do
    unless (unify depth a b).isSome do no "relation" s
    let nodes ← r.check ls (.set a) e
    let diag := Core.collect nodes (.list [.con 0 [.var 0, .var 0]])
    pure (.op .union [diag, .op .closure [c]], t)
  | .set (.tuple [a, b]), "closure", [] => match unify depth a b with
    | some _ => one .closure t
    | none => no "relation" s
  | .set (.tuple [a, b]), "reachable", [e] => do
    -- The target must be compatible, but the frontier has the source type.
    unless (unify depth a b).isSome do no "relation" s
    let hint := match e with | .mk (.set []) _ => some (Ty.set a) | _ => none
    let (x, u) ← r.inf ls hint e
    match unify depth u (.set a), unify depth u a with
    | some _, _ => pure (mkOp .reachable [c, ← coerce (.set a) u x s], .set a)
    | none, some _ =>
      pure (mkOp .reachable [c, mkOp .toSet [mkList [← coerce a u x s]]], .set a)
    | none, none => no "relation" s
  | .set u, "min", [] => if u.integral then one .min u else no "method" s
  | .set u, "max", [] => if u.integral then one .max u else no "method" s
  | .seq u, "map", [f] => do
    let (body, elem) ← r.callback env ls u none f (inPlace := false)
    pure (.collect c (.list [body]), .seq elem)
  | .set u, "map", [f] => do
    let (body, elem) ← r.callback env ls u none f
    pure (.op .toSet [.collect c (.list [body])], ← setOf env elem s)
  | .set u, "flat_map", [f] | .seq u, "flat_map", [f] => do
    let (body, out) ← r.callback env ls u none f (inPlace := t matches .set _)
    match t, out with
    | .set _, .set _ => pure (.op .toSet [.collect c body], out)
    | .seq _, .seq _ => pure (.collect c body, out)
    | _, _ => no "flat_map result" s
  | .set u, "filter", [f] | .seq u, "filter", [f]
  | .set u, "count", [f] | .seq u, "count", [f] => do
    let (body, _) ← r.callback env ls u (some .bool) f (inPlace := t matches .set _)
    -- Dropping elements preserves the order and multiplicity of the input.
    let kept := Core.collect c (.ite body (.list [.var 0]) (.list []))
    if m.text == "count" then pure (.op .len [kept], .int) else pure (kept, t)
  | .seq u, "find", [f] => do
    -- Choose the first matching Some, with a final None for no match.
    -- The match pushes the element above the option bound by choose.
    let (body, _) ← r.callback env (("", .opt u) :: ls) u (some .bool) f (inPlace := false)
    let xs := Core.collect c (.list [.con 1 [.var 0]])
    let test := Core.match_ (.var 0) [(.con 1 [.bind], none, body), (.con 0 [], none, .lit (.bool true))]
    pure (.choose (.op .concat [xs, .list [.con 0 []]]) test, .opt u)
  | .seq u, "all", [f] | .seq u, "any", [f]
  | .set u, "all", [f] | .set u, "any", [f] => do
    -- Qualified callbacks and assumptions can bypass specialization. As in hofs.rs,
    -- fuse only an inline predicate on an unfiltered, single-binder identity.
    -- A sequence's elements() can have the same Core shape but needs set order.
    let domain := match recv, f, c with
      | .mk (.setOf ..) _, .mk (.path _) _, _ => c
      | .mk (.setOf ..) _, _, .op .toSet [.collect d (.list [.var 0])] => d
      | _, _, _ => c
    let (body, _) ← r.callback env ls u (some .bool) f
    let quant := if m.text == "all" then Core.all else Core.exists_
    pure (quant domain body, .bool)
  | .map k _, "keys", [] => one .keys (.set k)
  | .map k v, "map_values", [f] => do
    -- A map is already the list of distinct entries in key order. Bind
    -- the value above its entry, keeping outer captures in scope.
    let (body, out) ← r.callback env (("", .tuple [k, v]) :: ls) v none f
    let value := Core.let_ (.op (.proj 1) [.var 0]) body
    pure (.collect c (.list [.con 0 [.op (.proj 0) [.var 0], value]]), .map k out)
  | .map k v, "filter", [f] | .map k v, "any", [f] | .map k v, "all", [f] => do
    let (test, _) ← r.callback env ls v (some .bool) f (some k)
    match m.text with
    | "any" => pure (.exists_ c test, .bool)
    | "all" => pure (.all c test, .bool)
    | _ => pure (.collect c (.ite test (.list [.var 0]) (.list [])), t)
  | .map k _, "contains_key", [e] => return (mkOp .hasKey [c, ← r.check ls (probe k) e], .bool)
  | .map k _, "remove", [e] => return (mkOp .remove [c, ← r.check ls (probe k) e], t)
  | .map k v, "update", [a, b] => do
    -- An empty literal takes its types from its first entry.
    let (ka, ta) ← r.inf ls (some k) a
    let (vb, tb) ← r.inf ls (some v) b
    let some k' := unify depth k ta | no "key type" s
    let some v' := unify depth v tb | no "value type" s
    let k := match k with | .never => k' | k => k
    let v := match v with | .never => v' | v => v
    pure (mkOp .put [c, ← coerce k ta ka s, ← coerce v tb vb s], ← mapOf env k v s)
  | .seq u, "update", [i, e] =>
    return (mkOp .setAt [c, ← r.check ls .int i, ← r.check ls u e], t)
  | .seq u, "push", [e] => do
    let (x, v) ← r.inf ls (some u) e
    let some u' := unify depth u v | no "element type" s
    let u := match u with | .never => u' | u => u
    pure (mkOp .push [c, ← coerce u v x s], .seq u)
  | .seq u, "head", [] => one .head u
  | .seq _, "tail", [] => one .tail t
  | .seq u, "elements", [] => do one .toSet (← setOf env u s)
  | .text, "slice", [a, b] =>
    return (TextCore.ofChars (mkOp .slice [TextCore.chars c, ← r.check ls .int a, ← r.check ls .int b]), t)
  | .seq _, "slice", [a, b] =>
    return (mkOp .slice [c, ← r.check ls .int a, ← r.check ls .int b], t)
  | .rat, "num", [] => one (.proj 0) .int
  | .rat, "den", [] => one (.proj 1) .int
  | .rat, "is_int", [] => pure (mkOp .eq [mkOp (.proj 1) [c], .lit (.int 1)], .bool)
  | .rat, "abs", [] =>
    let zero := Core.lit (ratValue 0 1)
    let neg := Core.op (.ratRel .lt) [.var 0, zero]
    pure (.let_ c (.ite neg (.op (.ratArith .sub) [zero, .var 0]) (.var 0)), .rat)
  | .rat, "trunc", [] =>
    pure (.let_ c (.op (.arith .div true 64) [.op (.proj 0) [.var 0], .op (.proj 1) [.var 0]]), .int)
  | .rat, "round", [] => pure (.let_ c roundRational, .int)
  | .rat, "floor", [] => one .ratFloor .int
  | .rat, "ceil", [] => one .ratCeil .int
  | .bits sg w, name, [e] => do
    let o ← match name with
      | "wrapping_add" => pure (Op.wrapping .add sg w)
      | "wrapping_sub" => pure (.wrapping .sub sg w)
      | "wrapping_mul" => pure (.wrapping .mul sg w)
      | "wrapping_shl" => pure (.wrappingShl sg w)
      | "wrapping_shr" => pure (.wrappingShr sg w)
      | "saturating_add" => pure (.saturating .add sg w)
      | "saturating_sub" => pure (.saturating .sub sg w)
      | "saturating_mul" => pure (.saturating .mul sg w)
      | _ => no "method" s
    pure (mkOp o [c, ← r.check ls t e], t)
  | .bits _ _, "to_int", [] => one (.cast true 64) .int
  | .float w, name, [] => match floatMethod w name with
    | some (o, u) => one (.float w o) u
    | none => no "method" s
  | .float w, name, [e] => match floatMethod2 w name with
    | some (o, u) => return (mkOp (.float w o) [c, ← r.check ls t e], u)
    | none => no "method" s
  | t, name, _ => do
    if args.isEmpty && t.integral && name == "to_rational" then
      return ← one .ratOf .rat
    -- Only Int and ranges have a built-in to_nat. On Nat this name
    -- can denote a user method that returns a different value.
    if args.isEmpty && name == "to_nat" && (match t with | .int | .range .. => true | _ => false) then
      return (← coerce .nat .int c s, .nat)
    if args.isEmpty && (match t with | .bits .. => true | _ => t.integral) then
      if let 't' :: 'o' :: '_' :: w := name.toList then
        if let some (sg, w) := fixedWidth (String.ofList w) then
          return ← one (.cast sg w) (.bits sg w)
    let [f] := env.funcs.filter fun f => f.item.name.text == name &&
      (scalarOwner env f.owner).any (sameTy depth t) | no "method" s
    declared f.owner

/-- Arms against a scrutinee's type. Only unguarded arms count toward exhaustiveness. -/
def Rec.arms {α} (env : Env) (ls : Locals) (c : Core) (t : Ty) (arms : List (Arm × Option Expr))
    (r : Rec) (body : Locals → Expr → M α) (s : Span) : M (Core × List (Pat × Option Core × α)) := do
  let rows ← arms.mapM fun (.mk p b ps, g) => do
    let (q, bs) ← pattern env depth t p
    unless distinct (bs.map (·.1)) do no "repeated name" ps
    let ls := bindAll bs ls
    pure (q, ← g.mapM (r.check ls .bool), ← body ls b)
  exhaustive env t (rows.filterMap fun (q, g, _) => if g.isNone then some q.shape else none) s
  pure (prepareArms c rows)

def Rec.block (r : Rec) (env : Env) (hint : Option Ty) : Locals → List Stmt → Expr → M (Core × Ty)
  | ls, [], tail => r.inf ls hint tail
  | ls, .let_ p ann e s :: rest, tail => do
    let (c, t) ← match ann with
      | some a => do
        r.settle ls (← typeOf env depth a) e
      | none => r.inf ls none e
    match p with
    | .mk (.path ⟨[x], _⟩) _ => do
      let (b, u) ← r.block env hint ((x.text, t) :: ls) rest tail
      pure (.let_ c b, u)
    | p => do
      let (q, bs) ← letPattern env t p s
      let (b, u) ← r.block env hint (bindAll bs ls) rest tail
      pure (.match_ c [(q, none, b)], u)
  | _, .require _ s :: _, _ => no "require in a pure block" s
  | _, .requireLet _ _ s :: _, _ => no "require in a pure block" s

def Rec.expr (r : Rec) (env : Env) (ls : Locals) (hint : Option Ty) : Expr → M (Core × Ty)
  | .mk k s => do
    -- As in Spock's reject_negative_nat, an error also where nothing evaluates it. Another negative value faults there.
    if let some .nat := hint then
      if ← writtenNegative depth (.mk k s) then no "a negative Nat" s
    let inner := match hint with | some (.set t) | some (.seq t) => some t | _ => none
    let branches := fun (e : Expr) (arms : List (Arm × Option Expr)) => do
      let (c, t) ← r.inf ls none e
      let (c, arms) ← r.arms env ls c t arms (fun ls b => pure (ls, b)) s
      let (rows, u) ← readSiblings hint arms (fun (_, _, _, b) => b) "branch types" s fun h (p, g, ls, b) => do
        let (body, ty) ← r.inf ls h b
        pure ((p, g, body), ty)
      pure (Core.match_ c rows, u)
    match k with
    | .bool b => pure (.lit (.bool b), .bool)
    | .int z => match hint with
      | some (.bits sg w) => match fit sg w z with
        | .ok v => pure (.lit v, .bits sg w)
        | _ => no "literal" s
      | _ => match fit true 64 z with
        | .ok v => pure (.lit v, .int)
        | _ => no "literal" s
    | .bitVec raw => do
      let (v, t) ← fixedLit raw s
      pure (.lit v, t)
    | .floatLit raw => match hint with
      | some .rat => decimal raw s
      | some (.float w) => floatLit raw (some w) s
      | _ => floatLit raw none s
    | .charLit c =>
      pure (.lit (.int (Int.ofNat c.toNat)), .char)
    | .strLit x =>
      pure (.lit (.ofString x), .text)
    | .selfValue => match position (· == "self") (ls.map (·.1)) with
      | some i => match nth ls i with
        | some (_, t) => pure (.var i, t)
        | none => throw (.name "self")
      | none => throw (.name "self")
    | .path p => nameOf env ls hint p s
    | .tuple xs => do
      let hints := match hint with | some (.tuple ts) => ts.map some | _ => []
      let rs ← xs.zipIdx.mapM fun (x, i) => do
        let want := (nth hints i).join
        let (c, t) ← r.inf ls want x
        -- The whole tuple is stored where it is wanted. Each part has its own type.
        pure (c, ← match want with | some want => want.settle t s | none => pure t)
      pure (mkCon 0 (rs.map (·.1)), .tuple (rs.map (·.2)))
    -- An empty literal takes the exact type supplied by its context. In
    -- particular, a right sibling of Set<Nat> can be read as Set<Int>.
    | .set [] => match hint with
      | some (.map k v) => pure (.lit (.list []), .map k v)
      | some (.set t) => return (.lit (.list []), ← setOf env t s)
      | _ => no "empty set" s
    | .seq [] => match hint with
      | some (.seq t) => pure (.lit (.list []), .seq t)
      | _ => no "empty sequence" s
    | .set xs => do
      let (cs, t) ← r.items ls inner xs s
      pure (mkOp .toSet [mkList cs], ← setOf env t s)
    | .seq xs => do
      let (cs, t) ← r.items ls inner xs s
      pure (mkList cs, .seq t)
    | .map es => r.table env ls hint es s
    | .setOf v bs f | .seqOf v bs f => do
      let ordered := match k with | .seqOf .. => true | _ => false
      -- The walk of closures writes `map` on a sequence out with this binder. No context gives a method's result a type.
      let inner := match bs with
        | [.mk (.mk (.path ⟨[x], _⟩) _) _ _] => if x.text == "x?" then none else inner
        | _ => inner
      let (steps, ls) ← r.binders env ordered ls bs
      let cond ← f.mapM (r.check ls .bool)
      let (c, t) ← r.inf ls inner v
      let t ← match inner with | some want => want.settle t s | none => pure t
      let leaf := match cond with
        | none => .list [c]
        | some g => .ite g (.list [c]) (.lit (.list []))
      let body := nest .collect steps leaf
      if ordered then pure (body, .seq t) else pure (.op .toSet [body], ← setOf env t s)
    | .mapOf key v bs => do
      let names := bs.flatMap fun | .mk p _ _ => patternNames depth p
      let keys := match key, bs with
        | .mk (.path ⟨[y], _⟩) _, [.mk (.mk (.path _) _) _ _] => [some y.text]
        | .mk (.tuple ys) _, _ => if ys.length == 1 then [] else ys.map fun
          | .mk (.path ⟨[y], _⟩) _ => some y.text
          | _ => none
        | _, _ => []
      unless !names.isEmpty && distinct names && keys == names.map some do no "table key" s
      let (steps, ls') ← r.binders env false ls bs (mapDomainHint hint key bs)
      let hv := match hint with | some (.map _ v) => some v | _ => none
      if steps.any (·.2.isSome) then
        -- A tuple pattern also binds an unnamed whole. Read the key by name,
        -- then form the set of distinct keys before evaluating any values.
        -- Two tuples can project to the same key when a field is ignored.
        let (k, .tuple ts) ← r.inf ls' none key | no "table key" s
        let tk := Ty.tuple ts
        let domain := Core.op .toSet [nest .collect steps (.list [k])]
        let locals := bindAll (names.zip ts) (("", tk) :: ls)
        let (c, tv) ← r.inf locals hv v
        let unpack := Pat.con 0 (names.map fun _ => .bind)
        let entry := Core.con 0 [.var names.length, c]
        let body := Core.match_ (.var 0) [(unpack, none, .list [entry])]
        return (.op .toMap [.collect domain body], ← mapOf env tk tv s)
      -- Plain names already yield distinct keys. The last binder is variable 0.
      let bound := ((ls'.take names.length).zipIdx.map fun ((_, t), i) => (Core.var i, t)).reverse
      let (k, tk) ← match bound with
        | [] => no "table binder" s
        | [b] => pure b
        | bs => pure (.con 0 (bs.map (·.1)), .tuple (bs.map (·.2)))
      let (c, tv) ← r.inf ls' hv v
      let tv ← match hv with | some want => want.settle tv s | none => pure tv
      pure (.op .toMap [nest .collect steps (.list [.con 0 [k, c]])], ← mapOf env tk tv s)
    | .struct p [] fs base => r.structure_ env ls hint p fs base s
    | .struct p ts fs base => do
      let [x] := p.segments | no "record type" s
      let some name := dataName x.text ts | no "record arguments" s
      let some d := declAt env name | no "record type" s
      let .data i ← typeOf env depth (.mk (.path p ts) s) | no "record type" s
      unless i == d do no "record type" s
      let .struct ds ← decl env d | no "record type" s
      r.record ls d 0 (← fieldTypes env ds) fs base s
    | .call (.mk (.path p) _) args => do r.call env ls hint p (← plain args s) s
    | .method recv m args => do r.method env ls recv m (← plain args s) s
    | .field b f => do
      let (c, t) ← r.inf ls none b
      let .data d := t | no "field read" s
      let .struct ds ← decl env d | no "field read" s
      if let some i := position (· == f.text) (ds.map (·.name.text)) then
        let some fd := nth ds i | no "unknown field" f.span
        return (mkOp (.proj i) [c], ← typeOf env depth fd.ty)
      let some (owner, _) := nth env.decls d | no "field read" s
      unless env.derived.contains (owner, f.text) do no "unknown field" f.span
      let some (i, getter) := callable env.funcs owner f.text | no "unknown field" f.span
      unless getter.selfParam.isSome && getter.params.isEmpty && getter.typeParams.isEmpty do
        no "derived field" f.span
      pure (.call i [c], ← result env owner getter)
    | .component b i _ => do
      let (c, t) ← r.inf ls none b
      let .tuple ts := t | no "component" s
      let some u := nth ts i | no "component" s
      pure (mkOp (.proj i) [c], u)
    | .index b i => do
      let (c, t) ← r.inf ls none b
      match t with
      | .map k v => return (mkOp .get [c, ← r.check ls k i], v)
      | .seq u => pure (mkOp .at [c, ← r.check ls .int i], u)
      | .text => pure (mkOp .at [TextCore.chars c, ← r.check ls .int i], .char)
      | _ => no "index" s
    | .unary .not e => do
      let (c, t) ← r.inf ls none e
      match t with
      | .bits sg w =>
        -- XOR with all ones at the operand's type. Signed all ones denotes -1.
        let mask := if sg then -1 else highest false w
        pure (mkOp (.bitXor sg w) [c, .lit (.int mask)], t)
      | _ => return (mkOp .not [← coerce .bool t c (SourceSem.exprSpan e)], .bool)
    | .unary .neg e => do
      -- `-128` where an `i8` is wanted is one literal: `128` is not an `i8`.
      if let .mk (.int z) _ := e then
        if let some (.bits sg w) := hint then
          let .ok v := fit sg w (-z) | no "literal" s
          return (.lit v, .bits sg w)
      let (c, t) ← r.inf ls none e
      match t with
      | .bits sg w => pure (mkOp (.neg sg w) [c], t)
      | .float w => pure (mkOp (.float w .neg) [c], t)
      | .rat => pure (mkOp (.ratArith .sub) [.lit (ratValue 0 1), c], .rat)
      | t => if t.integral then pure (mkOp (.neg true 64) [c], .int) else no "negation" s
    | .binary op a b => r.binary ls hint op a b s
    | .range a b inc =>
      return (mkOp (.range inc) [← r.check ls .int a, ← r.check ls .int b], .set .int)
    | .if_ c (.mk ss t _) (some o) => do
      let c ← r.check ls .bool c
      let then_ := fun h => r.block env h ls ss t
      let otherFirst := hint.isNone && needsContext depth t && !needsContext depth o
      let ((x, tx), (y, ty)) ← if otherFirst then do
          let y ← r.inf ls none o
          pure (← then_ (some (sibling depth y.2)), y)
        else do
          let x ← then_ hint
          pure (x, ← r.inf ls (some (hint.getD (sibling depth x.2))) o)
      let some u := unify depth tx ty | no "branch types" s
      let (first, other) := if otherFirst then (ty, tx) else (tx, ty)
      -- As in `lower_if_branches`, branches of one type give that type, also where another is wanted.
      let u ← match hint with
        | some want => do
          let a ← want.settle tx s
          let b ← want.settle ty s
          pure (if u.integral || !want.decided then u else if sameTy depth a b then a else want)
        | none =>
          if u.integral || !first.decided then pure u
          else joinSiblings first [other] s
      pure (.ite c x y, u)
    | .match_ e arms => branches e (arms.map (·, none))
    | .guardedMatch e arms => branches e arms
    | .block (.mk ss t _) => r.block env hint ls ss t
    | .quant q bs (.mk ss tail bs') => do
      let (steps, ls') ← r.binders env (match q with | .sum => true | _ => false) ls bs
      let (c, t) ← r.block env none ls' ss tail
      match q, steps with
      | .sum, _ => do
        unless t.integral do no "sum" s
        -- As in Spock, only Nat summands make a Nat sum. Ranges sum to Int.
        let total := match t with | .nat => Ty.nat | _ => Ty.int
        pure (.op .sum [nest .collect steps (.list [c])], total)
      | .all, _ => return (nest .all steps (← coerce .bool t c bs'), .bool)
      | .exists_, _ => return (nest .exists_ steps (← coerce .bool t c bs'), .bool)
      | .choose, [_] => do
        -- The binder pushes the whole element first, then any pattern names.
        -- Only the predicate sees the parts. The result is the whole element.
        let some (_, u) := (ls'.take (ls'.length - ls.length)).getLast? | no "choose" s
        return (nest .choose steps (← coerce .bool t c bs'), u)
      | .choose, _ => no "choose" s
    | _ => no "expression" s

/-! ## Actions -/

def Rec.actionBlock (r : Rec) (env : Env) (state : Ty) : Locals → List Stmt → Expr → M Act
  | ls, [], tail => r.act ls state tail
  | ls, .require c _ :: rest, tail => do
    pure (.require (← r.check ls .bool c) (← r.actionBlock env state ls rest tail))
  | ls, .requireLet p e s :: rest, tail => do
    let (c, t) ← r.inf ls none e
    let (q, bs) ← pattern env depth t p
    unless distinct (bs.map (·.1)) do no "repeated name" s
    if ← covers env budget [t] [[q.shape]] then no "this pattern guards nothing" s
    pure (.match_ true (q.input c) [(q.test, none, ← r.actionBlock env state (bindAll bs ls) rest tail)])
  | ls, .let_ p ann e s :: rest, tail => do
    let ann ← ann.mapM (typeOf env depth)
    -- `one_of` and an action call bind once for each choice.
    if let .mk (.call (.mk (.path ⟨[f], _⟩) _) args) _ := e then
      if f.text == "one_of" then
        let [set] ← plain args s | no "one_of" s
        let .mk (.path ⟨[x], _⟩) _ := p | no "one_of binds a name" s
        let (c, .set has) ← r.inf ls (ann.map .set) set | no "one_of" s
        let t := ann.getD has
        let c ← coerce (.set t) (.set has) (← r.choice ls set c) s
        let .set t ← Ty.settle (.set t) (.set has) s | no "one_of" s
        return .any c (← r.actionBlock env state ((x.text, t) :: ls) rest tail)
    if let some (a, t) ← r.action? env ls e then
      if let some u := ann then
        unless sameTy depth t u do no "action type" s
      match p with
      | .mk (.path ⟨[x], _⟩) _ =>
        return .bind a (← r.actionBlock env state ((x.text, t) :: ls) rest tail)
      | .mk .wild _ =>
        return .bind a (← r.actionBlock env state (("", t) :: ls) rest tail)
      | _ =>
        -- As in lower_step_stmt, keep the whole result in a fresh slot. Each
        -- choice binds its own fields, and the action runs only once.
        let (q, bs) ← letPattern env t p s
        let body ← r.actionBlock env state (bindAll bs (("", t) :: ls)) rest tail
        return .bind a (.match_ false (.var 0) [(q, none, body)])
    let (c, t) ← match ann with
      | some t => r.settle ls t e
      | none => r.inf ls none e
    match p with
    | .mk (.path ⟨[x], _⟩) _ =>
      return .let_ c (← r.actionBlock env state ((x.text, t) :: ls) rest tail)
    | p => do
      let (q, bs) ← letPattern env t p s
      return .match_ false c [(q, none, ← r.actionBlock env state (bindAll bs ls) rest tail)]

def Rec.action (r : Rec) (env : Env) (ls : Locals) (state : Ty) : Expr → M Act
  | e@(.mk k s) => do
    let branches := fun (e : Expr) (arms : List (Arm × Option Expr)) => do
      let (c, t) ← r.inf ls none e
      let (c, rows) ← r.arms env ls c t arms (fun ls b => r.act ls state b) s
      pure (Act.match_ false c rows)
    match k with
    | .block (.mk ss t _) => r.actionBlock env state ls ss t
    | .if_ c (.mk ss t _) (some o) => do
      pure (.ite (← r.check ls .bool c) (← r.actionBlock env state ls ss t) (← r.act ls state o))
    | .match_ e arms => branches e (arms.map (·, none))
    | .guardedMatch e arms => branches e arms
    | .any bs body => do
      apart [] bs
      let (steps, ls) ← r.bindersOf env false true ls bs none
      let a ← match body with
        | .arms as => do pure (Act.arms (← as.mapM (r.act ls state)))
        | .block (.mk ss t _) => r.actionBlock env state ls ss t
      pure (nestAct steps a)
    -- Every outcome of a random draw is a successor. Its probability is not a safety fact.
    | .random x set (.mk ss t _) => do
      let (c, .set u) ← r.inf ls none set | no "random" s
      let ls := (x.text, u) :: ls
      let (b, v) ← r.block env (some state) ls ss t
      pure (.any c (.ret (← coerce state v b s)))
    | _ => do
      match ← r.action? env ls e with
      -- Nothing is stored between the two actions, so there is no place to check a `Nat`.
      | some (a, t) => if sameTy depth t state then pure a else no "action type" s
      | none => do pure (.ret (← r.check ls state e))

def elaborator : Nat → Env → Rec
  | 0, _ => ⟨fun _ _ _ => .error .fuel, fun _ _ _ => .error .fuel⟩
  | n + 1, env =>
    let r := elaborator n env
    ⟨fun ls hint e => r.expr env ls hint e, fun ls state e => r.action env ls state e⟩

/-- `elaborator` for compiled code, which would build every level of the fuel before the first step. -/
def elaboratorLazy : Nat → Env → Rec
  | 0, _ => ⟨fun _ _ _ => .error .fuel, fun _ _ _ => .error .fuel⟩
  | n + 1, env => ⟨fun ls hint e => (elaboratorLazy n env).expr env ls hint e,
      fun ls state e => (elaboratorLazy n env).action env ls state e⟩

@[csimp] theorem elaborator_lazy : @elaborator = @elaboratorLazy := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => funext env; rw [elaborator, elaboratorLazy, ih]

/-- How deep an expression may nest: as deep as the engine's parser takes. -/
def elabFuel : Nat := 12000

/-! ## Names that source may not take -/

def builtinTypes : List String :=
  ["Bool", "Int", "Nat", "Rational", "Set", "Map", "Seq", "Option", "Result", "Temporal", "Fairness",
   "Char", "String", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f8", "f16", "f32", "f64"]

def builtinNames : List String :=
  ["None", "Some", "Ok", "Err", "maps", "enabled", "steps_to", "one_of", "always", "eventually",
   "leads_to", "weakly_fair", "strongly_fair"]

/-- The name that a declaration has in its own file. -/
def unqualified (x : String) : String :=
  String.ofList (x.toList.reverse.takeWhile fun c => c != '#' && c != ':').reverse

/-- Of each declaration, its name and, for a variant, the names of its constructors. -/
def constructorsOf (ds : List (String × Decl)) : List (String × Option (List String)) :=
  ds.map fun (name, d) => (name, match d with | .variant cs => some (cs.map (·.name.text)) | _ => none)

/-- A linker gives the declarations of another file qualified names and leaves a built-in name as written. Does one of
them take such a name, or does the entry take one over beside them? Model atoms are names of the entry, which no
linker renames, so they play no part. -/
def linkedReserved (env : Env) (consts : List String) (ownRational : Bool) : Bool :=
  let decls := constructorsOf env.decls
  let aliases := env.aliases.map (·.1)
  let names := decls.map (·.1) ++ aliases ++ env.genericAliases.map (·.1)
  let callables := env.funcs ++ env.acts
  let ctors := decls.flatMap fun d => d.2.getD []
  let free := callables.filterMap fun c => if c.owner == "" then some c.item.name.text else none
  let width := fun (d : String × Option (List String)) => d.2.isSome && (fixedWidth d.1).isSome
  let types := (decls.filter (!width ·)).map (·.1) ++ aliases.filter (· != "Char")
  -- A use of such a name, as written, would read as the built-in one.
  names.any (fun x => qualified x && builtinTypes.contains (unqualified x)) ||
    (ctors ++ free ++ consts).any (fun x => qualified x && builtinNames.contains (unqualified x)) ||
    -- Nor can the reader tell which file a use means where the entry itself takes the name over.
    (names ++ consts ++ callables.flatMap fun c => [c.owner, c.item.name.text]).any qualified &&
      (types.contains "Result" || aliases.contains "Char" || ownRational || decls.any width ||
        types.any (fun t => t == "Some" || t == "None") ||
        ctors.any (fun x => x == "Ok" || x == "Err" || x == "Some" || x == "None"))

/-- Reject collisions with built-in names unless the reader can distinguish their uses.

A source type named `Result` shadows the built-in type, including at uses with type arguments.
Qualified `Some` and `None` use their named variant. Bare Option values keep their built-in meaning.
A source may have its own constructor `Ok` or `Err`, its own alias `Char` or its own struct `Rational`. In Rust
a declared type owns its namespace. A local `Char` alias leaves character and string literals
unchanged. A local `Rational` names a record in annotations and qualified calls. Integer
conversions still produce built-in rationals. The reader refuses a built-in `Result` beside
a source's own result constructors. With a second file, `linkedReserved` refuses more. -/
def unreserved (env : Env) (consts : List String) : M Env := do
  let variants := env.decls.flatMap fun (_, d) => match d with
    | .variant cs => cs.map (·.name.text)
    | _ => []
  let atoms := env.decls.flatMap fun (_, d) => match d with | .atoms ls => ls | _ => []
  let resultCtor := fun (name : String) => name == "Ok" || name == "Err"
  let ctors := variants.filter (fun x => !resultCtor x && x != "Some" && x != "None") ++ atoms
  let free := (env.funcs ++ env.acts).filterMap fun c =>
    if c.owner == "" then some c.item.name.text else none
  let ownRational := match lookup "Rational" env.decls with
    | some (.struct _) => true
    | _ => false
  -- A variant can still supply constructors under that name, e.g. u8::Start.
  let checked := env.decls.filterMap fun (name, d) => match d with
    | .variant _ => if (fixedWidth name).isSome then none else some name
    | _ => some name
  let types := checked ++ (env.aliases.map (·.1)).filter (· != "Char")
  if env.genericAliases.any (fun (name, _) => builtinTypes.contains name) ||
      types.any (fun t => builtinTypes.contains t && t != "Result" && !(ownRational && t == "Rational"))
      || (ctors ++ free ++ consts).any builtinNames.contains
      || linkedReserved env consts ownRational then
    throw (.frame "reserved name")
  pure { env with
    ownResult := types.contains "Result" || variants.any resultCtor
    ownChar := (env.aliases.map (·.1)).contains "Char"
    ownRational }

/-! ## Linking the reached functions -/

def parameters (env : Env) (c : Callable) : M Locals := do
  let ps ← c.item.params.mapM fun | .mk x t _ => do pure (x.text, ← typeOf env.declared depth t)
  let self ← match c.item.selfParam with
    | some _ => match declAt env c.owner with
      | some i => pure [("self", Ty.data i)]
      | none => do
        let some t := scalarOwner env c.owner | throw (.frame "impl type")
        pure [("self", t)]
    | none => pure []
  unless distinct (ps.map (·.1)) do throw (.frame "repeated parameter")
  pure (bindAll (self ++ ps) [])

def functionBody (env : Env) (ret : Ty) (f : FnItem) : Expr :=
  returnBlock env ret f.body f.span

def compileFn (env : Env) (c : Callable) : M Core := do
  let env := scopeOf env c
  unless c.item.typeParams.isEmpty do throw (.frame "generic function")
  let ls ← parameters env c
  let ret ← typeOf env.declared depth c.item.ret
  (elaborator elabFuel env).check ls ret (functionBody env ret c.item)

def compileAct (env : Env) (c : Callable) : M Act := do
  let env := scopeOf env c
  unless c.item.typeParams.isEmpty do throw (.frame "generic function")
  let ls ← parameters env c
  (elaborator elabFuel env).act ls (← typeOf env.declared depth c.item.ret)
    (.mk (.block c.item.body) c.item.span)

/-- A table entry, by table (`true` for actions) and index. -/
abbrev Entry := Bool × Nat

mutual
def coreCalls : Nat → Core → List Entry
  | 0, _ => []
  | n + 1, e =>
    let go := fun (es : List Core) => es.flatMap (coreCalls n)
    match e with
    | .lit _ | .var _ | .unused => []
    | .op _ as | .con _ as | .list as => go as
    | .ite a b c => go [a, b, c]
    | .let_ a b | .all a b | .exists_ a b | .choose a b | .collect a b => go [a, b]
    | .call f as => (false, f) :: go as
    | .match_ e arms => go (e :: arms.flatMap fun (_, g, b) => g.toList ++ [b])
    | .store _ e => go [e]
    | .enabled a => actCalls n a
def actCalls : Nat → Act → List Entry
  | 0, _ => []
  | n + 1, a =>
    let go := fun (es : List Core) => es.flatMap (coreCalls n)
    match a with
    | .ret e => go [e]
    | .require e a | .let_ e a | .any e a => go [e] ++ actCalls n a
    | .ite c a b => go [c] ++ actCalls n a ++ actCalls n b
    | .arms as => as.flatMap (actCalls n)
    | .call f as => (true, f) :: go as
    | .bind a b => actCalls n a ++ actCalls n b
    | .match_ _ e arms => go (e :: arms.flatMap fun (_, g, _) => g.toList) ++
        arms.flatMap fun (_, _, b) => actCalls n b
    | .unused => []
end

def sameEntry (a b : Entry) : Bool := a.1 == b.1 && Nat.beq a.2 b.2

/-- Compile what the roots reach. Any refusal on the way refuses the whole model. -/
def reached (env : Env) : Nat → List Entry → List (Entry × (Core ⊕ Act)) →
    M (List (Entry × (Core ⊕ Act)))
  | _, [], done => pure done
  | 0, _ :: _, _ => .error .fuel
  | n + 1, e :: rest, done => do
    if done.any (sameEntry e ·.1) then return ← reached env n rest done
    if e.1 then
      let some c := nth env.acts e.2 | throw (.frame "action")
      let a ← compileAct env c
      reached env n (actCalls budget a ++ rest) ((e, .inr a) :: done)
    else
      let some c := nth env.funcs e.2 | throw (.frame "function")
      let b ← compileFn env c
      reached env n (coreCalls budget b ++ rest) ((e, .inl b) :: done)

def link (env : Env) (roots : List Entry) : M Prog := do
  let done ← reached env budget roots []
  let find := fun (e : Entry) => (show Option (Core ⊕ Act) from (done.find? (sameEntry e ·.1)).map (·.2))
  pure {
    funcs := (List.range env.funcs.length).map fun i => match find (false, i) with
      | some (.inl c) => c
      | _ => .unused
    acts := (List.range env.acts.length).map fun i => match find (true, i) with
      | some (.inr a) => a
      | _ => .unused
    defs := [] }

/-! ## Declarations that nothing reaches

Spock reads every declaration of a source before the first state, also a function that nothing calls and an alias that
nothing names. So an error there is one of every model of the source. `link` reads only what the roots reach, and
`linkModel` reads the rest. What cannot be read could be such an error, so it refuses the model too. Spock reads a
generic function, or one of a built-in type or an alias, only where a call makes a copy of it. -/

namespace Bounds

/-- Both ends of every range type in a node have a value. The range may be empty. -/
def check (env : Env) : Nat → Node → M Unit
  | 0, _ => .error .fuel
  | n + 1, x => match x with
    | .type (.mk (.range a b _) _) => do
      let _ ← bound env depth a
      let _ ← bound env depth b
      pure ()
    | x => (parts x).forM (check env n)

def checkAll (env : Env) (xs : List Node) : M Unit := xs.forM (check env depth)

/-- The function gives a formula. Spock reads one only for a model that has it as a property. -/
def formula (f : FnItem) : Bool := match f.ret with
  | .mk (.path ⟨[x], _⟩ []) _ => x.text == "Temporal" || x.text == "Fairness"
  | _ => false

/-- The parameters that hold a function. -/
def heldOf (f : FnItem) : List (Ident × List TypeExpr × TypeExpr × Span) := f.params.filterMap fun
  | .mk y (.mk (.fnType ts r) _) s => some (y, ts, r, s)
  | _ => none

/-- Parameters of these types, with names that no source can write. -/
def numbered (ts : List TypeExpr) (s : Span) : List Param :=
  ts.zipIdx.map fun (t, i) => .mk ⟨"p?" ++ toString i, s⟩ t s

/-- The environment that the rest is read in. A parameter that holds a function is a free function of its type, and hides
one of its name. -/
def held (env : Env) (f : FnItem) : Env :=
  let hs := heldOf f
  { env with
    held := hs.map (·.1.text)
    funcs := hs.map (fun (y, ts, r, s) =>
      ⟨"", { f with isSpec := false, kind := .fn, name := y, selfParam := none, params := numbered ts s, ret := r }⟩) ++ env.funcs
    acts := env.acts.filter fun c => !(c.owner == "" && hs.any (·.1.text == c.item.name.text)) }

/-- A `?` in the condition of a returned `if` is read as one in a `let` before it, which has the same types. The program
has no meaning for it, so this is for the rest only. -/
def conditions : Nat → Expr → Expr
  | n + 1, .mk (.if_ c (.mk ss t b) (some e)) s =>
    let whole := fun c => Expr.mk (.if_ c (.mk ss (conditions n t) b) (some (conditions n e))) s
    if leavesEarly depth c then
      let x : Path := ⟨[⟨"c?", s⟩], s⟩
      .mk (.block (.mk [.let_ (.mk (.path x) s) none c s] (whole (.mk (.path x) s)) s)) s
    else whole c
  | n + 1, .mk (.block (.mk ss t b)) s => .mk (.block (.mk ss (conditions n t) b)) s
  | _, e => e

/-- A returned closure, as its parameters with their types, its own result type and its body. -/
def returned : Expr → Option (List (Pattern × Option TypeExpr) × Option TypeExpr × Expr)
  | .mk (.closure ps e) _ => some (ps.map fun | .mk x t s => (.mk (.path ⟨[x], s⟩) s, some t), none, e)
  | .mk (.lambda .fn ps t e) _ => some (ps.map fun | .mk p t _ => (p, t), t, e)
  | _ => none

/-- The function without parameters that hold a function (`held` has them). One that returns a closure is read as the
function that takes the closure's parameters too. Any other way to return a function is refused. -/
def opened (env : Env) (c : Callable) : M Callable := do
  let env := { env.declared with owner := c.owner }
  let f := c.item
  unless distinct (f.params.map fun | .mk x _ _ => x.text) do no "repeated parameter" f.span
  (heldOf f).forM fun (_, ts, r, _) => (r :: ts).forM fun t => do let _ ← typeOf env depth t
  let params := f.params.filter fun | .mk _ (.mk (.fnType ..) _) _ => false | _ => true
  let .mk ss e s := f.body
  let .mk (.fnType ts r) _ := f.ret | return { c with item := { f with params, body := .mk ss (conditions depth e) s } }
  -- Spock reads the closure as a function, also where an action returns it. Its body would be read as the action's.
  unless f.kind == .fn do no "a returned function" s
  let some (ps, own, body) := returned e | no "a returned function" s
  -- A failed `?` before the closure would return no function.
  if leavesEarly depth (.mk (.block (.mk ss (.mk (.int 0) s) s)) s) then no "a returned function" s
  unless ps.length == ts.length && distinct (ps.flatMap fun (p, _) => patternNames depth p) do no "a returned function" s
  ((own, r) :: (ps.zip ts).map fun ((_, t), u) => (t, u)).forM fun (t, u) => do
    if let some t := t then
      unless sameTy depth (← typeOf env depth t) (← typeOf env depth u) do no "a returned function" s
  let lets := ps.zipIdx.map fun ((p, _), i) =>
    Stmt.let_ p none (.mk (.path ⟨[⟨"p?" ++ toString i, s⟩], s⟩) s) s
  return { c with item := { f with params := params ++ numbered ts s, ret := r, body := .mk (ss ++ lets) body s } }

/-- `Specialize` made a copy of this function for the closures that a call gives it. The copy is read, with this body. -/
def copied (env : Env) (c : Callable) : Bool :=
  c.owner == "" && !(heldOf c.item).isEmpty &&
    env.funcs.any fun d => d.owner == "" && (c.item.name.text ++ "<").toList.isPrefixOf d.item.name.text.toList

/-- The signature and the body of a function that is not compiled. -/
def callable (env : Env) (c : Callable) : M Unit := do
  let f := c.item
  if f.typeParams.isEmpty then
    checkAll env.declared (.type f.ret :: f.params.map ofParam)
    checkAll env (ofBlock f.body)
    if formula f then
      let .mk ss _ _ := f.body
      unless f.kind == .fn && f.selfParam.isNone && f.params.isEmpty && ss.isEmpty do no "a formula with parameters" f.span
    else if !copied env c && (c.owner == "" || (declAt env c.owner).isSome) then
      let c ← opened (held env f) c
      match f.kind with
      | .fn => let _ ← compileFn (held env f) c
      | .action => let _ ← compileAct (held env f) c

/-- The names that Spock's `bare_alias_step` looks up as a declaration, although they are types anywhere else. -/
def unaliased : List String := ["Char", "String", "Rational", "f8", "f16", "f32", "f64"]

/-- The type of an alias. A function type has no `Ty`, so this reads the types in it. `checkAll` reads the ranges. -/
def aliased (env : Env) : Nat → TypeExpr → M Unit
  | 0, _ => .error .fuel
  | n + 1, t@(.mk k _) => match k with
    | .fnType ts r => (r :: ts).forM (aliased env n)
    | .tuple ts => ts.forM (aliased env n)
    | .range .. => pure ()
    | _ => do let _ ← typeOf env depth t

/-- What `link` did not compile. `check` does not follow a name to its alias, so the body of each generic alias is read
here, used or not. Spock reads one only where it is used, so it takes an unused one that is refused here. -/
def rest (env : Env) (p : Prog) : M Unit := do
  checkAll env.declared (env.aliases.map (.type ·.2) ++ env.genericAliases.map (.type ·.2.2))
  env.aliases.forM fun (_, t) => do
    if let .mk (.path ⟨[x], _⟩ []) s := t then
      if unaliased.contains x.text && (declAt env x.text).isNone && (lookup x.text env.aliases).isNone then no "type" s
    aliased { env.declared with owner := "" } depth t
  (env.funcs.zip p.funcs).forM fun | (c, .unused) => callable env c | _ => pure ()
  (env.acts.zip p.acts).forM fun | (c, .unused) => callable env c | _ => pure ()

end Bounds

/-- The program of a model: what the roots reach, if the rest of the source can be read. -/
def linkModel (env : Env) (roots : List Entry) : M Prog := do
  let p ← link env roots
  Bounds.rest env p
  pure p

theorem linkModel_link {env roots p} (h : linkModel env roots = .ok p) : link env roots = .ok p := by
  unfold linkModel at h
  cases e : link env roots with
  | error => rw [e] at h; cases h
  | ok q =>
    rw [e] at h
    cases r : Bounds.rest env q with
    | error => simp only [Bind.bind, Except.bind, r] at h; cases h
    | ok => simp only [Bind.bind, Except.bind, r, Pure.pure, Except.pure] at h; exact h

end F0.V11
