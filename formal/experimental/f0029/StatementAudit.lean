import Lean

/- Statement audit for the F0029 public endpoints (#577). The axiom
audit (`Induction.audit`) covers proofs. This audit covers what a
statement asks the reader to assume: binders, the fields of binder
types, conditions inside the conclusion, constants the kernel cannot
see through and the instances that `decide` reduces. Each finding must
match a reviewed ledger entry exactly, or the audit fails. -/
namespace F0029.StatementAudit
open Lean Meta

inductive Kind where
  /-- A binder of the endpoint's own type. -/
  | hypothesis
  /-- A Prop or evidence field of a binder's structure type. -/
  | field
  /-- A Prop antecedent inside the conclusion (`A → B` on the guarantee side). -/
  | conditional
  /-- An opaque, axiom, extern or implemented_by constant outside the core library. -/
  | opaque
  /-- The head of a `Decidable` instance reduced by `decide` in the proof. -/
  | decidable
  /-- A leaf of the guarantee the walk does not open further, such as an
  equation: one obligation the statement states, keyed by its occurrence
  (the conjunct, implication conclusion, quantified body, existential or
  constructor field it sits in) and head, with a digest of its own. -/
  | obligation
  /-- A closed premise that is false, so the statement says nothing. -/
  | vacuous
  /-- The whole statement with its non-core definitions. One per endpoint. -/
  | statement
  deriving BEq, Repr, Inhabited, Hashable

def Kind.tag : Kind → String
  | .hypothesis => "hypothesis"
  | .field => "field"
  | .conditional => "conditional"
  | .opaque => "opaque"
  | .decidable => "decidable"
  | .obligation => "obligation"
  | .vacuous => "vacuous"
  | .statement => "statement"

/-- `key` names the premise by position and head symbol. `detail` is
its printed type, for review only. `hash` is the structural hash of the
premise itself, mixed with the hash of the endpoint's non-core definition
closure, and the ledger pins it. An obligation's hash is its own, unmixed,
and `reach` hashes the definitions it mentions, transitively, so a change to
one of them moves that obligation too. `full` is an obligation's printed
type with nothing elided, which the reviewed table pins by SHA-256. Zero
means the key alone identifies it. -/
structure Finding where
  kind : Kind
  key : String
  detail : String := ""
  hash : UInt64 := 0
  reach : UInt64 := 0
  uses : Array Name := #[]
  full : String := ""
  deriving BEq, Repr, Inhabited

def hex (h : UInt64) : String :=
  String.ofList ((List.range 16).reverse.map fun i =>
    "0123456789abcdef".toList[((h >>> (4 * i).toUInt64) &&& 15).toNat]!)

def Finding.digest (f : Finding) : String :=
  if f.hash == 0 then "-" else if f.reach == 0 then hex f.hash else s!"{hex f.hash}.{hex f.reach}"

def Finding.render (f : Finding) : String :=
  s!"{f.kind.tag}\t{f.key}\t{f.digest}\t{f.detail}"

/-- How a reviewed premise is discharged. A vacuous finding has no entry. -/
inductive Discharge where
  /-- The named endpoint closes this premise in its own proof term. -/
  | construction (consumer : Name)
  /-- A named runtime check in the installed driver compares it with the request. -/
  | runtime (check : String)
  /-- A data binder, or a range restriction the claim states as its domain. -/
  | domain (why : String)
  /-- A condition that is part of the meaning of the semantic definition it sits in. -/
  | semantic (why : String)
  /-- An instance whose `decide` the stock kernel reduces. -/
  | kernel
  deriving Repr, Inhabited

structure Entry where
  endpoint : Name
  kind : Kind
  key : String
  digest : String
  discharge : Discharge
  deriving Inhabited

/-- Only the pinned toolchain's prelude and library. The kernel and these
modules are already trusted by the axiom audit. -/
def core (m : Name) : Bool :=
  [`Init, `Std, `Lean].any (·.isPrefixOf m)

def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.bind fun i => env.header.moduleNames[i.toNat]?

def inCore (env : Environment) (n : Name) : Bool :=
  (moduleOf env n).any core

def head (e : Expr) : String :=
  match e.consumeMData.getAppFn with
  | .const n _ => toString n
  | .forallE .. => "∀"
  | .fvar _ => "local"
  | _ => "term"

def pp (e : Expr) : MetaM String := do
  -- Elide deep subterms. A ledger key must not spell out request data
  -- such as a trace. The vacuity check still sees the whole premise. Full
  -- names keep the text independent of the namespaces open at the call.
  let fmt ← withOptions (fun o => (((o.setBool `pp.fieldNotation false).setBool `pp.fullNames true).setBool
      `pp.deepTerms false).insert
      `pp.deepTerms.threshold (.ofNat 8)) <|
    ppExpr e
  return (toString fmt).replace "\n" " " |>.splitOn " " |>.filter (· ≠ "") |> " ".intercalate

/-- The whole term, implicit arguments and universes included, on one line.
Only the SHA-256 of this text enters the reviewed table. -/
def ppFull (e : Expr) : MetaM String := do
  let fmt ← withOptions (fun o => ((((((o.setBool `pp.fieldNotation false).setBool `pp.fullNames true).setBool
      `pp.deepTerms true).setBool `pp.explicit true).setBool `pp.universes true).setBool
      `pp.proofs true).insert `pp.maxSteps (.ofNat 100000000)) <|
    ppExpr e
  return (toString fmt).replace "\t" " " |>.replace "\n" " " |>.splitOn " " |>.filter (· ≠ "")
    |> " ".intercalate

/-- Metadata and local names are not part of the statement. Literals are:
`0 < n` and `2 < n` state different domains. -/
partial def normalize (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (normalize b)
    | _ => none

/-- The printed premise and the hash of the whole expression, with the
locals in scope abstracted. Nothing is elided from the hash. -/
def describe (t : Expr) : MetaM (String × UInt64) := do
  let t ← instantiateMVars t
  let h := (normalize (t.abstract (← getLCtx).getFVars)).hash
  return (← pp t, if h == 0 then 1 else h)

def finding (kind : Kind) (key : String) (t : Expr) : MetaM Finding := do
  let (detail, hash) ← describe t
  if kind != .obligation then return { kind, key, detail, hash }
  let t ← instantiateMVars t
  return { kind, key, detail, hash, uses := t.getUsedConstants, full := ← ppFull t }

/-! ### Binder types -/

/-- The kernel's verdict that two terms are definitionally equal. Meta's
reduction may take a smart-unfolding auxiliary that the kernel never
reads, so a reduct the walk opens is checked here first. -/
def kernelAgrees (a b : Expr) : MetaM Bool := do
  return Kernel.isDefEqGuarded (← getEnv) (← getLCtx) a b

/-- Meta's `isProp`, confirmed by the kernel. A smart-unfolding auxiliary
could make a proposition's type reduce to data in Meta and so keep the
proposition out of the walk, or out of the vacuity check. -/
def isPropKernel (t : Expr) : MetaM Bool := do
  let byMeta ← isProp t
  let t ← instantiateMVars t
  let env ← getEnv
  let lctx ← getLCtx
  let kernel := match Kernel.check env lctx t with
    | .ok ty => match Kernel.whnf env lctx ty with
      | .ok (.sort u) => some u.normalize.isZero
      | .ok _ => some false
      | .error _ => none
    | .error _ => none
  unless kernel == some byMeta do
    throwError "the kernel does not confirm whether {t} is a proposition"
  return byMeta

/-- `whnfD` of a type, checked by the kernel. A type whose head Meta reads
differently from the kernel would hide the fields of its structure. -/
def whnfKernel (e : Expr) : MetaM Expr := do
  let e' ← whnfD e
  unless e' == e || (← kernelAgrees e e') do
    throwError "the kernel does not reduce {e} to {e'}"
  return e'

/-- Prop fields and indexed evidence fields of a structure type, recursively
through structure-typed fields. A `Checked` binder carries its typing
derivations this way, so they count as premises too. -/
partial def structureFields (path : String) (t : Expr) (seen : List Name) :
    MetaM (Array Finding) := do
  let t ← whnfKernel t
  let .const s _ := t.getAppFn | return #[]
  let env ← getEnv
  unless isStructure env s && !seen.contains s && !inCore env s do return #[]
  let some info := getStructureInfo? env s | return #[]
  let .inductInfo ind := (← getConstInfo s) | return #[]
  let [ctor] := ind.ctors | return #[]
  let ctorType ← instantiateForall (← inferType (mkAppN (.const ctor t.getAppFn.constLevels!)
    (t.getAppArgs.take ind.numParams))) #[]
  forallTelescope ctorType fun fields _ => do
    let mut out := #[]
    for x in fields, name in info.fieldNames do
      let ft ← inferType x
      let here := s!"{path}.{s}.{name}"
      if ← isPropKernel ft then
        out := out.push (← finding .field here ft)
      else
        let fh ← whnfKernel ft
        if let .const i _ := fh.getAppFn then
          if let some (.inductInfo ii) := env.find? i then
            if !isStructure env i && ii.numIndices > 0 then
              out := out.push (← finding .field here ft)
        out := out ++ (← structureFields here ft (s :: seen))
    return out

/-! ### The conclusion -/

/-- Props the decomposition reports as atoms. `Not` stays an atom, so a
refutation is not read as a premise. -/
def atomic : List Name :=
  [``Eq, ``Ne, ``Not, ``HEq, ``Iff, ``True, ``False, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge,
    ``Membership.mem, ``Nonempty]

/-- An application of an inductive whose constructors the walk is already
opening. It repeats the guarantees listed there. -/
def recursiveOccurrence (e : Expr) (seen : NameSet) : Bool :=
  match e.consumeMData.headBeta.getAppFn with
  | .const c _ => seen.contains c
  | _ => false

/-- Walk the guarantee side. Conjunctions, disjunctions, existentials,
Prop structures, the constructors of other Prop inductives and Prop-valued
definitions are opened. Every Prop antecedent met on the way is a
conditional finding. A head that cannot be opened, such as a match or
recursion stuck on a variable, is a `stuck` conditional, so it needs a
ledger entry too. Its digest records a match's discriminants and branches,
and each branch is then opened under its own fields as well. A disjunction
is such a split too: it is a finding, and both sides are opened.

Every leaf the walk does not open, such as an equation, is an obligation,
and so is every antecedent (`if`) and every stuck term.
`path` names the conditionals, as reviewed. `occ` is the same path with
the position of each conjunct (`∧1`), disjunct (`∨1`), implication
conclusion (`→`), quantified body (`∀`) and existential (`∃`, its witness
`∃0`) as well, so each leaf has a key of its own. -/
partial def conclusion (path occ : String) (e : Expr) (fuel : Nat) (seen : NameSet := {}) :
    MetaM (Array Finding) := do
  let out ← opened path occ e fuel seen
  if !out.isEmpty || recursiveOccurrence e seen then return out
  return #[← finding .obligation s!"{occ} {StatementAudit.head e}" e]
where
  opened (path occ : String) (e : Expr) (fuel : Nat) (seen : NameSet) : MetaM (Array Finding) := do
    if fuel = 0 then return #[{ kind := .conditional, key := s!"{path} decomposition limit" }]
    let e ← instantiateMVars e
    -- A `let` or an applied lambda, such as `OfElab`'s predicate applied to
    -- the model, states what its body states once substituted.
    let e := e.consumeMData.headBeta
    if let .letE _ _ v b _ := e then return ← conclusion path occ (b.instantiate1 v) fuel seen
    if let .forallE .. := e then
      return ← forallBoundedTelescope e (some 1) fun xs body => do
        let some x := xs[0]? | return #[]
        let t ← inferType x
        if ← isPropKernel t then
          -- The antecedent is pinned too: narrowing it weakens the guarantee.
          let here := #[← finding .conditional s!"{path} {head t}" t,
            ← finding .obligation s!"{occ} if {head t}" t]
          return here ++ (← conclusion path s!"{occ}→" body (fuel - 1) seen)
        conclusion path s!"{occ}∀" body (fuel - 1) seen
    -- A term the walk cannot open is a leaf too, pinned whole: the same
    -- recursion over other arguments is another guarantee.
    let stuck := fun (what : String) => do
      return #[← finding .conditional s!"{path} stuck {what}" e,
        ← finding .obligation s!"{occ} stuck {what}" e]
    let .const head us := e.getAppFn | stuck (StatementAudit.head e)
    let args := e.getAppArgs
    let env ← getEnv
    -- An atom or core head stays closed only if no argument is a Prop, such
    -- as `¬ P` or `id (P → Q)`, and no instance argument is outside the core,
    -- such as a user `≤` that unfolds to an implication.
    let mut hides := false
    for a in args do
      if ← isPropKernel a then hides := true
      else if let .const c _ := a.getAppFn then
        -- A user instance, or an anonymous one built from a core constructor.
        if (!inCore env c || (env.find? c matches some (.ctorInfo _))) &&
            (← isClass? (← inferType a)).isSome then hides := true
    if atomic.contains head && !hides then return #[]
    if head == ``And || head == ``Or then
      -- A disjunction guarantees only one side, like a match, so the split is a
      -- finding and a trivial side such as `True` cannot hide the other.
      let split ← if head == ``Or then pure #[← finding .conditional s!"{path} Or" e] else pure #[]
      let side := if head == ``Or then "∨" else "∧"
      return split ++ (← conclusion path s!"{occ}{side}1" args[0]! (fuel - 1) seen) ++
        (← conclusion path s!"{occ}{side}2" args[1]! (fuel - 1) seen)
    if head == ``Exists then
      return ← lambdaTelescope args[1]! fun xs body => do
        let mut out := #[]
        for x in xs, i in [0:xs.size] do
          let t ← inferType x
          -- A Prop witness is guaranteed, so it is opened like the body.
          if ← isPropKernel t then
            out := out ++ (← conclusion s!"{path}∃" s!"{occ}∃{i}" t (fuel - 1) seen)
          else
            out := out ++ (← witness s!"{path}∃" s!"{occ}∃{i}" t fuel)
        return out ++ (← conclusion path s!"{occ}∃" body (fuel - 1) seen)
    -- Core library Props, such as hash map invariants, are not opened.
    if inCore env head && !hides then return #[]
    if isStructure env head then
      return ← structureConclusion path occ e fuel
    -- A core relation over Props, such as `(P → Q) = True`, has no constructor
    -- facts to open, so it needs its own entry.
    if inCore env head && (env.find? head matches some (.inductInfo _)) then
      return ← stuck (toString head)
    match env.find? head with
    | some (.inductInfo ind) =>
      -- A recursive occurrence repeats guarantees already listed.
      if seen.contains head then return #[]
      let mut out := #[]
      for ctor in ind.ctors do
        let ty ← instantiateForall (← inferType (.const ctor us)) (args.take ind.numParams)
        out := out ++ (← forallTelescope ty fun fields _ => do
          let mut acc := #[]
          let mut i := 0
          for x in fields do
            let ft ← inferType x
            let here := s!"{path}|{ctor}#{i}"
            let occHere := s!"{occ}|{ctor}#{i}"
            if ← isPropKernel ft then
              acc := acc ++ (← conclusion here occHere ft (fuel - 1) (seen.insert head))
            else
              acc := acc ++ (← witness here occHere ft fuel)
            i := i + 1
          return acc)
      return out
    | some (.defnInfo _) =>
      let e' ← whnfD e
      if e' != e then
        -- Opened only as far as the kernel agrees.
        unless ← kernelAgrees e e' do return ← stuck s!"{head} unchecked reduction"
        return ← conclusion s!"{path}>{head}" s!"{occ}>{head}" e' (fuel - 1) seen
      -- A match stuck on a variable guarantees only the branch taken, so the
      -- split itself is a finding, and a trivial branch such as `True` cannot
      -- hide a premise. Each branch is then opened under its own fields.
      let split ← stuck (toString head)
      let some m ← matchMatcherApp? e | return split
      let mut out := split
      for alt in m.alts, i in [0:m.alts.size] do
        out := out ++ (← lambdaTelescope alt fun _ body =>
          conclusion s!"{path}|{head}#{i}" s!"{occ}|{head}#{i}" body (fuel - 1) seen)
      return out
    | _ => stuck (toString head)
  /-- A witness of a structure type guarantees its Prop fields. -/
  witness (path occ : String) (t : Expr) (fuel : Nat) : MetaM (Array Finding) := do
    let t ← whnfKernel t
    let .const s _ := t.getAppFn | return #[]
    let env ← getEnv
    if !inCore env s && isStructure env s then structureConclusion path occ t fuel else return #[]
  structureConclusion (path occ : String) (t : Expr) (fuel : Nat) : MetaM (Array Finding) := do
    let .const s us := t.getAppFn | return #[]
    let env ← getEnv
    let some info := getStructureInfo? env s | return #[]
    let .inductInfo ind := (← getConstInfo s) | return #[]
    let [ctor] := ind.ctors | return #[]
    let ctorType ← instantiateForall (← inferType (.const ctor us)) (t.getAppArgs.take ind.numParams)
    forallTelescope ctorType fun fields _ => do
      let mut out := #[]
      for x in fields, name in info.fieldNames do
        let ft ← inferType x
        if ← isPropKernel ft then
          out := out ++ (← conclusion s!"{path}.{s}.{name}" s!"{occ}.{s}.{name}" ft (fuel - 1))
        else
          out := out ++ (← witness s!"{path}.{s}.{name}" s!"{occ}.{s}.{name}" ft (fuel - 1))
      return out

/-! ### Constants the statement depends on -/

/-- The constants one declaration's meaning refers to. -/
def successors : ConstantInfo → Array Name
  | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .inductInfo i => i.type.getUsedConstants ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo c => c.type.getUsedConstants.push c.induct
  | info => info.type.getUsedConstants

/-- `closure`, with each declaration's successors read through `next`, so
that walks from many roots share that work. -/
def closureWith (env : Environment) (next : Name → MetaM (Array Name)) (roots : Array Name) :
    MetaM (Array Name) := do
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  let mut out := #[]
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n || inCore env n then continue
      seen := seen.insert n
      out := out.push n
      todo := (← next n).toList ++ todo
  return out

/-- Follow definition values, constructor and field types, an inductive's
mutual family and theorem types (never proofs) from the statement. Stop at
the core library. -/
def closure (roots : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  closureWith env (fun n => return (env.find? n).elim #[] successors) roots

/-- The toolchain derives `I.ctorIdx` for every inductive `I`, with a
compiled `I.ctorIdx._impl`. Its kernel definition is a plain `casesOn`. -/
def generated (env : Environment) (n impl : Name) : Bool :=
  match n with
  | .str i "ctorIdx" =>
    (env.find? i).any (· matches .inductInfo _) && impl == n.str "_impl" &&
      (env.find? n).any (· matches .defnInfo _)
  | _ => false

/-- Compiled code that replaces a constant's kernel definition, other than a
derived `ctorIdx`. -/
def implementation (env : Environment) (n : Name) : Option String :=
  match Compiler.implementedByAttr.getParam? env n with
  | some impl => if generated env n impl then none else some s!"implemented_by {impl}"
  | none => if isExtern env n then some "extern" else none

def opaqueFindings (names : Array Name) : MetaM (Array Finding) := do
  let env ← getEnv
  let mut out := #[]
  for n in names do
    let some info := env.find? n | continue
    let tag? : Option String := match info with
      | .opaqueInfo _ => some "opaque"
      | .axiomInfo _ => some "axiom"
      | _ => implementation env n
    if let some tag := tag? then
      out := out.push { kind := .opaque, key := s!"{tag} {n}" }
  return out

/-! ### Instances reduced by `decide` -/

/-- Proof terms too. `ConstantInfo.value?` omits theorems in this toolchain. -/
def valueOf : ConstantInfo → Option Expr
  | .defnInfo d => some d.value
  | .thmInfo t => some t.value
  | _ => none

/-- Auxiliary proof constants the elaborator split off the endpoint. -/
def auxiliary (endpoint n : Name) : Bool :=
  endpoint.isPrefixOf n && n != endpoint

/-- Scan the endpoint's proof, its auxiliary proofs and every definition
of the endpoint's own module that its statement reaches. -/
def decidableHeads (endpoint : Name) (deps : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  let heads ← IO.mkRef ({} : NameSet)
  let mut seen : NameSet := {}
  let home := moduleOf env endpoint
  let mut todo := endpoint :: (deps.filter (moduleOf env · == home)).toList
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some v := (env.find? n).bind valueOf | continue
      todo := (v.getUsedConstants.filter (auxiliary endpoint)).toList ++ todo
      v.forEach fun sub => do
        let .const c _ := sub.getAppFn | return
        unless c == ``Decidable.decide || c == ``of_decide_eq_true do return
        let some inst := sub.getAppArgs[1]? | return
        if let .const h _ := inst.getAppFn then heads.modify (·.insert h)
  return (← heads.get).toArray.qsort Name.quickLt

/-! ### Vacuity -/

/-- A premise that reduces to `False`, or a closed decidable premise that
evaluates to `false`. A statement under such a premise says nothing. -/
def vacuous (t : Expr) : MetaM Bool := do
  -- The kernel's reduction too: Meta's may take a smart-unfolding auxiliary
  -- the kernel never reads, and miss a `False`.
  let kernelIs := fun (e : Expr) (c : Name) => do
    return match Kernel.whnf (← getEnv) (← getLCtx) e with
      | .ok r => r.isConstOf c
      | .error _ => false
  if (← whnfD t).isConstOf ``False || (← kernelIs t ``False) then return true
  if t.hasFVar || t.hasMVar then return false
  try
    let inst ← synthInstance (mkApp (.const ``Decidable []) t)
    let d := mkApp2 (.const ``Decidable.decide []) t inst
    let r ← withTransparency .all <| whnf d
    return r.isConstOf ``Bool.false || (← kernelIs d ``Bool.false)
  catch _ => return false

/-! ### The audit -/

/-- Number repeated keys in order, so that each finding has its own entry. -/
def distinguish (fs : Array Finding) : Array Finding := Id.run do
  let mut seen : Std.HashMap (String × String) Nat := {}
  let mut out := #[]
  for f in fs do
    let k := (f.kind.tag, f.key)
    let n := seen.getD k 0
    seen := seen.insert k (n + 1)
    out := out.push (if n == 0 then f else { f with key := s!"{f.key} #{n + 1}" })
  return out

/-- Types, definition values and compiled replacements (`implementation`)
of every non-core constant the statement reaches, transitively. Only
`spliced` constants, whose values an elaborator quoted from one request's
private input, keep their type alone. -/
def closureHashWith (find : Name → Option ConstantInfo) (deps : Array Name)
    (spliced : List Name) (impl : Name → Option String := fun _ => none) : UInt64 :=
  deps.foldl (init := 7) fun acc n =>
    match find n with
    | none => acc
    | some info =>
      let value := match info with
        | .defnInfo d => if spliced.contains n then 0 else d.value.hash
        | _ => 0
      let own := mixHash (hash n) (mixHash info.type.hash value)
      mixHash acc (match impl n with | some i => mixHash own (hash i) | none => own)

def closureHash (env : Environment) (deps : Array Name) (spliced : List Name) : UInt64 :=
  closureHashWith env.find? deps spliced (implementation env)

/-- Whether the kernel accepts `form` as a type-correct term definitionally
equal to `statement`. -/
def formAgrees (form statement : Expr) : MetaM Bool := do
  let env ← getEnv
  let lctx ← getLCtx
  return match Kernel.check env lctx form with
    | .ok _ => Kernel.isDefEqGuarded env lctx form statement
    | .error _ => false

/-- The statement with its predicate definitions unfolded and each
projection of a constructed value reduced to that field, and the heads that
reduction consumed: the unfolded predicates, projections and constructed
values. Each unfolding is one plain delta step: the definition's own value,
applied to its arguments. Smart unfolding is never used, so no matcher or
recursor is reduced and every constant that could select a branch, such as
a matcher's discriminant, stays in the form. The kernel checks the form and
its definitional equality with the statement. A constant the form no longer
reaches, such as an unread field of a front end, then cannot change what the
statement says. Past the unfolding budget, or if the kernel disagrees, it is
the statement itself, whose closure reaches every constant. -/
def fieldPrecise (e : Expr) (spliced : List Name) : MetaM (Expr × Array Name) := do
  let budget ← IO.mkRef (4096 : Nat)
  let consumed ← IO.mkRef (#[] : Array Name)
  let consume := fun (e : Expr) => do
    if let .const c _ := e.getAppFn then consumed.modify (·.push c)
  -- The definition's value applied to the arguments, without smart
  -- unfolding: what the step evaluates is all in the result.
  let delta (e : Expr) : MetaM (Option Expr) := do
    let .const c lvls := e.getAppFn | return none
    let some (.defnInfo d) := (← getEnv).find? c | return none
    unless d.levelParams.length == lvls.length do return none
    return some (mkAppN (d.value.instantiateLevelParams d.levelParams lvls) e.getAppArgs).headBeta
  let field (s : Expr) (i : Nat) (rest : Array Expr) : MetaM (Option Expr) := do
    -- One unfolding of a definition whose value is a constructor, such as a
    -- structure literal. Nothing is evaluated.
    let s := s.consumeMData.headBeta
    let spliceHead := match s.getAppFn with
      | .const c _ => spliced.contains c
      | _ => false
    let (s, unfolded) ← if (s.isApp || s.isConst) && !spliceHead then
        match ← delta s with
        | some s' => pure (s', some s)
        | none => pure (s, none)
      else pure (s, none)
    let .const k _ := s.getAppFn | return none
    let some (.ctorInfo c) := (← getEnv).find? k | return none
    let some f := s.getAppArgs[c.numParams + i]? | return none
    -- Consumed only once its value is known to be a constructor; otherwise
    -- the projection and its head stay in the form.
    if let some u := unfolded then consume u
    return some (mkAppN f rest).headBeta
  let out ← transform e (pre := fun e => do
    if let .proj _ i s := e then
      if let some f ← field s i #[] then return .visit f
      return .continue
    let .const c _ := e.getAppFn | return .continue
    let env ← getEnv
    if inCore env c then return .continue
    let args := e.getAppArgs
    if let some p := env.getProjectionFnInfo? c then
      if let some s := args[p.numParams]? then
        if let some f ← field s p.i (args.extract (p.numParams + 1) args.size) then
          consume e
          return .visit f
      return .continue
    let some (.defnInfo d) := env.find? c | return .continue
    -- Only a predicate is unfolded. Data stays folded unless projected.
    unless ← forallTelescopeReducing d.type fun _ b => return b.isProp do return .continue
    if (← budget.get) == 0 then return .continue
    budget.modify (· - 1)
    let some e' ← delta e | return .continue
    consume e
    return .visit e')
  if (← budget.get) == 0 then return (e, #[])
  unless ← formAgrees out e do return (e, #[])
  return (out, (← consumed.get).toList.eraseDups.toArray)

def findings (endpoint : Name) (spliced : List Name := []) : MetaM (Array Finding) := do
  -- Under the default transparency, before the splice predicate below
  -- unfolds irreducible definitions too.
  let (precise, consumed) ← fieldPrecise (← getConstInfo endpoint).type spliced
  -- Spliced request data stays folded, so a finding names it, not its value.
  withCanUnfoldPred (fun _ info => return !spliced.contains info.name) do
  let info ← getConstInfo endpoint
  let mut out ← forallTelescope info.type fun xs body => do
    let mut out := #[]
    for x in xs, i in [0:xs.size] do
      let d ← x.fvarId!.getDecl
      let t := d.type
      let prop ← isPropKernel t
      let bi := if d.binderInfo.isInstImplicit then "instance" else if prop then "prop" else "data"
      if prop then
        if ← vacuous t then out := out.push (← finding .vacuous s!"#{i}" t)
      out := out.push (← finding .hypothesis s!"#{i} {bi} {head t}" t)
      unless prop do
        out := out ++ (← structureFields s!"#{i}" t [])
    out := out ++ (← conclusion "⊢" "⊢" body 64)
    -- A false conditional is not vacuous: under a disabled deadlock check,
    -- for one, the guarantee simply makes no deadlock statement.
    return out
  let deps ← closure (#[endpoint] ++ info.type.getUsedConstants)
  -- The endpoint's own name is not part of what it states.
  let ch := closureHash (← getEnv) (deps.filter (· != endpoint)) spliced
  -- An obligation digest is its own: a change to one obligation moves only
  -- its entry, which a refreshed ledger then shows by name. Its reach is
  -- the closure of the definitions it mentions, such as a checker's body.
  let env ← getEnv
  let succ ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let next := fun (n : Name) => do
    if let some s := (← succ.get)[n]? then return s
    let s := (env.find? n).elim #[] successors
    succ.modify (·.insert n s)
    return s
  let deep ← IO.mkRef ({} : Std.HashMap Name UInt64)
  let reach := fun (uses : Array Name) => do
    let mut h : UInt64 := 11
    for c in uses do
      if inCore env c || c == endpoint then continue
      let d ← match (← deep.get)[c]? with
        | some d => pure d
        | none => do
          let d := closureHash env ((← closureWith env next #[c]).filter (· != endpoint)) spliced
          deep.modify (·.insert c d)
          pure d
      h := mixHash h (mixHash (hash c) d)
    return if h == 0 then 1 else h
  let mut pinned := #[]
  for f in out do
    if f.kind == .obligation then pinned := pinned.push { f with reach := ← reach f.uses }
    else pinned := pinned.push f
  -- Every definition the statement reaches is pinned in one row as well, for
  -- the hypotheses, binder fields and conditionals, whose own digests mix
  -- in the closure but are classified by key.
  let definitions : Finding :=
    { kind := .obligation, key := "⊢ definitions", detail := s!"{deps.size - 1} non-core constants"
      hash := if ch == 0 then 1 else ch, full := s!"closure {hex ch}" }
  out := (#[← finding .statement "⊢" info.type, definitions] ++ pinned).map fun f =>
    if f.hash == 0 || f.kind == .obligation then f else { f with hash := mixHash f.hash ch }
  -- Opaque code matters only where the statement can reach it once each
  -- projection of a constructed value is reduced to the field it reads. A
  -- head that reduction consumed is checked itself: its compiled
  -- replacement, if any, is what a run of that head computes.
  let reached ← closure precise.getUsedConstants
  let heads := consumed.filter (!reached.contains ·)
  out := out ++ (← opaqueFindings ((reached ++ heads).filter (· != endpoint)))
  for h in ← decidableHeads endpoint deps do
    out := out.push { kind := .decidable, key := toString h }
  return distinguish out


/-- Findings of the compiled summary that names the claim. It is not
kernel checked, so its closure may not use non-core opaque code either. -/
def summaryFindings (summary : Name) : MetaM (Array Finding) := do
  return distinguish (← opaqueFindings (← closure #[summary]))

/-- Constants of a proof term and of the auxiliary proofs split off it. -/
def proofConstants (env : Environment) (endpoint : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  let mut todo := [endpoint]
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some v := (env.find? n).bind valueOf | continue
      let cs := v.getUsedConstants
      used := cs.foldl (·.insert ·) used
      todo := (cs.filter (auxiliary endpoint)).toList ++ todo
  return used

def dischargeOK (endpoints : List Name) (endpoint : Name) (e : Entry) :
    MetaM (Option String) := do
  match e.discharge with
  | .construction consumer =>
    let env ← getEnv
    unless endpoints.contains consumer do
      return some s!"consumer {consumer} is not an audited endpoint"
    if !(proofConstants env consumer).contains endpoint then return some s!"consumer {consumer} does not use {endpoint}"
    return none
  | .kernel =>
    if e.kind != .decidable then return some "kernel discharge applies only to decide instances"
    -- The stock kernel reduces the instance only without native evaluation.
    let axs ← collectAxioms endpoint
    unless axs.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      return some s!"{endpoint} depends on {axs}"
    let inst := e.key.toName
    unless (← getEnv).contains inst do return some s!"unknown instance {inst}"
    let hidden ← opaqueFindings (← closure #[inst])
    unless hidden.isEmpty do
      return some s!"instance {inst} reaches {hidden.map Finding.render}"
    return none
  | _ => return none

/-- The endpoint's type must be the reviewed reference, written by hand
apart from the endpoint, up to local names. -/
def referenceOK (endpoint reference : Name) : MetaM (Option String) := do
  let some (.defnInfo r) := (← getEnv).find? reference
    | return some s!"no reviewed reference {reference}"
  -- Each declaration elaborates `match` into its own auxiliary matcher, so
  -- compare matchers by their unfolded `casesOn` bodies.
  let unmatch (e : Expr) : MetaM Expr := do
    let e ← instantiateMVars e
    let e ← Meta.transform e (post := fun e => do
      if let .const fn us := e.getAppFn then
        if ← isMatcher fn then
          let v ← instantiateValueLevelParams (← getConstInfo fn) us
          return .visit (v.beta e.getAppArgs)
      return .done e)
    return normalize e
  let t ← unmatch (← getConstInfo endpoint).type
  if t.eqv (← unmatch r.value) then return none
  return some s!"statement differs from the reviewed reference {reference}: {← pp t}"

/-! ### Module allowlist (#491 requirements 1 to 3) -/

/-- A reviewed dependency policy. `entries` are the definitions a reader
reviews as the meaning of a claim. `modules` are the only non-core modules
that meaning may come from. A statement may depend on a declaration only if
the walk from `entries` reaches it inside `modules`, so a proof-side helper
that shares a module with the semantics stays out. `entries` are admitted
with their whole meaning. A `consumed` name is admitted only as a head the
field-precise reduction consumes: the statement may unfold it or project
it, and what it then reads is walked from the reduced statement, but its
own meaning is not. -/
structure Allowlist where
  entries : List Name
  modules : List Name
  consumed : List Name := []
  deriving Inhabited

/-- The module that declares `n`. A declaration of the file being checked
belongs to its main module, never to no module. -/
def ownerOf (env : Environment) (n : Name) : Name :=
  (moduleOf env n).getD env.mainModule

/-- What a constant's meaning depends on: its type, a definition's value, an
inductive's mutual family and constructors, a structure's field projections,
a constructor's inductive and a recursor's rules. A theorem, axiom or opaque
contributes its type only. -/
def meaning (env : Environment) (info : ConstantInfo) : Array Name :=
  let deps := info.type.getUsedConstants
  match info with
  | .defnInfo d => deps ++ d.value.getUsedConstants
  | .inductInfo i =>
    let fields := (getStructureInfo? env i.name).map (·.fieldInfo.map (·.projFn)) |>.getD #[]
    deps ++ i.all.toArray ++ i.ctors.toArray ++ fields
  | .ctorInfo c => deps.push c.induct
  | .recInfo r => deps ++ r.all.toArray ++
      r.rules.toArray.flatMap fun rule => #[rule.ctor] ++ rule.rhs.getUsedConstants
  | _ => deps

/-- Walk `meaning` from `roots`, never into the core library. `admit` says
why a declaration outside the core may not be visited. Every forbidden
module is reported once, with the first declaration found in it. -/
def walkMeaning (env : Environment) (roots : List Name) (admit : Name → Name → Option String) :
    Except String (Array Name) := do
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut out := #[]
  let mut bad : Array (Name × String) := #[]
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some info := env.find? n | throw s!"unknown dependency {n}"
      let owner := ownerOf env n
      if core owner then continue
      if let some why := admit owner n then
        unless bad.any (·.1 == owner) do bad := bad.push (owner, why)
        continue
      out := out.push n
      todo := (meaning env info).toList ++ todo
  unless bad.isEmpty do throw ("\n".intercalate (bad.map (·.2)).toList)
  return out

/-- The declarations the allowlist admits. Fails closed: an unknown or
duplicated entry, a core, unloaded or unused module, or an entry whose
meaning leaves the listed modules is an error, never a narrower policy. -/
def admitted (env : Environment) (p : Allowlist) : Except String NameSet := do
  if p.entries.isEmpty || p.modules.isEmpty then throw "empty allowlist"
  unless p.entries.eraseDups == p.entries && p.modules.eraseDups == p.modules &&
      p.consumed.eraseDups == p.consumed && p.consumed.all (!p.entries.contains ·) do
    throw "duplicate allowlist entries"
  for m in p.modules do
    if core m then throw s!"core module {m} in the allowlist"
    unless env.header.moduleNames.contains m do throw s!"allowlist module {m} is not loaded"
  for e in p.entries ++ p.consumed do
    unless env.contains e do throw s!"unknown allowlist entry {e}"
  for c in p.consumed do
    unless p.modules.contains (ownerOf env c) do
      throw s!"consumed {c} is from unlisted {ownerOf env c}"
  let names ← walkMeaning env p.entries fun owner n =>
    if p.modules.contains owner then none
    else some s!"allowlist entry reaches {n} from unlisted {owner}"
  let unused := p.modules.filter fun m =>
    !names.any (ownerOf env · == m) && !p.consumed.any (ownerOf env · == m)
  unless unused.isEmpty do throw s!"unused allowlist modules: {unused}"
  return names.foldl (·.insert ·) {}

/-- What the allowlist walks for one endpoint: the constants of its
field-precise statement, and the heads the reduction consumed. Where the
kernel rejects the reduction, the statement itself, with no consumed head. -/
structure Reduced where
  endpoint : Name
  roots : Array Name
  consumed : Array Name

def reduced (endpoints : List Name) (spliced : List Name) :
    MetaM (Except String (Array Reduced)) := do
  let mut out := #[]
  for ep in endpoints do
    let some info := (← getEnv).find? ep | return .error s!"missing endpoint {ep}"
    let (form, heads) ← fieldPrecise info.type spliced
    out := out.push { endpoint := ep, roots := form.getUsedConstants, consumed := heads }
  return .ok out

/-- Check every endpoint's statement against the allowlist. `subjects` are
the modules the driver built for this one request. Their declarations are
followed, not admitted: what they depend on must itself be admitted. The
walk starts from the field-precise statement, so a field of a constructed
value that the statement never reads is not reached. Each head that
reduction consumed must itself be core, admitted, listed as consumed, or
a subject's. Every entry and consumed name must be used by some endpoint. -/
def allowlistErrorsWith (forms : Array Reduced) (subjects : List Name) (p : Allowlist) :
    MetaM (Array String) := do
  let env ← getEnv
  let names ← match admitted env p with
    | .ok s => pure s
    | .error why => return #[s!"allowlist: {why}"]
  let mut errors := #[]
  for s in subjects do
    unless env.header.moduleNames.contains s || s == env.mainModule do
      errors := errors.push s!"unknown subject module {s}"
    if p.modules.contains s then errors := errors.push s!"subject module {s} is in the allowlist"
  unless errors.isEmpty do return errors
  let mut used : NameSet := {}
  for r in forms do
    match walkMeaning env r.roots.toList fun owner n =>
        if subjects.contains owner || names.contains n then none
        else some s!"{r.endpoint}: forbidden {n} from {owner}" with
    | .ok xs => used := xs.foldl (·.insert ·) used
    | .error why => errors := errors.push why
    for h in r.consumed do
      let owner := ownerOf env h
      if core owner || names.contains h || p.consumed.contains h || subjects.contains owner then
        used := used.insert h
      else
        errors := errors.push s!"{r.endpoint}: consumed {h} from {ownerOf env h} is not admitted"
  unless errors.isEmpty do return errors
  -- Every module is then used too: the entries reach each one.
  for e in p.entries ++ p.consumed do
    unless used.contains e do errors := errors.push s!"allowlist: unused entry {e}"
  return errors

def allowlistErrors (endpoints subjects : List Name) (p : Allowlist) (spliced : List Name := []) :
    MetaM (Array String) := do
  match ← reduced endpoints spliced with
  | .ok forms => allowlistErrorsWith forms subjects p
  | .error why => return #[why]

/-- A spliced name keeps only its type in the digests, so it must be a
definition of data that exists. A proof, a predicate, a type or a theorem
would hide a premise. -/
def splicedErrors (spliced : List Name) : MetaM (Array String) := do
  let mut errors := #[]
  for n in spliced do
    match (← getEnv).find? n with
    | none => errors := errors.push s!"spliced {n} does not exist"
    | some (.defnInfo d) =>
      -- Reduce at every transparency, so an irreducible alias of a sort
      -- cannot hide what the definition returns, and have the kernel agree.
      let (body, kernel) ← withTransparency .all <| forallTelescopeReducing d.type fun _ b => do
        return (← whnf b, Kernel.whnf (← getEnv) (← getLCtx) b)
      let sortOf := fun (e : Expr) => match e with
        | .sort u => some u.normalize.isZero
        | _ => none
      unless kernel.toOption.map sortOf == some (sortOf body) do
        errors := errors.push s!"the kernel does not confirm what spliced {n} returns"
      if body.isProp || (← isPropKernel d.type) then
        errors := errors.push s!"spliced {n} is a Prop"
      if body.isSort && !body.isProp then errors := errors.push s!"spliced {n} is a type"
    | some _ => errors := errors.push s!"spliced {n} is not a definition"
  return errors

/-- Mutations of a reviewed policy, each of which must be rejected:
withholding any one listed module or entry, or listing one more loaded
module. An accepted one means the policy lists something the statements
do not need. -/
def acceptedPolicyMutants (endpoints subjects : List Name) (p : Allowlist)
    (spliced : List Name := []) : MetaM (Array String) := do
  let env ← getEnv
  let forms ← match ← reduced endpoints spliced with
    | .ok forms => pure forms
    | .error why => throwError "no policy mutants: {why}"
  let accepts := fun (q : Allowlist) => return (← allowlistErrorsWith forms subjects q).isEmpty
  let mut out := #[]
  for m in p.modules do
    if ← accepts { p with modules := p.modules.erase m } then
      out := out.push s!"without module {m}"
  for e in p.entries do
    if ← accepts { p with entries := p.entries.erase e } then
      out := out.push s!"without entry {e}"
  for c in p.consumed do
    if ← accepts { p with consumed := p.consumed.erase c } then
      out := out.push s!"without consumed {c}"
  let extra := env.header.moduleNames.find? fun m =>
    !core m && !p.modules.contains m && !subjects.contains m
  if let some m := extra then
    if ← accepts { p with modules := p.modules ++ [m] } then
      out := out.push s!"with module {m}"
  return out

/-- Fail unless the findings of every endpoint match the ledger exactly.
With `allowlist`, the policy and the request's own modules, every endpoint
statement must also stay inside the reviewed allowlist. -/
def check (endpoints : List Name) (summaries : List Name) (ledger : List Entry)
    (spliced : List Name := []) (references : Option (List (Name × Name)) := none)
    (allowlist : Option (Allowlist × List Name) := none) :
    MetaM (Array String) := do
  if endpoints.isEmpty then return #["no endpoints audited"]
  let mut errors ← splicedErrors spliced
  for ep in endpoints ++ summaries do
    unless (← getEnv).contains ep do
      errors := errors.push s!"missing endpoint {ep}"
  for e in ledger do
    unless (endpoints ++ summaries).contains e.endpoint do
      errors := errors.push s!"ledger entry for unaudited endpoint {e.endpoint}"
  if !errors.isEmpty then return errors
  if let some refs := references then
    for ep in endpoints do
      match refs.lookup ep with
      | none => errors := errors.push s!"{ep}: no reviewed reference statement"
      | some r => if let some why ← referenceOK ep r then errors := errors.push s!"{ep}: {why}"
  for ep in endpoints ++ summaries do
    let fs ← if summaries.contains ep then summaryFindings ep else findings ep spliced
    let mine := ledger.filter (·.endpoint == ep)
    for f in fs do
      if f.kind == .vacuous then
        errors := errors.push s!"{ep}: vacuous premise {f.key}: {f.detail}"
        continue
      match mine.find? (fun e => e.kind == f.kind && e.key == f.key && e.digest == f.digest) with
      | none => errors := errors.push s!"{ep}: unclassified {f.render}"
      | some e =>
        if let some why ← dischargeOK endpoints ep e then
          errors := errors.push s!"{ep}: {f.render}: {why}"
    for e in mine do
      unless fs.any (fun f => f.kind == e.kind && f.key == e.key && f.digest == e.digest) do
        errors := errors.push s!"{ep}: stale ledger entry {e.kind.tag} {e.key} {e.digest}"
  if let some (policy, subjects) := allowlist then
    errors := errors ++ (← allowlistErrors endpoints subjects policy spliced)
  return errors

/-- Print every finding of an endpoint, for review of a ledger change. -/
def inventory (endpoint : Name) (summary : Bool := false) (spliced : List Name := []) :
    MetaM (Array String) := do
  let fs ← if summary then summaryFindings endpoint else findings endpoint spliced
  -- An obligation's row ends with its whole printed term.
  return fs.map fun f => if f.kind == .obligation then s!"{f.render}\t{f.full}" else f.render

end F0029.StatementAudit
