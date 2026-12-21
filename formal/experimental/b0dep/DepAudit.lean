import Lean

/-! # B0 dependency audit (#605)

The transitive constant-level dependencies of named theorems: types,
definition values and proof terms, then the code that replaces a constant
at run time. It also gives the modules those dependencies live in, the
roots' import closure, the trust they take on, and a name-free structural
fingerprint of every constant, used to recognise a renamed copy of a
legacy definition. `dep_audit.py` turns the raw lines printed here into a
reviewed inventory. The design is `docs/research/605-b0-dependency-audit.md`. -/
namespace B0Dep
open Lean Meta

/-- The pinned toolchain's prelude and library, trusted in full. -/
def core (m : Name) : Bool :=
  [`Init, `Std, `Lean].any (·.isPrefixOf m)

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]?.getD .anonymous
  | none => env.mainModule

def inCore (env : Environment) (n : Name) : Bool :=
  core (moduleOf env n)

/-- Everything the kernel needs to check a constant: its type, the value of
a definition, theorem or opaque (so proofs too), an inductive's
constructors and mutual family, a constructor's inductive and a recursor's
rules. -/
def kernelSuccessors : ConstantInfo → Array Name
  | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .thmInfo t => t.type.getUsedConstants ++ t.value.getUsedConstants
  | .opaqueInfo o => o.type.getUsedConstants ++ o.value.getUsedConstants
  | .inductInfo i => i.type.getUsedConstants ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo c => c.type.getUsedConstants.push c.induct
  | .recInfo r => r.rules.foldl (fun acc rule => acc ++ rule.rhs.getUsedConstants)
      (r.type.getUsedConstants ++ r.all.toArray)
  | info => info.type.getUsedConstants

/-- The compiled code that replaces a constant's kernel definition. -/
def implementedBy (env : Environment) (n : Name) : Option Name :=
  Compiler.implementedByAttr.getParam? env n

inductive Via where
  | kernel
  | compiled
  deriving BEq, Inhabited

def Via.render : Via → String
  | .kernel => "kernel"
  | .compiled => "compiled"

structure Reached where
  via : Via
  /-- The constant this one was first reached from; none for a root. -/
  parent : Option Name
  deriving Inhabited

/-- Breadth-first from the roots, so each parent edge is on a shortest path.
Kernel dependencies first; then, from every constant with an
`implemented_by`, the compiled closure of its replacement. A constant
reached both ways is `kernel`. Core constants are recorded but not opened. -/
def walk (env : Environment) (roots : Array Name) : Std.HashMap Name Reached := Id.run do
  let mut seen : Std.HashMap Name Reached := {}
  let mut order : Array Name := #[]
  for pass in [Via.kernel, Via.compiled] do
    let mut queue : Array (Name × Option Name) :=
      if pass == .kernel then roots.map (·, none)
      else order.filterMap fun n => (implementedBy env n).map (·, some n)
    let mut i := 0
    while h : i < queue.size do
      let (n, parent) := queue[i]
      i := i + 1
      if seen.contains n then continue
      seen := seen.insert n { via := pass, parent }
      order := order.push n
      if inCore env n then continue
      let some info := env.find? n | continue
      for s in kernelSuccessors info do
        unless seen.contains s do queue := queue.push (s, some n)
      if pass == .compiled then
        if let some t := implementedBy env n then
          unless seen.contains t do queue := queue.push (t, some n)
  return seen

def pathTo (reached : Std.HashMap Name Reached) (n : Name) : List Name := Id.run do
  let mut out := [n]
  let mut cur := n
  for _ in [0:reached.size] do
    match reached[cur]? >>= (·.parent) with
    | some p => out := p :: out; cur := p
    | none => break
  return out

/-- The transitive imports of a module, from the environment header. -/
def importClosure (env : Environment) (m : Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := [m]
  let mut out := #[]
  while true do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      if seen.contains x then continue
      seen := seen.insert x
      out := out.push x
      if let some i := env.getModuleIdx? x then
        if let some d := env.header.moduleData[i.toNat]? then
          todo := d.imports.toList.map (·.module) ++ todo
  return out

/-! ### Name-free structural fingerprints -/

/-- A 64-bit hash of a universe level, with parameters by position. -/
partial def levelHash (params : List Name) : Level → UInt64
  | .zero => 11
  | .succ l => mixHash 12 (levelHash params l)
  | .max a b => mixHash 13 (mixHash (levelHash params a) (levelHash params b))
  | .imax a b => mixHash 14 (mixHash (levelHash params a) (levelHash params b))
  | .param n => mixHash 15 (hash (params.idxOf n))
  | .mvar _ => 16

/-- Only a nullary type abbreviation is transparent for the extra copy check.
Instantiate the reference's universes before descending into the body. -/
private def typeAlias? (env : Environment) (n : Name) (ls : List Level) : Option Expr := do
  let some (.defnInfo d) := env.find? n | none
  guard (d.type.isSort && (d.hints matches .abbrev))
  return d.value.instantiateLevelParams d.levelParams ls

/-- A 64-bit hash of a term in which every constant (and the structure of
every projection) is replaced by `ref`, so the names of non-core constants
never enter it. Binder names, binder information and metadata are left
out. Shared subterms are hashed once. -/
partial def exprHash (params : List Name) (ref : Name → UInt64) (e : Expr)
    (aliasEnv : Option Environment := none) :
    StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let visit := fun sub => exprHash params ref sub aliasEnv
  let h ← match e with
    | .bvar i => pure (mixHash 1 (hash i))
    | .fvar _ => pure 2
    | .mvar _ => pure 3
    | .sort l => pure (mixHash 4 (levelHash params l))
    | .const n ls =>
      match aliasEnv.bind (fun env => typeAlias? env n ls) with
      | some value => visit value
      | none => pure (mixHash 5 (ls.foldl (fun a l => mixHash a (levelHash params l)) (ref n)))
    | .app f a => return mixHash 6 (mixHash (← visit f) (← visit a))
    | .lam _ t b _ => return mixHash 7 (mixHash (← visit t) (← visit b))
    | .forallE _ t b _ =>
      return mixHash 8 (mixHash (← visit t) (← visit b))
    | .letE _ t v b _ => return mixHash 9 (mixHash (← visit t)
        (mixHash (← visit v) (← visit b)))
    | .lit (.natVal n) => pure (mixHash 10 (hash n))
    | .lit (.strVal s) => pure (mixHash 17 (hash s))
    | .mdata _ b => visit b
    | .proj s i b => return mixHash 18 (mixHash (ref s) (mixHash (hash i) (← visit b)))
  modify (·.insert e h)
  return h

def kindTag : ConstantInfo → UInt64
  | .axiomInfo _ => 101
  | .defnInfo _ => 102
  | .thmInfo _ => 103
  | .opaqueInfo _ => 104
  | .quotInfo _ => 105
  | .inductInfo _ => 106
  | .ctorInfo _ => 107
  | .recInfo _ => 108

/-- What a fingerprint reads: everything the kernel needs except a
theorem's proof. Proofs are walked for dependencies but not fingerprinted:
by proof irrelevance a changed proof of the same statement changes no
claim, and proofs are most of the term size. -/
def fingerprintSuccessors : ConstantInfo → Array Name
  | .thmInfo t => t.type.getUsedConstants
  | info => kernelSuccessors info

/-- The parts of a constant the fingerprint covers, beyond its type: a
definition's or opaque's value, a constructor's index and field count, an
inductive's shape, a recursor's rules. A theorem's proof is left out. -/
def bodyHash (info : ConstantInfo) (params : List Name) (ref : Name → UInt64)
    (aliasEnv : Option Environment := none) : UInt64 :=
  let h := fun e => (exprHash params ref e aliasEnv).run' {}
  let base := mixHash (kindTag info) (mixHash (hash params.length) (h info.type))
  match info with
  | .defnInfo d => mixHash base (h d.value)
  | .opaqueInfo o => mixHash base (h o.value)
  | .inductInfo i => mixHash base (mixHash (hash i.numParams) (mixHash (hash i.numIndices)
      (mixHash (hash i.ctors.length) (hash i.isRec))))
  | .ctorInfo c => mixHash base (mixHash (hash c.cidx) (mixHash (hash c.numParams) (hash c.numFields)))
  | .recInfo r => r.rules.foldl (fun a rule => mixHash a (mixHash (hash rule.nfields) (h rule.rhs)))
      (mixHash base (hash r.numMotives))
  | _ => base

/-- A 64-bit hash of a constant's own declaration in which every reference
is by qualified name, unlike a fingerprint. Two structurally identical but
distinct constants differ, so pointing a definition at one instead of the
other changes its line. Theorems contribute their statement only. -/
def identityHash (info : ConstantInfo) : UInt64 :=
  let base := bodyHash info info.levelParams fun m => mixHash 23 (hash m)
  match info with
  | .inductInfo i => (i.all ++ i.ctors).foldl (fun a n => mixHash a (hash n)) base
  | .ctorInfo c => mixHash base (hash c.induct)
  | .recInfo r => r.all.foldl (fun a n => mixHash a (hash n)) base
  | _ => base

/-- Tarjan's strongly connected components of `nodes` under `next`, sinks
first. -/
def sccs (nodes : Array Name) (next : Name → Array Name) : Array (Array Name) := Id.run do
  let mut index : Std.HashMap Name Nat := {}
  let mut low : Std.HashMap Name Nat := {}
  let mut onStack : Std.HashSet Name := {}
  let mut stack : Array Name := #[]
  let mut out : Array (Array Name) := #[]
  let mut counter := 0
  for root in nodes do
    if index.contains root then continue
    -- Each frame: the node and the successors still to visit.
    let mut frames : Array (Name × List Name) := #[(root, (next root).toList)]
    index := index.insert root counter; low := low.insert root counter; counter := counter + 1
    stack := stack.push root; onStack := onStack.insert root
    while h : frames.size > 0 do
      let (v, todo) := frames[frames.size - 1]
      match todo with
      | w :: rest =>
        frames := frames.set! (frames.size - 1) (v, rest)
        if !index.contains w then
          index := index.insert w counter; low := low.insert w counter; counter := counter + 1
          stack := stack.push w; onStack := onStack.insert w
          frames := frames.push (w, (next w).toList)
        else if onStack.contains w then
          low := low.insert v (min (low.getD v 0) (index.getD w 0))
      | [] =>
        frames := frames.pop
        if let some (u, _) := frames.back? then
          low := low.insert u (min (low.getD u 0) (low.getD v 0))
        if low.getD v 0 == index.getD v 0 then
          let mut comp := #[]
          for _ in [0:stack.size] do
            let some x := stack.back? | break
            stack := stack.pop
            onStack := onStack.erase x
            comp := comp.push x
            if x == v then break
          out := out.push comp
  return out

/-- Fingerprints of every non-core constant reachable from `seeds`. A core
constant contributes its name; any other constant its own fingerprint;
a constant of the same strongly connected component a placeholder. A
component's members are ordered by their placeholder hashes, never by
name. Constants in `known` keep the fingerprint given there and are not
opened. The extra copy comparison expands type aliases throughout a fresh
graph, without changing the raw inventory or generator rebuilds. -/
def fingerprints (env : Environment) (seeds : Array Name) (known : Std.HashMap Name UInt64 := {})
    (expandAliases : Bool := false) :
    Std.HashMap Name UInt64 := Id.run do
  let succ := fun (n : Name) =>
    if inCore env n then #[] else
      match env.find? n with
      | some info => (fingerprintSuccessors info).filter fun s => !inCore env s && env.contains s
      | none => #[]
  let mut nodes : Array Name := #[]
  let mut edges : Std.HashMap Name (Array Name) := {}
  let mut todo := seeds.toList
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if edges.contains n || known.contains n || inCore env n || !env.contains n then continue
      -- A known constant is already hashed: it is no node, so no edge leads to it.
      let s := (succ n).filter fun x => !known.contains x
      edges := edges.insert n s
      nodes := nodes.push n
      todo := s.toList ++ todo
  let next := fun (n : Name) => edges.getD n #[]
  let mut fp : Std.HashMap Name UInt64 := known
  for comp in sccs nodes next do
    let members : Std.HashSet Name := comp.foldl (·.insert ·) {}
    let ref := fun (m : Name) =>
      if members.contains m then (19 : UInt64)
      else if inCore env m then mixHash 20 (hash m)
      else fp.getD m (mixHash 21 (hash m))
    let local_ := fun (n : Name) => match env.find? n with
      | some info => bodyHash info info.levelParams ref (if expandAliases then some env else none)
      | none => (0 : UInt64)
    let locals := comp.map local_
    let shape := (locals.qsort (· < ·)).foldl mixHash 22
    for n in comp, l in locals do
      fp := fp.insert n (mixHash shape l)
  return fp

/-- The source range Lean's elaborator recorded for a declaration: a
command's own, a `deriving` clause's instances at the class name in that
clause, and a macro's expansion at the macro call. Declarations added
straight to the kernel (`ofNat`, or any `addDecl`) record none. -/
def rangeOf (env : Environment) (n : Name) : Option DeclarationRange :=
  (declRangeExt.find? (level := .exported) env n <|> declRangeExt.find? (level := .server) env n).map
    (·.range)

def Position.le (a b : Position) : Bool :=
  a.line < b.line || (a.line == b.line && a.column ≤ b.column)

def within (inner outer : DeclarationRange) : Bool :=
  Position.le outer.pos inner.pos && Position.le inner.endPos outer.endPos

/-- A fieldless enumeration: one type, no parameters, indices or recursion,
and constructors without fields. -/
def enumeration (env : Environment) (i : InductiveVal) : Bool :=
  i.all.length == 1 && i.numParams == 0 && i.numIndices == 0 && !i.isRec && !i.isUnsafe &&
    !i.ctors.isEmpty && i.ctors.all fun c => match env.find? c with
      | some (.ctorInfo ci) => ci.numFields == 0
      | _ => false

/-- The classes whose stock deriving handlers write code fixed by an
enumeration's constructor count, and which the B0 build derives. Others
(`Hashable`, `Ord`) would qualify but are left out until a build needs
them; `Repr` and the like embed constructor names. -/
def stockClasses : List String := ["DecidableEq", "BEq"]

/-- What Lean's stock deriving handlers build for a fresh fieldless
enumeration of `k` constructors, `B0Dep.Stock.E<k>`, elaborated in a
scratch copy of the environment: the fingerprint of every definition that
`deriving instance` adds once the enumeration exists (`ofNat`, the
instances and their auxiliary functions, not `_sizeOf` or `casesOn`), to
its name. Constants of the real environment keep their fingerprints from
`fp`. -/
def stockDerived (fp : Std.HashMap Name UInt64) (k : Nat) : MetaM (Std.HashMap UInt64 Name) :=
  withCurrHeartbeats <| withoutModifyingEnv do
    let enum := Name.mkStr `B0Dep.Stock s!"E{k}"
    let elab_ := fun (src : String) => do
      match Parser.runParserCategory (← getEnv) `command src with
      | .ok stx => liftCommandElabM (Elab.Command.elabCommand stx)
      | .error e => throwError "stock enumeration: {e}"
    elab_ s!"inductive {enum} {" ".intercalate ((List.range k).map (s!"| c{·}"))}"
    let before ← getEnv
    elab_ s!"deriving instance {", ".intercalate stockClasses} for {enum}"
    let env ← getEnv
    let added := env.constants.map₂.foldl (init := #[]) fun acc n ci =>
      if before.contains n then acc else if ci matches .defnInfo _ then acc.push n else acc
    let prints := fingerprints env added fp
    return added.foldl (init := {}) fun acc n => match prints[n]? with
      | some h => acc.insert h n
      | none => acc

/-- The enumeration `I` a subject definition was derived for, if it is,
name-free, what Lean's stock handlers derive for an enumeration of `I`'s
constructor count (`stockDerived`): `DecidableEq`'s `I.ofNat` and instance,
`BEq`'s comparison of constructor indices, and the like. Such a
definition's fingerprint is fixed by that count, so it matches the derived
instances of every legacy enumeration of the same size.

The rebuild decides it, not the name or the source range: whatever wrote
the definition (a deriving handler, a macro, an `elab` with `addDecl`), it
is exempt only if it is the stock code, and anything else stays a
candidate. A source range is a further condition only, which keeps a
hand-written copy of stock code a candidate: `I` is of the definition's own
module, and the definition has no range or one inside `I`'s, where a `deriving` clause of `I` or a macro that also
writes `I` puts it. `I` itself must have a range. `stock` caches the
rebuilds by count. Only the subject side is exempt: legacy derived
instances keep their fingerprints, so a hand-written copy of one still
matches. -/
def derivedForEnum (fp : Std.HashMap Name UInt64) (stock : IO.Ref (Std.HashMap Nat (Std.HashMap UInt64 Name)))
    (n : Name) : MetaM (Option Name) := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? n | return none
  let some own := fp[n]? | return none
  for i in d.type.getUsedConstants ++ d.value.getUsedConstants do
    let some (.inductInfo iv) := env.find? i | continue
    -- Ranges are positions in one file, so they compare only within a module.
    unless enumeration env iv && moduleOf env i == moduleOf env n do continue
    let some outer := rangeOf env i | continue
    unless (rangeOf env n).all (within · outer) do continue
    let k := iv.ctors.length
    let prints ← match (← stock.get)[k]? with
      | some prints => pure prints
      | none => do
        let prints ← stockDerived fp k
        stock.modify (·.insert k prints)
        pure prints
    if prints.contains own then return some i
  return none

/-- Run a rebuild in a scratch copy of the environment with the heartbeat
budget of a command of its own, and with the kernel checking every
declaration before `addDecl` returns (`Elab.async` off), so that a rejected
one is an error here and not a message of the audit command. Any error,
running out of heartbeats included, is `fallback`, and whatever a failed
generator logs is dropped: a rebuild that does not finish exempts nothing,
so its definition stays a candidate. -/
def scratch (fallback : α) (x : MetaM α) : MetaM α := do
  let saved ← getThe Core.State
  try
    withOptions (Elab.async.set · false) <| withCurrHeartbeats <| withoutModifyingEnv <|
      tryCatchRuntimeEx x fun _ => pure fallback
  finally
    modifyThe Core.State ({ · with messages := saved.messages, snapshotTasks := saved.snapshotTasks })

/-- The fingerprint of a definition Lean's own generator builds in a scratch
copy of the environment (`scratch`), by `make`, which returns its name; none
if `make` fails or returns a name the environment already had (a cache hit
would compare a definition with itself). Constants of the real environment
keep their fingerprints from `fp`. -/
def rebuiltPrint (fp : Std.HashMap Name UInt64) (make : MetaM Name) : MetaM (Option UInt64) :=
  scratch none do
    let before ← getEnv
    let n ← make
    if before.contains n then return none
    return (fingerprints (← getEnv) #[n] fp)[n]?

/-- The name a constant of an inductive family takes in its twin
(`constructions`): its user name under `B0Dep.Twin`. -/
def twinName (n : Name) : Name :=
  `B0Dep.Twin ++ privateToUserName n

/-- Lean's own constructions for a twin of the inductive family of `ind`,
built in a scratch copy of the environment, by twin name (`twinName`) to
fingerprint. The twin is the family again, with every type and constructor
renamed and nothing else changed, added to the kernel, with the recursors of
its nested occurrences made known to the elaborator (`addAuxRecs`); then the
constructions run on it as Lean's inductive elaborator runs them on the
original (`mkAuxConstructions`, then `IndPredBelow.mkBelow`): `casesOn`,
`recOn`, `ctorIdx`, `ctorElim` and the per-constructor `elim`,
`noConfusionType`, `noConfusion` and the per-constructor `noConfusion`,
`below` and `brecOn`. Each generator decides for itself what to build: a
`Prop` inductive gets no `ctorIdx` and no `noConfusionType`, so neither name
of its twin exists. Fingerprints are name-free, so a construction of the
twin has the fingerprint of the original's construction of the same name.
Constants of the real environment keep their fingerprints from `fp`; empty
if any step fails (`scratch`). -/
def constructions (fp : Std.HashMap Name UInt64) (ind : Name) : MetaM (Std.HashMap Name UInt64) :=
  scratch {} do
      let .inductInfo iv ← getConstInfo ind | return {}
      let fam ← iv.all.mapM fun t => do
        let .inductInfo v ← getConstInfo t | throwError "{t} is not an inductive"
        return v
      let own : Std.HashSet Name := fam.foldl (fun acc v => (acc.insert v.name).insertMany v.ctors) {}
      let rename := fun (e : Expr) => e.replace fun
        | .const c ls => if own.contains c then some (.const (twinName c) ls) else none
        | _ => none
      let types ← fam.mapM fun v => do
        let ctors ← v.ctors.mapM fun c => do
          return { name := twinName c, type := rename (← getConstInfo c).type : Constructor }
        return { name := twinName v.name, type := rename v.type, ctors : InductiveType }
      let before ← getEnv
      addDecl (.inductDecl iv.levelParams iv.numParams types iv.isUnsafe)
      let twins := fam.map (twinName ·.name)
      -- The kernel's recursors of nested occurrences, made known to the
      -- elaborator as the inductive elaborator does (`addAuxRecs`).
      for t in twins do
        let mut i := 1
        while true do
          let aux := t ++ `rec |>.appendIndexAfter i
          let env ← getEnv
          let some const := env.toKernelEnv.find? aux | break
          let res ← env.addConstAsync aux .recursor
          res.commitConst res.asyncEnv (info? := const)
          res.commitCheckEnv res.asyncEnv
          setEnv res.mainEnv
          i := i + 1
      compileDecls twins.toArray (logErrors := false)
      for n in twins do
        mkCasesOn n
        mkRecOn n
        mkCtorIdx n
        mkCtorElim n
        mkNoConfusion n
        mkBelow n
      for n in twins do
        mkBRecOn n
      IndPredBelow.mkBelow twins.head!
      let env ← getEnv
      let added := env.constants.map₂.foldl (init := #[]) fun acc n ci =>
        if before.contains n then acc else if ci matches .defnInfo _ then acc.push n else acc
      let prints := fingerprints env added fp
      return added.foldl (init := {}) fun acc n => match prints[n]? with
        | some h => acc.insert n h
        | none => acc

/-- Whether Lean's own machinery made a subject definition that is
otherwise a candidate, and from what. Such a definition's shape is fixed by
an inductive type or a matcher's patterns, so it matches the same generated
definition of every legacy type or `match` of that shape. Each is decided by
building the definition again with Lean's own generator in a scratch
environment and comparing fingerprints, never by its name or a registry tag
alone: `addDecl`, `markAuxRecursor`, `markNoConfusion`,
`Match.addMatcherInfo`, `markSparseCasesOn` and, from a `module` with
`import all`, the sparse `casesOn` registry are open to any `elab`. A
definition that is tagged but not rebuilt to its own fingerprint is a
candidate like any other.

* `sparseCasesOn I`: tagged by `isSparseCasesOn`, and the fingerprint of
  the one `Lean.Meta.mkSparseCasesOn` builds from the inductive `I` and the
  constructors its recorded `SparseCasesOnInfo` names.
* `sizeOf R`: the fingerprint of the `_sizeOf` function
  `Lean.Meta.mkSizeOfFn` builds from the one recursor `R` its value applies.
* `splitter M`: a private name `M.splitter` for a
  registered matcher `M`, and the fingerprint of the splitter
  `Lean.Meta.Match.getEquationsFor M` builds again.
* `matcher F`: a registered matcher of the definition `F`, and the
  fingerprint of the matcher `Lean.Meta.Match.mkMatcher` builds from the
  input `Match.withMkMatcherInput` reads back from its type: the
  discriminants and the patterns of its alternatives. An exempt matcher
  that matches a legacy one has the same pattern table, treated as forced.
  The anchor `n.getPrefix` it reports is a label only: the comparison
  verifies the fingerprint, not that the prefix is the definition the
  matcher was built for.
* `sameCtor I`: `I.match_on_same_ctor` (with macro scopes) or its `het`
  auxiliary, which `deriving DecidableEq` writes, and the fingerprint of the
  one `mkCasesOnSameCtor` builds for `I`.
* `construction I`: a name of `I`'s or one of its constructors', and the
  fingerprint of the construction of the same name for `I`'s twin
  (`constructions`): an auxiliary recursor, `ctorIdx`, `ctorElim`,
  `noConfusionType` or `noConfusion`. `twins` caches them by family.

Rebuilt definitions are compared by fingerprint, not by term, because Lean
names a rebuilt definition's own auxiliary declarations after the module
that builds it. -/
def generatedKind (fp : Std.HashMap Name UInt64)
    (twins : IO.Ref (Std.HashMap Name (Std.HashMap Name UInt64))) (n : Name) :
    MetaM (Option (String × Name)) := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? n | return none
  let some own := fp[n]? | return none
  if isSparseCasesOn env n then
    if let some info ← getSparseCasesOnInfo n then
      if (← rebuiltPrint fp (mkSparseCasesOn info.indName info.insterestingCtors)) == some own then
        return some ("sparseCasesOn", info.indName)
  let recs := d.value.getUsedConstants.filter fun c => (env.find? c).any (· matches .recInfo _)
  if let #[r] := recs then
    let fresh := `_b0dep_sizeOf
    if (← rebuiltPrint fp (do mkSizeOfFn r fresh; pure fresh)) == some own then
      return some ("sizeOf", r)
  if let .str p "splitter" := n then
    if let some m := privateToUserName? p then
      if Meta.isMatcherCore env m then
        if (← rebuiltPrint fp (return (← Match.getEquationsFor m).splitterName)) == some own then
          return some ("splitter", m)
  -- `mkCasesOnSameCtor` registers its matcher too, but `mkMatcher` did not
  -- write it, so it is rebuilt as what it is.
  let (base, het) := match n.eraseMacroScopes with
    | .str b "het" => (b, true)
    | b => (b, false)
  if let .str i "match_on_same_ctor" := base then
    if (env.find? i).any (· matches .inductInfo _) then
      let fresh := `_b0dep_sameCtor
      let make := do mkCasesOnSameCtor fresh i; return if het then fresh ++ `het else fresh
      if (← rebuiltPrint fp make) == some own then
        return some ("sameCtor", i)
  else if Meta.isMatcherCore env n then
    let make := Match.withMkMatcherInput n (unfoldNamed := false) fun input => do
      let res ← Match.mkMatcher { input with matcherName := `_b0dep_matcher }
      res.addMatcher
      return res.matcher.getAppFn.constName
    if (← rebuiltPrint fp make) == some own then
      return some ("matcher", n.getPrefix)
  -- The inductive whose construction this may be: the name's prefix, or the
  -- inductive of the constructor that is (`I.c.noConfusion`, `I.c.elim`).
  for p in [n.getPrefix, n.getPrefix.getPrefix] do
    let ind? := match env.find? p with
      | some (.inductInfo _) => some p
      | some (.ctorInfo c) => some c.induct
      | _ => none
    let some ind := ind? | continue
    let some (.inductInfo iv) := env.find? ind | continue
    let key := iv.all.headD ind
    let built ← match (← twins.get)[key]? with
      | some b => pure b
      | none => do
        let b ← constructions fp key
        twins.modify (·.insert key b)
        pure b
    if built[twinName n]? == some own then
      return some ("construction", ind)
  return none

/-- Whether a constant is distinctive enough for a fingerprint match to mean
a copy. Name-free fingerprints make structurally identical declarations
equal, so small ones (an enumeration, a matcher, a two-node definition)
match unrelated code. Candidates are definitions and opaques whose value
mentions a non-core constant and is at least six levels deep, and
inductives one of whose constructor types mentions a non-core constant.
Nothing is dropped by its name or a registry tag: a `private def` is a
hand-written definition, the auxiliary definitions Lean adds for a
recursive or `partial` definition (`_unsafe_rec`, `_f`, `_sunfold`,
`_unary`) hold its body, and Lean's registries of matchers, auxiliary
recursors and `noConfusion` are tags any `elab` may set, as is any name: a
`Prop` inductive has no `ctorIdx` or `noConfusionType`, so those names are
free for a hand-written definition. A subject definition Lean generated is
exempt only by a rebuild (`derivedForEnum`, `generatedKind`). -/
def copyCandidate (env : Environment) (n : Name) : Bool :=
  let nonCore := fun (e : Expr) => e.getUsedConstants.any fun c => !inCore env c && c != n
  match env.find? n with
    | some (.defnInfo d) => d.value.approxDepth ≥ 6 && nonCore d.value
    | some (.opaqueInfo o) => o.value.approxDepth ≥ 6 && nonCore o.value
    | some (.inductInfo i) => i.ctors.any fun c => (env.find? c).any fun ci => nonCore ci.type
    | _ => false

/-! ### Trust -/

/-- The trust a reached constant takes on, if any. -/
def trustOf (env : Environment) (n : Name) : Array String := Id.run do
  let some info := env.find? n | return #[]
  let mut out := #[]
  match info with
  | .axiomInfo _ => out := out.push "axiom"
  | .opaqueInfo _ => out := out.push "opaque"
  | _ => pure ()
  if let some t := implementedBy env n then out := out.push s!"implemented_by {t}"
  if isExtern env n then out := out.push "extern"
  if info.isUnsafe then out := out.push "unsafe"
  return out

/-! ### Report -/

structure Config where
  roots : Array Name
  forbid : Array Name
  legacy : Array Name
  deriving Inhabited

def forbidden (c : Config) (m : Name) : Bool :=
  c.forbid.any (·.isPrefixOf m)

def isLegacy (c : Config) (m : Name) : Bool :=
  c.legacy.any (·.isPrefixOf m)

def hex (h : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - s.length) ++ s

def render (ns : List Name) : String :=
  " -> ".intercalate (ns.map toString)

/-- Print the raw report, one fact per line, tab-separated. `dep_audit.py`
sorts it into the inventory. -/
def report (c : Config) : MetaM Unit := do
  let env ← getEnv
  for r in c.roots do
    unless env.contains r do throwError "unknown root {r}"
  let reached := walk env c.roots
  let seeds := c.roots ++ reached.keys.toArray
  let fp := fingerprints env seeds
  let expanded := fingerprints env seeds (expandAliases := true)
  let stock ← IO.mkRef {}
  let twins ← IO.mkRef {}
  IO.println s!"toolchain\t{Lean.versionString}"
  for r in c.roots do
    let info ← getConstInfo r
    let printed ← withOptions (fun o => (o.setBool `pp.all true).setBool `pp.proofs true
        |>.setBool `pp.deepTerms true) do
      return toString (← ppExpr info.type)
    let ref := fun (m : Name) => if inCore env m then mixHash 20 (hash m) else fp.getD m (mixHash 21 (hash m))
    let stmt := (exprHash info.levelParams ref info.type).run' {}
    IO.println s!"root\t{r}\t{hex stmt}\t{moduleOf env r}"
    IO.println s!"statement\t{r}\t{printed.replace "\n" " "}"
    for m in importClosure env (moduleOf env r) do
      IO.println s!"import\t{r}\t{m}"
  for (n, info) in reached.toList do
    let m := moduleOf env n
    if core m then
      if let some (.axiomInfo _) := env.find? n then IO.println s!"axiom\t{n}"
      continue
    let some ci := env.find? n | continue
    let kind := match ci with
      | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
    IO.println s!"const\t{n}\t{m}\t{kind}\t{hex (fp.getD n 0)}\t{hex (identityHash ci)}\t{info.via.render}"
    if ci matches .axiomInfo _ then IO.println s!"axiom\t{n}"
    for t in trustOf env n do IO.println s!"trust\t{n}\t{t}"
    if forbidden c m then
      IO.println s!"forbidden\t{n}\t{m}\t{info.via.render}\t{render (pathTo reached n)}"
    else if !isLegacy c m && copyCandidate env n then
      let some h := expanded[n]? | throwError "missing expanded fingerprint for {n}"
      if let some i ← derivedForEnum fp stock n then
        IO.println s!"exempt\tderived\t{n}\t{i}\t{hex h}"
      else if let some (kind, anchor) ← generatedKind fp twins n then
        IO.println s!"exempt\t{kind}\t{n}\t{anchor}\t{hex h}"
      else
        IO.println s!"candidate\t{n}\t{hex h}"

/-- The fingerprint of every copy candidate in a legacy module. This runs
in its own process: importing legacy modules beside the subject would
change which module's copy of a shared auxiliary declaration (a match
splitter, say) the subject's walk sees. -/
def legacyPrints (c : Config) : MetaM Unit := do
  let env ← getEnv
  let names := (env.header.moduleNames.zip env.header.moduleData).foldl (init := #[])
    fun acc (m, d) => if isLegacy c m then acc ++ d.constNames else acc
  for m in env.header.moduleNames do
    if isLegacy c m then IO.println s!"legacymodule\t{m}"
  let fp := fingerprints env names
  let expanded := fingerprints env names (expandAliases := true)
  for n in names do
    if copyCandidate env n then
      let some h := fp[n]? | throwError "missing legacy fingerprint for {n}"
      let some a := expanded[n]? | throwError "missing expanded legacy fingerprint for {n}"
      IO.println s!"legacy\t{hex h}\t{n}\t{hex a}"

end B0Dep
