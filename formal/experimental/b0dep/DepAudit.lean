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

/-- A 64-bit hash of a term in which every constant (and the structure of
every projection) is replaced by `ref`, so the names of non-core constants
never enter it. Binder names, binder information and metadata are left
out. Shared subterms are hashed once. -/
partial def exprHash (params : List Name) (ref : Name → UInt64) (e : Expr) :
    StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let h ← match e with
    | .bvar i => pure (mixHash 1 (hash i))
    | .fvar _ => pure 2
    | .mvar _ => pure 3
    | .sort l => pure (mixHash 4 (levelHash params l))
    | .const n ls => pure (mixHash 5 (ls.foldl (fun a l => mixHash a (levelHash params l)) (ref n)))
    | .app f a => return mixHash 6 (mixHash (← exprHash params ref f) (← exprHash params ref a))
    | .lam _ t b _ => return mixHash 7 (mixHash (← exprHash params ref t) (← exprHash params ref b))
    | .forallE _ t b _ =>
      return mixHash 8 (mixHash (← exprHash params ref t) (← exprHash params ref b))
    | .letE _ t v b _ => return mixHash 9 (mixHash (← exprHash params ref t)
        (mixHash (← exprHash params ref v) (← exprHash params ref b)))
    | .lit (.natVal n) => pure (mixHash 10 (hash n))
    | .lit (.strVal s) => pure (mixHash 17 (hash s))
    | .mdata _ b => exprHash params ref b
    | .proj s i b => return mixHash 18 (mixHash (ref s) (mixHash (hash i) (← exprHash params ref b)))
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
def bodyHash (info : ConstantInfo) (params : List Name) (ref : Name → UInt64) : UInt64 :=
  let h := fun e => (exprHash params ref e).run' {}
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
name. -/
def fingerprints (env : Environment) (seeds : Array Name) : Std.HashMap Name UInt64 := Id.run do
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
      if edges.contains n || inCore env n || !env.contains n then continue
      let s := succ n
      edges := edges.insert n s
      nodes := nodes.push n
      todo := s.toList ++ todo
  let next := fun (n : Name) => edges.getD n #[]
  let mut fp : Std.HashMap Name UInt64 := {}
  for comp in sccs nodes next do
    let members : Std.HashSet Name := comp.foldl (·.insert ·) {}
    let ref := fun (m : Name) =>
      if members.contains m then (19 : UInt64)
      else if inCore env m then mixHash 20 (hash m)
      else fp.getD m (mixHash 21 (hash m))
    let local_ := fun (n : Name) => match env.find? n with
      | some info => bodyHash info info.levelParams ref
      | none => (0 : UInt64)
    let locals := comp.map local_
    let shape := (locals.qsort (· < ·)).foldl mixHash 22
    for n in comp, l in locals do
      fp := fp.insert n (mixHash shape l)
  return fp

/-- The source range Lean's elaborator recorded for a declaration. The
deriving handlers record a derived instance at its class name in the
`deriving` clause, and record nothing for the declarations they add straight
to the kernel (an enumeration's `ofNat`). -/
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

/-- Whether a subject definition is what a deriving handler generated for a
fieldless enumeration `I` of its own module: `DecidableEq`'s `I.ofNat` and instance,
`BEq`'s comparison of constructor indices, and the like. Such a definition's
fingerprint is fixed by the number of `I`'s constructors, so it matches the
derived instances of every other enumeration of that size. Two pieces of
Lean's own metadata decide it, never the name: its declaration range is
absent or lies inside `I`'s (the `deriving` clause is part of `I`'s command,
and a hand-written declaration is a command of its own), and every non-core
constant its type and value mention is `I`, a constructor of `I`, or a
declaration of `I`'s module whose range is likewise absent or inside `I`'s.
`I` must have a range of its own, so a build without declaration ranges
exempts nothing. Only the subject side is exempt: legacy derived instances
keep their fingerprints, so a hand-written copy of one still matches. Every
fingerprint is computed either way and enters those of its users. -/
def derivedForEnum (env : Environment) (n : Name) : Bool := Id.run do
  let some (.defnInfo d) := env.find? n | return false
  let m := moduleOf env n
  let used := (d.type.getUsedConstants ++ d.value.getUsedConstants).filter fun c => !inCore env c
  for i in used do
    let some (.inductInfo iv) := env.find? i | continue
    unless moduleOf env i == m && enumeration env iv do continue
    let some outer := rangeOf env i | continue
    let inside := fun (c : Name) => (rangeOf env c).all (within · outer)
    let family := fun (c : Name) => c == i || iv.ctors.contains c || (moduleOf env c == m && inside c)
    if inside n && used.all family then return true
  return false

/-- Whether a constant is distinctive enough for a fingerprint match to mean
a copy. Name-free fingerprints make structurally identical declarations
equal, so small ones (an enumeration, a matcher, a two-node definition)
match unrelated code. Candidates are hand-written definitions and opaques
whose value mentions a non-core constant and is at least six levels deep,
and inductives one of whose constructor types mentions a non-core constant.
Generated declarations (matchers, auxiliary recursors, `noConfusion`,
`noConfusionType`, `ctorIdx`, internal names) are never candidates. -/
def copyCandidate (env : Environment) (n : Name) : Bool :=
  let nonCore := fun (e : Expr) => e.getUsedConstants.any fun c => !inCore env c && c != n
  let generated := n.isInternal || Meta.isMatcherCore env n || isAuxRecursor env n ||
    isNoConfusion env n ||
    (match n with | .str _ "ctorIdx" | .str _ "noConfusionType" => true | _ => false)
  !generated && match env.find? n with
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
  let fp := fingerprints env (c.roots ++ reached.keys.toArray)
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
    else if !isLegacy c m && copyCandidate env n && !derivedForEnum env n then
      IO.println s!"candidate\t{n}"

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
  for n in names do
    if copyCandidate env n then
      if let some h := fp[n]? then IO.println s!"legacy\t{hex h}\t{n}"

end B0Dep
