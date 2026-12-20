import Lean.Elab.Command
import Lean.Util.FoldConsts

/-! Author diagnostic only. Inspect compiled declarations from outside
    the subject, with a separate import graph rooted at its own module. -/
namespace F0029.B0.V1.Inventory
open Lean
abbrev Inspect := Elab.Command.CommandElabM

def legacy (n : Name) : Bool :=
  (`Pipeline.Surface.Tr).isPrefixOf n || (`Pipeline.Surface.Verify).isPrefixOf n

def owner (env : Environment) (n : Name) : Inspect Name := do
  let some i := env.getModuleIdxFor? n | throwError "no compiled owner for {n}"
  return env.header.moduleNames[i.toNat]!

/-- Include type, body (even opaque and theorem bodies), recursor rules
    and mutual inductives. Library nodes count and are traversed too. -/
def constants (env : Environment) (root : Name) : Inspect NameSet := do
  let mut seen : NameSet := {}
  let mut todo := [root]
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "no declaration for {n}"
    todo := c.getUsedConstantsAsSet.toList ++ todo
    if let .recInfo d := c then
      for r in d.rules do todo := r.ctor :: r.rhs.getUsedConstants.toList ++ todo
    if let .ctorInfo d := c then todo := d.induct :: todo
    if let .inductInfo d := c then todo := d.ctors ++ d.all ++ todo
  return seen

def imports (env : Environment) (root : Name) : Inspect (Array (Name × Array Name)) := do
  let mut table : NameMap (Array Name) := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    table := table.insert m (d.imports.map (·.module))
  let mut seen : NameSet := {}
  let mut todo := [← owner env root]
  let mut rows := #[]
  while let m :: rest := todo do
    todo := rest
    if seen.contains m then continue
    seen := seen.insert m
    let some deps := table.find? m | throwError "no imports for {m}"
    rows := rows.push (m,deps)
    todo := deps.toList ++ todo
  return rows

def inspect (root : Name) (file : String) : Inspect (Array Name × Array Name) := do
  let env ← getEnv
  let some (.thmInfo _) := env.find? root | throwError "expected theorem {root}"
  let mut nodes := #[]
  let mut used := #[]
  for n in (← constants env root).toList do
    let m ← owner env n
    if legacy m || legacy n then used := used.push n
    nodes := nodes.push (n.toString,m.toString)
  let edges ← imports env root
  let loaded := (edges.map Prod.fst).filter legacy
  let graph := edges.map fun (m,deps) => (m.toString,deps.map Name.toString)
  IO.FS.writeFile (file ++ "-imports.json") (toJson graph).compress
  IO.FS.writeFile (file ++ "-constants.json") (toJson nodes).compress
  logInfo m!"{root}: {nodes.size} constants ({used.size} banned), {edges.size} imports ({loaded.size} banned)"
  return (used,loaded)

def requireClean (root : Name) (file : String) : Inspect Unit := do
  let (used,loaded) ← inspect root file
  unless used.isEmpty do throwError "legacy constants from {root}: {used}"
  unless loaded.isEmpty do throwError "legacy imports from {root}: {loaded}"

end F0029.B0.V1.Inventory
