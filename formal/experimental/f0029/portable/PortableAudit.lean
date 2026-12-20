import PortableDigest

/- The verifier imports no proposition or proof from the target. As in
SpecFreeze, inspect it in a second environment, with separate traversals
for the meaning of the claim and for everything needed to prove it. -/
namespace Portable.Audit
open Lean

def closure (env : Environment) (roots : List Name) (proofs : Bool) : IO NameSet := do
  if roots.isEmpty then throw (IO.userError "empty audit roots")
  let mut seen : NameSet := {}
  let mut todo := roots
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw (IO.userError s!"missing dependency {n}")
    let deps := if c.isTheorem && !proofs then c.type.getUsedConstantsAsSet
                else c.getUsedConstantsAsSet
    todo := deps.toList ++ todo
    if let .inductInfo d := c then todo := d.all ++ todo
    if let .recInfo d := c then
      for r in d.rules do todo := r.ctor :: r.rhs.getUsedConstants.toList ++ todo
  return seen

-- Candidate policy for #577. Exact owners are required, including Fx and
-- TypedTLA.Inductive. No project namespace prefix grants permission.
private def commonModules : List Name := [
  `InductionSelect, `Surface.Check.Base, `Surface.Check.Expr, `Surface.Check.Model,
  `Surface.Effects, `Surface.Pure, `Surface.Syntax,
  `TypedTLA.Actions, `TypedTLA.Eval, `TypedTLA.Inductive, `TypedTLA.Mode,
  `TypedTLA.Order, `TypedTLA.Syntax, `TypedTLA.TypingM,
  `Pipeline.FreeVars, `Pipeline.Fx, `Pipeline.FxLink, `Pipeline.FxModel,
  `Pipeline.FxTyping, `Pipeline.IR.RefineSymVerify, `Pipeline.Model,
  `Pipeline.SymModel, `Pipeline.Temp, `Pipeline.Typing,
  `Pipeline.Surface.Ast, `Pipeline.Surface.Diff, `Pipeline.Surface.Entries,
  `Pipeline.Surface.Erase, `Pipeline.Surface.Front, `Pipeline.Surface.Handles,
  `Pipeline.Surface.Hoist, `Pipeline.Surface.Limits, `Pipeline.Surface.Meaning,
  `Pipeline.Surface.Verify, `Pipeline.Surface.Tr.Accept, `Pipeline.Surface.Tr.Base,
  `Pipeline.Surface.Tr.Cx, `Pipeline.Surface.Tr.Expr, `Pipeline.Surface.Tr.Full,
  `Pipeline.Surface.Tr.Fx, `Pipeline.Surface.Tr.FxRefine, `Pipeline.Surface.Tr.IRDiff,
  `Pipeline.Surface.Tr.Model, `Pipeline.Surface.Tr.Pattern, `Pipeline.Surface.Tr.Props,
  `Pipeline.Surface.Tr.Reading, `Pipeline.Surface.Tr.Refine, `Pipeline.Surface.Tr.Sym]

-- Frozen separately from the target environment. Preserve numeric components
-- and namespace boundaries. Names alone cannot freeze definition bodies:
-- PortableBase, ReviewedInput and the graph check pin those inputs separately.
private def componentName (n : Name) : Json :=
  toJson (n.components.map fun
    | .num _ k => toJson k
    | .str _ s => toJson s
    | .anonymous => Json.null)

def checkDependencies (trusted : Kernel.Environment) (env : Environment)
    (reached : NameSet) (family : Bool) : IO Unit := do
  let modules := commonModules ++ if family then [`ParametricInput, `DriverInput, `Frame] else []
  let mut owners : NameSet := {}
  let mut records := #[]
  for n in reached.toList.toArray.qsort Name.lt do
    if (trusted.find? n).isSome then continue
    let some idx := env.getModuleIdxFor? n | throw (IO.userError s!"missing owner {n}")
    let owner := env.header.moduleNames[idx.toNat]!
    unless modules.contains owner do
      throw (IO.userError s!"forbidden statement dependency {n} from {owner}")
    owners := owners.insert owner
    records := records.push (Json.arr #[componentName owner, componentName n])
  for m in modules do
    unless owners.contains m do throw (IO.userError s!"missing statement module {m}")
  let pin := if family then "09ce97b2a55d11dc2f82ec872b27028088eff8b084cdc67e65866a2a79984429"
             else "09da251ff9fab00ec952e464ca8e541836cfdeb152a558cb888b66cab1eee2c8"
  unless sha256 (Json.arr records).compress.toUTF8 == pin do
    throw (IO.userError "unreviewed statement declarations")

def statement (trusted : Kernel.Environment) (env : Environment)
    (root expected : Name) (family : Bool) : IO Unit := do
  let some (.thmInfo thm) := env.find? root | throw (IO.userError s!"expected theorem {root}")
  let some (.defnInfo spec) := env.find? expected | throw (IO.userError s!"missing spec {expected}")
  let reached ← closure env thm.type.getUsedConstants.toList false
  checkDependencies trusted env reached family
  unless thm.levelParams.isEmpty && spec.levelParams.isEmpty &&
      (⟨thm.type⟩ : ExprStructEq) == ⟨spec.value⟩ do
    throw (IO.userError s!"wrong kernel statement {root}")
  IO.println s!"checked {root} against pinned statement dependencies"

-- Only declarations already present, unchanged, in the independent Lean
-- environment can be reused. Replay includes auxiliary proofs and the
-- reduction rules reached through inductive definitions.
def replay (trusted : Kernel.Environment) (env : Environment) (roots : List Name) : IO Unit := do
  for root in roots do
    let some (.thmInfo _) := env.find? root | throw (IO.userError s!"expected theorem {root}")
  let names ← closure env roots true
  let mut additions : Std.HashMap Name ConstantInfo := {}
  let mut axioms : NameSet := {}
  for n in names do
    let some c := env.find? n | throw (IO.userError s!"missing declaration {n}")
    if c.isUnsafe || c.isPartial then throw (IO.userError s!"cannot replay {n}")
    if c.isAxiom then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
        throw (IO.userError s!"unapproved axiom {n}")
      axioms := axioms.insert n
    if let some original := trusted.find? n then
      unless original == c do throw (IO.userError s!"conflicting declaration {n}")
    else
      if c.isAxiom then throw (IO.userError s!"unknown axiom {n}")
      additions := additions.insert n c
  let checked ← trusted.replay additions
  for (n, _) in additions do
    unless (checked.find? n).isSome do throw (IO.userError s!"missing after replay {n}")
  IO.println s!"kernel replayed {additions.size} declarations, axioms {axioms.toList}"

end Portable.Audit
