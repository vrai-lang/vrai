import Lean.Elab.Command

/-!
# A definition with one of its constants as a parameter

`abstract_constant c in root as pre` writes, for `root` and every definition under it that uses `c`, a
copy `pre.name` with a new first argument. In the copy that argument stands where `c` stood, and nothing else changes.

This command only writes terms. For each copy it also states `pre.name.same : name = pre.name c` and
proves it from the same fact for the copies below, so the kernel checks that the copy at `c` is the original. The argument is a variable, so
no copy can look at what it is given.
-/

open Lean Elab Command Meta

namespace F0.Wide

/-- The definitions under `root` that use `c`, each after those it uses. -/
partial def users (env : Environment) (c root : Name) : Array Name := Id.run do
  let rec visit (n : Name) : StateM (Std.HashMap Name Bool × Array Name) Bool := do
    if n == c then return true
    if let some b := (← get).1[n]? then return b
    let some (.defnInfo d) := env.find? n | return false
    modify fun s => (s.1.insert n false, s.2)
    let mut uses := false
    for m in d.value.getUsedConstants do
      if ← visit m then uses := true
    if uses then modify fun s => (s.1.insert n true, s.2.push n)
    return uses
  ((visit root).run ({}, #[])).2.2

def rename (pre c n : Name) : Name :=
  pre ++ n.replacePrefix c.getPrefix .anonymous

elab "abstract_constant " c:ident " in " root:ident " as " pre:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo root
  let pre := pre.getId
  let env ← getEnv
  let names := users env c root
  let some target := env.find? c | throwError "no constant {c}"
  unless target.levelParams.isEmpty do throwError "{c} has universe parameters"
  for n in names do
    let some (.defnInfo d) := env.find? n | throwError "no definition {n}"
    -- A copy of a type would need a copy of every term of it.
    if d.type.getUsedConstants.any (fun m => m == c || names.contains m) then
      throwError "the type of {n} uses {c}"
    let new := rename pre c n
    let copied := fun (m : Name) => m != n && names.contains m
    liftTermElabM do
      -- The body over everything that differs: `c` first, then each copied constant it uses.
      let used := (d.value.foldConsts (init := #[]) fun m ms => if copied m then ms.push m else ms)
      let insts := Id.run do
        let mut found : Array Expr := #[]
        for m in used do
          let some e := d.value.find? (·.isConstOf m) | continue
          found := found.push e
        found
      -- One level instance for each constant is all this supports.
      if (d.value.find? fun e => e.isConst && copied e.constName! && !insts.contains e).isSome then
        throwError "{n} uses a constant at two universe levels"
      let type ← mkArrow target.type d.type
      let ls := d.levelParams.map mkLevelParam
      let kinds ← insts.mapM (inferType ·)
      let decls := #[(`over, target.type)] ++ kinds.mapIdx fun i t => (Name.mkSimple s!"f{i}", t)
      let open_ ← withLocalDeclsDND decls fun xs => do
        mkLambdaFVars xs <| d.value.replace fun e =>
          if !e.isConst then none
          else if e.constName! == c then some xs[0]!
          else (insts.idxOf? e).map fun i => xs[i + 1]!
      let copyAt := fun (e x : Expr) => mkApp (mkConst (rename pre c e.constName!) e.constLevels!) x
      let value ← withLocalDeclD `over target.type fun x =>
        mkLambdaFVars #[x] (open_.beta (#[x] ++ insts.map (copyAt · x)))
      addDecl <| .defnDecl { d with name := new, type, value, all := [new] }
      setReducibilityStatus new (← getReducibilityStatus n)
      let c := mkConst c
      let mut proof ← mkEqRefl (mkApp open_ c)
      for e in insts do
        let k := rename pre c.constName! e.constName! ++ `same
        proof ← mkCongr proof (mkConst k e.constLevels!)
      let u ← getLevel d.type
      addDecl <| .thmDecl {
        name := new ++ `same, levelParams := d.levelParams
        type := mkApp3 (mkConst ``Eq [u]) d.type (mkConst n ls) (mkApp (mkConst new ls) c)
        value := proof }

end F0.Wide
