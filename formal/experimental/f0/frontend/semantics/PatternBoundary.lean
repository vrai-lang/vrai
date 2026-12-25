import SemSystemV2

/- Isolated checks for the frozen reader's match and require-let gaps.
   No source claim imports this module. -/
namespace Frontend.PatternBoundary
open Surface SourceSem

-- Only grouped literals can share an arm without binding analysis.
-- Preserve source order and subject every alternative to the scalar plan.
def grouped (ctx : Ctx) (bound : List String) (x : Expr) (arms : List Arm) : Option Expr := do
  let groups ← arms.mapM fun
    | .mk (.mk (.or ps) _) b s => do
      guard (ps.length ≥ 2 && ps.all fun
        | .mk (.path _) _ | .mk (.int _) _ | .mk (.bool _) _ => true
        | _ => false)
      pure (ps.map fun p => Arm.mk p b s)
    | a => pure [a]
  SemSystemV2.dispatch ctx bound x groups.flatten

private def fits (ctx : Ctx) (t : TypeExpr) (v : Val) : Bool := Id.run do
  let some ty := ofType ctx t | return false
  let .ok true := checkValue ctx .range SourceSem.checkDepth ty v | return false
  match ty,v with
  | .range .., .int i => return inRange i
  | .atoms d, .atom _ i =>
    let some atoms := Ident.lookup d ctx.frame.domains | return false
    return i < atoms.length
  | .set (.atoms d), .set xs =>
    let some atoms := Ident.lookup d ctx.frame.domains | return false
    return canon xs.toList == some xs.toList && xs.toList.all fun
      | .atom _ i => decide (i < atoms.length)
      | _ => false
  | _,_ => return false

private def types : Payload → List TypeExpr
  | .none => []
  | .named fields => fields.map (·.ty)
  | .positional ts => ts

-- A well-typed miss disables a require-let. A malformed pattern or
-- ill-typed scrutinee is a gap, even on a different constructor.
def bindings (ctx : Ctx) (owner : String) (p : Pattern) (value : Val) :
    Res (Option (List (String × Val))) := do
  let .ctor actual i args := value | .gap (.frame "variant value")
  let [(_,cs)] := ctx.frame.ctors.filter (·.1 == owner) | .gap (.frame "variant type")
  let some tag := cs[i]? | .gap (.frame "variant tag")
  let ts := types tag.payload
  let vs := args.toList
  unless actual == owner && ts.length == vs.length && (ts.zip vs).all (fun (t,v) => fits ctx t v)
    do .gap (.frame "variant payload")
  let path ← match p with
    | .mk (.positional path _) _ | .mk (.named path _ false) _ => pure path
    | _ => Res.gap (.frame "variant pattern")
  let [key] := path.segments | .gap (.frame "constructor path")
  let [target] := (ctx.frame.ctors.flatMap (·.2)).filter (·.name.text == key.text)
    | .gap (.frame "ambiguous constructor")
  unless cs.any (·.name.text == key.text) do .gap (.frame "wrong constructor owner")
  let names ← match p, target.payload with
    | .mk (.positional _ [arg]) _, .positional [_] => do
      let some x := patternName arg | Res.gap (.frame "payload binder")
      pure [x]
    | .mk (.named _ fs false) _, .named ds => do
      unless fs.all (·.2.isNone) && fs.map (·.1.text) == ds.map (·.name.text)
        do Res.gap (.frame "payload fields")
      pure (fs.map (·.1.text))
    | _,_ => Res.gap (.frame "constructor arity")
  unless names.eraseDups == names do .gap (.frame "duplicate binder")
  if tag.name.text != key.text then return none
  return some (names.zip vs)

end Frontend.PatternBoundary
