import LoadingStart
import SemSystemV2

/- Elaboration for the selected, linked and specialized frame only.
   No rewriting of the model, projection, or pending mapping bodies. -/
namespace ExpandedMatch
open Surface SourceSem

def alternatives : Arm → Option (List Arm)
  | .mk (.mk (.or ps) _) b s => do
    guard (!ps.isEmpty)
    return ps.map (.mk · b s)
  | a => some [a]

-- A named payload is represented in declaration order by the evaluator's
-- positional constructor. Only unique constructors and finite integer fields.
def payloadTypes (c : Ctx) (fs : List FieldDecl) : Option (List TypeExpr) := do
  guard (!fs.isEmpty && (fs.map (·.name.text)).Nodup)
  fs.mapM fun f => do
    let .ok t := F0.Loading.expand c.frame.aliases 32 f.ty | none
    let .mk (.range a b inc) _ := t | none
    let .ok (lo,hi) := boundOf a b inc | none
    guard (lo ≤ hi && hi - lo < 64)
    return t

def unique (c : Ctx) (k : String) : Bool :=
  (c.frame.ctors.flatMap (·.2)).countP (·.name.text == k) == 1

def positional (c : Ctx) (decl : CtorDecl) : Option CtorDecl := do
  let .named fs := decl.payload | return decl
  guard (unique c decl.name.text)
  return {decl with payload := .positional (← payloadTypes c fs)}

-- Bound the Cartesian product before materializing it.
private def rows (ts : List TypeExpr) : Option (List (List Val)) := do
  let mut acc := [[]]
  for t in ts do
    let .ok xs := rangeDomain t | none
    guard (acc.length * xs.length ≤ 64)
    acc := acc.flatMap fun r => xs.map (fun v => r ++ [v])
  return acc

def call (k : Ident) (args : List Expr) (s : Span) : Expr :=
  .mk (.call (.mk (.path ⟨[k],s⟩) s) (args.map (.mk none ·))) s

-- Named patterns bind every declared field once, in declaration order.
-- Use explicit equality even on the final row: an invalid value is a gap.
def named (c : Ctx) (bound : List String) (x : Expr) (arms : List Arm) : Option Expr := do
  let some (.variant owner) := tyOf c budget (bound.map (·, none)) x | none
  let [(_,ds)] := c.frame.ctors.filter (·.1 == owner) | none
  let names := ds.map (·.name.text)
  guard (!names.isEmpty && names.Nodup)
  let mut seen := []
  let mut tests : List (Expr × Expr × Span) := []
  for .mk (.mk p _) b s in arms do
    let k ← match p with
      | .path ⟨[k],_⟩ | .named ⟨[k],_⟩ _ false => some k
      | _ => none
    guard (unique c k.text && !bound.contains k.text && !c.frame.constTys.any (·.1 == k.text))
    let [d] := ds.filter (·.name.text == k.text) | none
    seen := k.text :: seen
    match p, d.payload with
    | .path path, .none => tests := (.mk (.path path) s,b,s) :: tests
    | .named _ fields false, .named fs =>
      guard (fields.all (·.2.isNone) && fields.map (·.1.text) == fs.map (·.name.text))
      for vs in ← rows (← payloadTypes c fs) do
        let args ← vs.mapM fun v => do
          let .int z := v | none
          pure (Expr.mk (.int z) s)
        let binds := (fs.zip args).map fun (f,a) =>
          Stmt.let_ (.mk (.path ⟨[f.name],s⟩) s) none a s
        tests := (call k args s, .mk (.block (.mk binds b s)) s, s) :: tests
    | _, _ => none
  guard (names.all seen.contains)
  return tests.foldl (fun rest (k,b,s) =>
    .mk (.if_ (.mk (.binary .eq x k) s) (.mk [] b s) (some rest)) s)
    (Expr.mk .hole (exprSpan x))

-- Visit match bodies, block tails, conditionals and record writes. Unhandled
-- expression sites retain the frozen evaluator's fail-closed behavior.
def rewrite (c : Ctx) (bound : List String) : Nat → Expr → Option Expr
  | 0, _ => none
  | n+1, e@(.mk kind s) => do
    let go := rewrite c bound n
    let block := fun (b : Block) => do
      let .mk ss tail t := b
      let locals := ss.filterMap fun | .let_ p .. => patternName p | _ => none
      pure (Block.mk ss (← rewrite c (locals ++ bound) n tail) t)
    match kind with
    | .match_ x arms =>
      let flat ← (← arms.mapM alternatives).flatten.mapM fun | .mk p b t => do
        let binders := match p with
          | .mk (.named _ fs _) _ => fs.map (·.1.text)
          | _ => []
        pure (Arm.mk p (← rewrite c (binders ++ bound) n b) t)
      if flat.any (fun | .mk (.mk (.named ..) _) .. => true | _ => false) then
        named c bound x flat
      else SemSystemV2.dispatch c bound x flat
    | .block b => return .mk (.block (← block b)) s
    | .if_ cond b o => return .mk (.if_ cond (← block b) (← o.mapM go)) s
    | .quant q bs (.mk [] body t) =>
      let ns ← bs.mapM fun | .mk p .. => patternName p
      return .mk (.quant q bs (.mk [] (← rewrite c (ns ++ bound) n body) t)) s
    | .struct p ts fields base =>
      let fs ← fields.mapM fun (k,o) => do pure (k, ← o.mapM go)
      if let [k] := p.segments then
        if let [d] := (c.frame.ctors.flatMap (·.2)).filter (·.name.text == k.text) then
          if let .named ds := d.payload then
            guard (ts.isEmpty && base.isNone && fs.map (·.1.text) == ds.map (·.name.text))
            return call k (fs.map fun (i,o) => o.getD (.mk (.path ⟨[i],s⟩) s)) s
      return .mk (.struct p ts fs base) s
    | _ => return e

-- Only the identity comprehension of an entire finite atom domain. Check
-- lexical resolution before emitting literal elements into a guard.
def guardExpr (c : Ctx) (bound : List String) (e : Expr) : Option Expr := do
  let .mk (.binary .eq lhs (.mk (.setOf (.mk (.path ⟨[x],_⟩) _)
      [.mk p (.type t) _] none) u)) s := e | return e
  guard (patternName p == some x.text)
  let some (.atoms owner) := ofType c t | none
  let some labels := Ident.lookup owner c.frame.domains | none
  guard (labels.Nodup && labels.length ≤ budget)
  let xs ← labels.zipIdx.mapM fun (l,i) => do
    guard (!bound.contains l && resolveName c ⟨[],none,[]⟩ l == .ok (.atom owner i))
    return Expr.mk (.path ⟨[⟨l,u⟩],u⟩) u
  return .mk (.binary .eq lhs (.mk (.set xs) u)) s

def method (c : Ctx) (f : FnItem) : Option FnItem := do
  let bound := f.params.map fun | .mk x .. => x.text
  let .mk ss e s := f.body
  let locals := ss.filterMap fun | .let_ p .. => patternName p | _ => none
  let ss ← ss.mapM fun
    | .require guard s => do pure (Stmt.require (← guardExpr c (locals ++ bound) guard) s)
    | st => some st
  return { f with body := .mk ss (← rewrite c (locals ++ bound) 64 e) s }

def lower (c : Ctx) : Option Ctx := do
  let fr := c.frame
  let ctors ← fr.ctors.mapM fun (k,cs) => do pure (k, ← cs.mapM (positional c))
  let methods ← fr.methods.mapM (method c)
  let requests ← fr.requests.mapM fun (o,f) => do pure (o, ← method c f)
  let next ← method c fr.next
  return {c with frame := {fr with ctors, methods, requests, next}}

end ExpandedMatch
