import MapDischarge

/- A one-column tuple strategy for dispatch on a source scalar. The
   frozen evaluator has no match case. Keep the checked elaboration
   separate from proofs on an unmodified safety projection. -/
namespace TupleProof.Dispatch
open Surface SourceSem

inductive Scalar where
  | int
  | bool
  | variant (owner : String) (labels : List String)

def Scalar.valid : Scalar → Val → Bool
  | .int, .int z => inRange z
  | .bool, .bool _ => true
  | .variant name labels, .ctor n i .nil => name == n && i < labels.length
  | _, _ => false

def Scalar.size : Scalar → Option Nat
  | .int => none
  | .bool => some 2
  | .variant _ names => some names.length

structure Column where
  owner : String
  field : String
  scalar : Scalar

def Column.row (l : Column) (x : Val) := Val.record l.owner [l.field] (.cons x .nil)

def column (fr : Frame) : Option Column := do
  let [f] := fr.state.fields | none
  let n ← typeName? f.ty
  let l := Column.mk fr.state.name.text f.name.text
  if n == "Int" then return l .int
  if n == "Bool" then return l .bool
  let [(_,cs)] := fr.ctors.filter (·.1 == n) | none
  let names := cs.map (·.name.text)
  guard (!names.isEmpty && names.length ≤ 32 && names.eraseDups == names)
  for d in cs do
    let .none := d.payload | none
    guard ((fr.ctors.flatMap (·.2)).countP (·.name.text == d.name.text) == 1)
    guard (!fr.constTys.any (·.1 == d.name.text))
  return l (.variant n names)

-- None is self, never a disabled alternative. A disabled branch yields [].
abbrev Batch := List (Option Val)

private def literal (c : Ctx) (l : Column) (e : Expr) : Option Val := do
  let .ok v := eval budget c ⟨[],none,[]⟩ e | none
  guard (l.scalar.valid v)
  return v

private def branch (c : Ctx) (l : Column) : Nat → Env → Expr → Option Batch
  | 0, _, _ => none
  | n+1, env, e@(.mk k _) => do
    let go := branch c l n
    match k with
    | .selfValue => return [none]
    | .struct .. =>
      let .ok (.record t [f] (.cons v .nil)) := eval budget c env e | none
      guard (t == l.owner && f == l.field && l.scalar.valid v)
      return [some v]
    | .any [] (.arms xs) => return (← xs.mapM (go env)).flatten
    | .block (.mk [] b _) => go env b
    | .block (.mk [.require g _] b _) =>
      let .ok (.bool enabled) := eval budget c env g | none
      if enabled then go env b else return []
    | .method (.mk .selfValue _) id args =>
      let some f := method? c .action id.text | none
      guard (typeName? f.ret == some l.owner && f.typeParams.isEmpty)
      let vs ← args.mapM fun | .mk key a => do
        guard key.isNone
        let .ok v := eval budget c env a | none
        return v
      let .ok localEnv := bindParams c ⟨[],none,[]⟩ f.params vs | none
      go localEnv (.mk (.block f.body) f.span)
    | _ => none

private def patternExpr : Pattern → Option Expr
  | .mk (.int z) s => some (.mk (.int z) s)
  | .mk (.bool b) s => some (.mk (.bool b) s)
  | .mk (.path p) s => some (.mk (.path p) s)
  | _ => none

structure Switch where
  tests : List (Val × Batch)
  otherwise : Batch
  body : Expr

-- Distinct literal cases and either a final wildcard or exact finite
-- coverage. The last case then acts as the default on valid inputs.
private def casesOf (c : Ctx) (l : Column) (x : Expr) (seen : List Val) :
    List Arm → Option Switch
  | [] => none
  | .mk pat body s :: rest => do
    let ys ← branch c l 32 ⟨[],none,[]⟩ body
    if let .mk .wild _ := pat then
      guard rest.isEmpty
      return ⟨[],ys,body⟩
    let rhs ← patternExpr pat
    let key ← literal c l rhs
    match pat,key with
    | .mk (.path ⟨[k],_⟩) _,.ctor t i .nil
    | .mk (.path ⟨[_,k],_⟩) _,.ctor t i .nil =>
      let some d := ctorDecl? c t i | none
      guard (k.text == d.name.text)
    | .mk (.int _) _,.int _ | .mk (.bool _) _,.bool _ => pure ()
    | _,_ => none
    guard (key ∉ seen)
    if rest.isEmpty then
      guard (l.scalar.size == some (seen.length + 1))
      return ⟨[],ys,body⟩
    let more ← casesOf c l x (key :: seen) rest
    let test := Expr.mk (.binary .eq x rhs) s
    return ⟨(key,ys) :: more.tests,more.otherwise,.mk (.if_ test (.mk [] body s) (some more.body)) s⟩

structure Plan where
  col : Column
  tests : List (Val × Batch)
  otherwise : Batch

structure Input where
  graph : Graph
  plan : Plan

private def replaceNext (g : Graph) (c : Ctx) (body : Block) : Graph :=
  { g with lowered := [], files := g.files.map fun f =>
    { f with ast := ⟨f.ast.items.map fun
      | .impl i => .impl (if i.ty.text == c.frame.state.name.text && i.traitPath.isNone then
          { i with items := i.items.map fun fn =>
            if fn.name.text == c.frame.next.name.text then {fn with body} else fn } else i)
      | it => it⟩ } }

-- Canonical dispatch has already rendered match arms as ordered tests.
-- Preserve the exact fall-through chain for the symbolic Bridge equation.
private def testsOf (c : Ctx) (l : Column) : Nat → Expr → Option Plan
  | 0, _ => none
  | n+1, e => do
    if let .mk (.if_ (.mk (.binary .eq (.mk (.field (.mk .selfValue _) f) _) rhs) _)
        (.mk [] a _) (some b)) _ := e then
      guard (f.text == l.field)
      let v ← literal c l rhs
      let yes ← branch c l 32 ⟨[],none,[]⟩ a
      let more ← testsOf c l n b
      return ⟨l,(v,yes)::more.tests,more.otherwise⟩
    return ⟨l,[],← branch c l 32 ⟨[],none,[]⟩ e⟩

def extract (c : Ctx) : Option (Plan × Option Block) := do
  let l ← column c.frame
  guard (c.frame.requests.isEmpty && c.frame.methods.countP
    (·.name.text == c.frame.next.name.text) == 1)
  let .mk [] (.mk k _) s := c.frame.next.body | none
  if let .if_ .. := k then
    return (← testsOf c l 33 (.mk k s),none)
  let .match_ x arms := k | none
  let .mk (.field (.mk .selfValue _) f) _ := x | none
  guard (f.text == l.field)
  let tree ← casesOf c l x [] arms
  return (⟨l,tree.tests,tree.otherwise⟩,some (.mk [] tree.body s))

-- The V2 adapter still verifies the exact graph equation. The engine
-- proves the selected plan against the execution context via Bridge.
def read (g : Graph) (m : String) : Option Input := do
  let (c,_) := (← F0.loaded g m).val
  let (plan,body) ← extract c
  return ⟨body.elim g (replaceNext g c),plan⟩

end TupleProof.Dispatch

namespace TupleProof

/-- Selection takes no graph or model identifier. A dispatch plan can
    require lowering before the symbolic step equation will hold. -/
inductive Extraction where
  | tuple (program : Program)
  | finiteMap (plan : FiniteMap.Plan)
  | dispatch (plan : Dispatch.Plan) (body : Option Surface.Block)

def selectContext (c : SourceSem.Ctx) (starts : List SourceSem.Val) : Option Extraction := do
  guard (!starts.isEmpty)
  if let some p := extract c starts none then return .tuple p
  if let some p := FiniteMap.plan c starts then return .finiteMap p
  let (p,b) ← Dispatch.extract c
  return .dispatch p b

end TupleProof
