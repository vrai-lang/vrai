import TupleIR

namespace TupleProof
open Surface SourceSem

private def column (l : Layout) : Expr → Option Nat
  | .mk (.field (.mk .selfValue _) f) _ => l.names.idxOf? f.text
  | _ => none

private def integer (c : Ctx) (e : Expr) (env : Env := ⟨[],none,[]⟩) : Option Int := do
  let .ok (.int z) := eval budget c env e | none
  return z

private def test (l : Layout) (c : Ctx) : Nat → Expr → Option Test
  | 0, _ => none
  | fuel+1, .mk (.binary op a b) _ => do
    match op with
    | .and => return .both (← test l c fuel a) (← test l c fuel b)
    | .ge => return .lower (← column l a) (← integer c b)
    | .le => return .upper (← column l a) (← integer c b)
    | .ne => return .omit (← column l a) (← integer c b)
    | .eq =>
      let .mk (.binary .add x y) _ := a | none
      return .sum (← column l x) (← column l y) (← integer c b)
    | .in_ =>
      let .mk (.set zs) _ := b | none
      return .member (← column l a) (← zs.mapM fun x => integer c x)
    | _ => none
  | _,_ => none

private def condition (l : Layout) (c : Ctx) (e : Expr) : Option Guard := do
  let .mk (.binary op a b) _ := e | none
  let i ← column l a
  let rhs ← match column l b with
    | some j => some (Operand.col j)
    | none => (integer c b).map Operand.lit
  match op with
  | .eq => return .eq i rhs
  | .ne => return .ne i rhs
  | .gt => return .gt i (← integer c b)
  | _ => none

private def leaf (l : Layout) (c : Ctx) (env : Env) (e : Expr) : Option Write := do
  match e with
  | .mk (.binary .rem (.mk (.binary .add a d) _) k) _ =>
    return .wrap (← column l a) (← integer c d env) (← integer c k env)
  | .mk (.binary .add a d) _ => return .shift (← column l a) (← integer c d env)
  | .mk (.binary .sub a d) _ => return .shift (← column l a) (-(← integer c d env))
  | _ =>
    if let some i := column l e then return .copy i
    return .put (← integer c e env)

private def write (l : Layout) (c : Ctx) (env : Env) : Expr → Option Write
  | .mk (.if_ g (.mk [] a _) (some (.mk (.block (.mk [] b _)) _))) _ => do
    return .branch (← condition l c g) (← leaf l c env a) (← leaf l c env b)
  | e => leaf l c env e

-- Bounded action expansion, with source evaluation of closed local bindings.
private def block (c : Ctx) : Expr → Option Block
  | .mk (.block b) _ => some b
  | .mk (.method (.mk .selfValue _) name []) _ => do
    let f ← method? c .action name.text
    guard f.params.isEmpty
    return f.body
  | e => some (.mk [] e (exprSpan e))

private def update (l : Layout) (c : Ctx) (ss : List Stmt) (tail : Expr) : Option Update := do
  let empty : Env := ⟨[],none,[]⟩
  let env ← match ss with
    | [] => some empty
    | [.let_ pat none e _] => do
      let .ok v := eval budget c empty e | none
      pure (empty.bind (← patternName pat) v none)
    | _ => none
  let .mk (.struct _ [] fs base) site := tail | none
  let spread ← match base with
    | none => some false
    | some (.mk .selfValue _) => some true
    | _ => none
  let fields ← fs.mapM fun (k,v) => do
    guard (l.names.contains k.text)
    pure (k.text, ← write l c env (← v))
  let names := fields.map Prod.fst
  guard (names.eraseDups.length == names.length && (spread || names.length == l.names.length))
  let columns := l.names.zipIdx.map fun (name,i) => (fields.lookup name).getD (.copy i)
  return ⟨fields,columns,spread,site⟩

private def plain (l : Layout) (c : Ctx) (e : Expr) : Option Update := do
  let .mk ss tail _ ← block c e
  update l c ss tail

private def rule (l : Layout) (c : Ctx) (e : Expr) : Option Rule := do
  let .mk ss tail _ ← block c e
  match ss,tail with
  | .require g _ :: rest,_ => return ⟨← condition l c g,← update l c rest tail,none⟩
  | [],.mk (.if_ g (.mk [] t _) (some (.mk (.block (.mk [] f _)) _))) _ =>
    return ⟨← condition l c g,← plain l c t,some (← plain l c f)⟩
  | _,_ => return ⟨.always,← update l c ss tail,none⟩

-- Bound the proof input after source loading and deduplication. Never truncate it.
def maxStarts : Nat := 32

def extract (c : Ctx) (starts : List Val) (candidate : Option (List Test)) :
    Option Program := do
  let fr := c.frame
  let l : Layout := ⟨fr.state.name.text,fr.state.fields.map (·.name.text)⟩
  guard (!l.names.isEmpty && l.names.eraseDups.length == l.names.length)
  guard (!starts.isEmpty && starts.length ≤ maxStarts)
  let rows ← starts.mapM fun v => do
    let .record owner names vs := v | none
    guard (owner == l.owner && names == l.names && vs.toList.length == names.length)
    vs.toList.mapM fun | .int z => some z | _ => none
  let generated ← match fr.state.fields with
    | [f] => match f.ty with
      | .mk (.range lo hi inc) _ => do
        let .ok (a,b) := boundOf lo hi inc | none
        pure [Test.bounds 0 a b]
      | _ => do guard (typeName? f.ty == some "Int"); pure []
    | fs => do guard (fs.all fun f => typeName? f.ty == some "Int"); pure []
  let requests ← fr.requests.mapM fun (_,fn) => do
    let .mk [] e _ := fn.body | none
    test l c 32 e
  let slots := generated ++ requests
  let .mk [] e _ := fr.next.body | none
  let actions ← match e with
    | .mk (.any [] (.arms arms)) _ => (arms.mapM (rule l c)).map Actions.any
    | _ => (rule l c e).map Actions.one
  return ⟨l,rows,actions,fr.deadlock.enabled,slots,candidate.getD slots⟩

def read (g : Graph) (m : String) (candidate : Option (List Test) := none) : Option Program := do
  let p ← F0.loaded g m
  extract p.val.1 p.val.2 candidate

end TupleProof
