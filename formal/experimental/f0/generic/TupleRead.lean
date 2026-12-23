import TupleIR

namespace TupleProof
open Surface SourceSem

private def column (l : Layout) : Expr → Option Nat
  | .mk (.field (.mk .selfValue _) f) _ => do
    let i ← l.names.idxOf? f.text
    match ← l.kinds[i]? with
    | .atom .. => none
    | _ => some i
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
  | .mk (.binary .sub a d) _ =>
    if let some i := column l a then return .shift i (-(← integer c d env))
    return .reflect (← integer c a env) (← column l d)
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

def domainMembers (fr : Frame) (name : String) : Option (List String) := do
  let [(_,labels)] := fr.domains.filter (·.1 == name) | none
  guard (!labels.isEmpty && labels.length ≤ 32 && labels.eraseDups == labels)
  return labels

private def update (l : Layout) (c : Ctx) (ss : List Stmt) (tail : Expr)
    (bound : Option (String × String × Nat) := none) : Option Update := do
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
    let i ← l.names.idxOf? k.text
    match ← l.kinds[i]? with
    | .atom d labels =>
      let some (binder,domain,index) := bound | none
      let name ← match v with
        | none => some k.text
        | some (.mk (.path ⟨[x],_⟩) _) => some x.text
        | _ => none
      guard (name == binder && d == domain && index < labels.length)
      pure (k.text, Write.atom d index)
    | _ => pure (k.text, ← write l c env (← v))
  let names := fields.map Prod.fst
  guard (names.eraseDups.length == names.length && (spread || names.length == l.names.length))
  let columns := l.names.zipIdx.map fun (name,i) => (fields.lookup name).getD (.copy i)
  return ⟨fields,columns,spread,site⟩

private def plain (l : Layout) (c : Ctx) (e : Expr) : Option Update := do
  let .mk ss tail _ ← block c e
  update l c ss tail

-- Expand the binder domain once in canonical ordinal order. The open step
-- equation checks the entire batch before deduplication, including its order.
private def batch (l : Layout) (c : Ctx) (ss : List Stmt) (tail : Expr) : Option Batch := do
  match ss,tail with
  | [], .mk (.any [.mk pat (.type t) _] (.block (.mk [] body _))) _ =>
    let binder ← patternName pat
    let d ← typeName? t
    let labels ← domainMembers c.frame d
    let us ← (List.range labels.length).mapM fun i =>
      update l c [] body (some (binder,d,i))
    return .many us
  | _, _ => return .one (← update l c ss tail)

def rule (l : Layout) (c : Ctx) (e : Expr) : Option Rule := do
  let .mk ss tail _ ← block c e
  match ss,tail with
  | .require g _ :: rest,_ => return ⟨← condition l c g,← batch l c rest tail,.many []⟩
  | [],.mk (.if_ g (.mk [] t _) (some (.mk (.block (.mk [] f _)) _))) _ =>
    return ⟨← condition l c g,.one (← plain l c t),.one (← plain l c f)⟩
  | _,_ => return ⟨.always,← batch l c ss tail,.many []⟩

-- Bound the proof input after source loading and deduplication. Never truncate it.
def maxStarts : Nat := 32

def schema (fr : Frame) : Option Layout := do
  let names := fr.state.fields.map (·.name.text)
  guard (!names.isEmpty && names.eraseDups == names)
  let kinds ← fr.state.fields.mapM fun f => do
    match f.ty with
    | .mk (.range lo hi inc) _ =>
      let .ok (a,b) := boundOf lo hi inc | none
      return Kind.range a b
    | t =>
      let name ← typeName? t
      if name == "Int" then return Kind.int
      return Kind.atom name (← domainMembers fr name)
  return ⟨fr.state.name.text,names,kinds⟩

def encodeStarts (l : Layout) (starts : List Val) : Option (List Row) := do
  guard (!starts.isEmpty && starts.length ≤ maxStarts)
  starts.mapM fun v => do
    let .record owner names vs := v | none
    guard (owner == l.owner && names == l.names && vs.toList.length == l.kinds.length)
    (l.kinds.zip vs.toList).mapM fun (k,x) => k.encode x

def generatedSlots (l : Layout) : List Test :=
  if l.kinds.any (fun | .range .. => true | _ => false) then [.generated l.kinds] else []

def requests (l : Layout) (c : Ctx) : Option (List Test) :=
  c.frame.requests.mapM fun (_,fn) => do
    let .mk [] e _ := fn.body | none
    test l c 32 e

def extract (c : Ctx) (starts : List Val) (candidate : Option (List Test)) :
    Option Program := do
  let fr := c.frame
  let l ← schema fr
  let rows ← encodeStarts l starts
  let generated := generatedSlots l
  let slots := generated ++ (← requests l c)
  let .mk [] e _ := fr.next.body | none
  let actions ← match e with
    | .mk (.any [] (.arms arms)) _ => (arms.mapM (rule l c)).map Actions.any
    | _ => (rule l c e).map Actions.one
  return ⟨l,rows,actions,fr.deadlock.enabled,slots,candidate.getD slots⟩

def read (g : Graph) (m : String) (candidate : Option (List Test) := none) : Option Program := do
  let p ← F0.loaded g m
  extract p.val.1 p.val.2 candidate

end TupleProof
