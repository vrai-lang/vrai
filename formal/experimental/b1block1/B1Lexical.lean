import B1Inventory
import B0Source

/- Scope only. Record each lexical use at its token and binder span.
   Separate namespaces prevent a field label from hiding a lexical name. -/
namespace B1.Lex
open Surface
open F0029.B0 (identifier namedType)

inductive Kind where
  | flag | int | record
  deriving DecidableEq, Repr

structure Binder where
  name : String
  declared : Span
  kind : Kind
  deriving DecidableEq, Repr

inductive Space where
  | lexical | field | helper
  deriving DecidableEq, Repr

structure Use where
  space : Space
  token : Span
  target : Binder
  deriving DecidableEq, Repr

structure Value where
  kind : Kind
  uses : List Use := []
  deriving DecidableEq, Repr

abbrev Names := List Binder
abbrev Signatures := List (Binder × List Kind)

structure Env where
  record : String
  fields : Names
  helpers : Signatures
  vars : Names
  receiver : Bool

def fits (x : Int) := decide (-9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807)

def number : Expr → Option Int
  | .mk (.int x) _ => if fits x then some x else none
  | .mk (.unary .neg (.mk (.int x) _)) _ => if fits x && fits (-x) then some (-x) else none
  | _ => none

def scalar (t : TypeExpr) : Option Kind :=
  if namedType "Int" t then some .int else if namedType "Bool" t then some .flag else none

def column : TypeExpr → Option Kind
  | .mk (.range l u true) _ => do
    let a ← number l
    let b ← number u
    guard (a ≤ b)
    return .int
  | t => scalar t

def distinct (xs : List String) := xs.all identifier && xs.eraseDups.length == xs.length

def allowed (s : String) := identifier s && !["Some","None"].contains s

def lookup (xs : Names) (name : String) := xs.find? (·.name == name)

def extend (xs : Names) (x : Binder) : Option Names :=
  if allowed x.name && x.kind != .record && (lookup xs x.name).all (·.kind == x.kind)
  then some (x :: xs) else none

theorem extend_sound {xs x ys} (h : extend xs x = some ys) :
    lookup ys x.name = some x ∧
    (∀ y, x.name ≠ y → lookup ys y = lookup xs y) ∧
    (∀ b, lookup xs x.name = some b → b.kind = x.kind) := by
  unfold extend at h
  split at h
  case isFalse => contradiction
  next ok =>
    have same := (Bool.and_eq_true_iff.mp ok).2
    cases Option.some.inj h
    refine ⟨by simp [lookup],fun y ne => by simp [lookup,ne],?_⟩
    intro b hit
    simpa [hit] using same

def read (space : Space) (xs : Names) (id : Ident) : Option Value := do
  let b ← lookup xs id.text
  return ⟨b.kind,[⟨space,id.span,b⟩]⟩

def binary (op : BinaryOp) (a b : Kind) : Option Kind :=
  if a != b || a == .record then none else
  match op with
  | .eq | .ne => some .flag
  | .lt | .gt | .le | .ge => if a == .int then some .flag else none
  | .add | .sub | .mul | .div | .rem => if a == .int then some .int else none
  | _ => none

abbrev Visit := Env → Bool → Expr → Option Value

-- The initializer sees the old environment. Only the statement suffix
-- sees the new binder. Requirements are action-only.
def block (visit : Visit) (env : Env) (act : Bool) (body : Block) : Option Value := do
  let .mk ss tail _ := body
  let mut localEnv := env
  let mut uses := []
  for stmt in ss do
    match stmt with
    | .let_ (.mk (.path ⟨[x],_⟩) _) none rhs _ =>
      let v ← visit localEnv false rhs
      let vars ← extend localEnv.vars ⟨x.text,x.span,v.kind⟩
      localEnv := {localEnv with vars}
      uses := uses ++ v.uses
    | .require e _ =>
      guard act
      let v ← visit localEnv false e
      guard (v.kind == .flag)
      uses := uses ++ v.uses
    | _ => return ← none
  let v ← visit localEnv act tail
  return ⟨v.kind,uses ++ v.uses⟩

def writes (visit : Visit) (env : Env) (init : Bool) (e : Expr) : Option Value := do
  let .mk (.struct ⟨[name],_⟩ [] fs base) _ := e | none
  guard (name.text == env.record || name.text == "Self")
  let keys := fs.map (·.1.text)
  guard (keys.eraseDups.length == keys.length)
  match base with
  | some (.mk .selfValue _) => guard (!init && env.receiver)
  | none => guard (keys.length == env.fields.length)
  | _ => return ← none
  let groups ← fs.mapM fun (id,rhs) => do
    let f ← lookup env.fields id.text
    let v ← match rhs with
      | none => do guard (!init); read .lexical env.vars id
      | some r => do
        guard (!init || (r matches .mk (.bool _) _) || (number r).isSome)
        visit env false r
    guard (v.kind == f.kind)
    return Use.mk .field id.span f :: v.uses
  return ⟨.record,groups.flatten⟩

def resolve : Nat → Visit
  | 0, _, _, _ => none
  | n+1, env, act, e => do
    let visit := resolve n
    let pureE := visit env false
    match act,e with
    | _, .mk (.block body) _ => block visit env act body
    | true, .mk (.any [] (.arms xs)) _ => do
      guard (!xs.isEmpty)
      let vs ← xs.mapM (visit env true)
      return ⟨.record,vs.flatMap Value.uses⟩
    | true, _ => writes visit env false e
    | false, .mk (.bool _) _ => some ⟨.flag,[]⟩
    | false, .mk (.path ⟨[id],_⟩) _ => read .lexical env.vars id
    | false, .mk (.field (.mk .selfValue _) id) _ => do
      guard env.receiver
      read .field env.fields id
    | false, .mk (.unary .not a) _ => do
      let v ← pureE a
      guard (v.kind == .flag)
      return v
    | false, .mk (.binary op a b) _ => do
      let l ← pureE a
      let r ← pureE b
      return ⟨← binary op l.kind r.kind,l.uses ++ r.uses⟩
    | false, .mk (.if_ e t (some f)) _ => do
      let c ← pureE e
      guard (c.kind == .flag)
      let a ← block visit env false t
      let b ← pureE f
      guard (a.kind == b.kind)
      return ⟨a.kind,c.uses ++ a.uses ++ b.uses⟩
    | false, .mk (.call (.mk (.path ⟨[id],_⟩) _) args) _ => do
      let (fn,params) ← env.helpers.find? (·.1.name == id.text)
      let vs ← args.mapM fun | .mk none a => pureE a | _ => none
      guard (vs.map Value.kind == params)
      return ⟨fn.kind,⟨.helper,id.span,fn⟩ :: vs.flatMap Value.uses⟩
    | false, _ => do
      guard (number e).isSome
      return ⟨.int,[]⟩

end B1.Lex
