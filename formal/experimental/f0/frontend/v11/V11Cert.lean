import V11Quote
import V11ConstrainCert
import V11Agree

/-!
# Certificate files and proof term elaborators

A certificate is a JSON file written by the untrusted search. States are read back as literals.
`kernel_rfl%` hands `Eq.refl` to the kernel with no elaborator check in front of it.
-/

namespace F0.V11
open Lean Elab Term

partial def V.toJson : V → Json
  | .bool b => .bool b
  | .int z => .num z
  | .con i vs => .mkObj [("k", .num i), ("a", .arr (vs.map V.toJson).toArray)]
  | .list vs => .arr (vs.map V.toJson).toArray

partial def V.ofJson : Json → Except String V
  | .bool b => .ok (.bool b)
  | .num ⟨z, 0⟩ => .ok (.int z)
  | .arr vs => do pure (.list (← vs.toList.mapM V.ofJson))
  | j@(.obj _) => do
    let i ← j.getObjValAs? Nat "k"
    let .arr vs ← j.getObjVal? "a" | throw "arguments"
    pure (.con i (← vs.toList.mapM V.ofJson))
  | _ => .error "value"

partial def build : List V → Tree
  | [] => .leaf
  | vs =>
    let n := vs.length / 2
    match vs.drop n with
    | v :: rest => .node (build (vs.take n)) v (build rest)
    | [] => .leaf

/-- What the search claims: the closed set in order, or a trace, last state first. -/
structure Certificate where
  model : String
  failure : Option SourceSem.Failure
  states : List V

def failureJson : SourceSem.Failure → Json
  | .stepFault => .arr #["step"]
  | .predicateFault i => .arr #["fault", .num i]
  | .predicateFalse i => .arr #["false", .num i]
  | .deadlock => .arr #["deadlock"]

def failureOf : Json → Except String (Option SourceSem.Failure)
  | .null => .ok none
  | .arr #[.str "step"] => .ok (some .stepFault)
  | .arr #[.str "fault", .num ⟨i, 0⟩] => .ok (some (.predicateFault i.toNat))
  | .arr #[.str "false", .num ⟨i, 0⟩] => .ok (some (.predicateFalse i.toNat))
  | .arr #[.str "deadlock"] => .ok (some .deadlock)
  | _ => .error "failure"

/-- The name of the evaluator and policy a certificate was made for. -/
def policy : String := "canonical-v11/1"

def Certificate.toJson (c : Certificate) : Json := .mkObj [
  ("policy", policy), ("model", c.model),
  ("failure", (c.failure.map failureJson).getD .null),
  ("states", .arr (c.states.map V.toJson).toArray)]

def Certificate.ofJson (j : Json) : Except String Certificate := do
  let p ← j.getObjValAs? String "policy"
  unless p == policy do throw s!"certificate policy {p}, expected {policy}"
  let .arr vs ← j.getObjVal? "states" | throw "states"
  pure ⟨← j.getObjValAs? String "model", ← failureOf (← j.getObjVal? "failure"),
    ← vs.toList.mapM V.ofJson⟩

def certificate (path : String) : IO Certificate := do
  match Json.parse (← IO.FS.readFile path) >>= Certificate.ofJson with
  | .ok c => pure c
  | .error e => throw (.userError s!"{path}: {e}")

def graphFile (path : String) : IO Surface.Graph := do
  match Json.parse (← IO.FS.readFile path) >>= Surface.decodeGraph with
  | .ok g => pure g
  | .error e => throw (.userError s!"{path}: {e}")

def contextFile (path model : String) : TermElabM Context := do
  match readC (← graphFile path) model with
  | .ok c => pure c
  | .error (.admission e) => throwError "admission: {e}"
  | .error (.gap (.construct r s)) => throwError "gap: {r} at {s.lo}"
  | .error (.gap (.frame w)) => throwError "gap: {w}"
  | .error (.gap (.name x)) => throwError "gap: unknown name {x}"
  | .error (.gap .fuel) => throwError "gap: fuel"
  | .error (.stop _) => throwError "the model does not start"

/-! v1.0 states, for agreement proofs. The key beside each state is computed, not read. -/

deriving instance ToExpr for SourceSem.Val, SourceSem.Vals
open SourceSem (Val Vals) in
partial def valJson : Val → Json
  | .bool b => .arr #["b", .bool b]
  | .int z => .arr #["i", .num z]
  | .atom d i => .arr #["a", d, .num i]
  | .ctor t i vs => .arr #["c", t, .num i, all vs]
  | .set vs => .arr #["s", all vs]
  | .map ks vs => .arr #["m", all ks, all vs]
  | .seq vs => .arr #["q", all vs]
  | .record t ns vs => .arr #["r", t, Lean.toJson ns, all vs]
where
  all (vs : Vals) : Json := .arr (vs.toList.map valJson).toArray

open SourceSem (Val Vals) in
partial def valOf (j : Json) : Except String Val := do
  let all := fun (j : Json) => do
    let .arr vs := j | throw "v1.0 values"
    pure (Vals.ofList (← vs.toList.mapM valOf))
  match j with
  | .arr #["b", .bool b] => pure (.bool b)
  | .arr #["i", .num ⟨z, 0⟩] => pure (.int z)
  | .arr #["a", .str d, i] => pure (.atom d (← fromJson? i))
  | .arr #["c", .str t, i, vs] => pure (.ctor t (← fromJson? i) (← all vs))
  | .arr #["s", vs] => pure (.set (← all vs))
  | .arr #["m", ks, vs] => pure (.map (← all ks) (← all vs))
  | .arr #["q", vs] => pure (.seq (← all vs))
  | .arr #["r", .str t, ns, vs] => pure (.record t (← fromJson? ns) (← all vs))
  | _ => throw "v1.0 value"

partial def Old.quote : Old → Expr
  | .leaf => mkConst ``Old.leaf
  | .node l v k r => mkApp4 (mkConst ``Old.node) l.quote (toExpr v) k.quote r.quote

instance : ToExpr Old := ⟨Old.quote, mkConst ``Old⟩

partial def buildOld : List SourceSem.Val → Old
  | [] => .leaf
  | vs =>
    let n := vs.length / 2
    match vs.drop n with
    | v :: rest => .node (buildOld (vs.take n)) v (embed v) (buildOld rest)
    | [] => .leaf

def oldStates (path : String) : IO (List SourceSem.Val) := do
  match Json.parse (← IO.FS.readFile path) >>= Json.getArr? >>= (·.toList.mapM valOf) with
  | .ok vs => pure vs
  | .error e => throw (.userError s!"{path}: {e}")

elab "old% " path:str : term => do return toExpr (buildOld (← oldStates path.getString))

/-- The subtree at a path of turns, `0` for left. Proof files name subtrees this way. -/
def Tree.sub : Tree → List Nat → Tree
  | t, [] => t
  | .node l _ r, i :: is => (if i == 0 then l else r).sub is
  | .leaf, _ => .leaf

def Old.sub : Old → List Nat → Old
  | t, [] => t
  | .node l _ _ r, i :: is => (if i == 0 then l else r).sub is
  | .leaf, _ => .leaf

private def turns (s : TSyntax `str) : List Nat := s.getString.toList.map fun c => if c == '0' then 0 else 1

elab "subtree% " path:str at_:str : term => do
  return toExpr ((build (← certificate path.getString).states).sub (turns at_))

elab "treeroot% " path:str at_:str : term => do
  let .node _ v _ := (build (← certificate path.getString).states).sub (turns at_) | throwError "leaf"
  return toExpr v

elab "oldsub% " path:str at_:str : term => do
  return toExpr ((buildOld (← oldStates path.getString)).sub (turns at_))

elab "oldroot% " path:str at_:str : term => do
  let .node _ v _ _ := (buildOld (← oldStates path.getString)).sub (turns at_) | throwError "leaf"
  return toExpr v

elab "oldkey% " path:str at_:str : term => do
  let .node _ _ k _ := (buildOld (← oldStates path.getString)).sub (turns at_) | throwError "leaf"
  return toExpr k

elab "program% " path:str model:str : term => do
  return toExpr (← contextFile path.getString model.getString).base

/-- Every constraint of the model, of either kind, in source order. -/
elab "filters% " path:str model:str : term => do
  return toExpr (← contextFile path.getString model.getString).constraints

elab "tree% " path:str : term => do return toExpr (build (← certificate path.getString).states)

elab "trace% " path:str : term => do return toExpr (← certificate path.getString).states

elab "failure% " path:str : term => do
  let some f := (← certificate path.getString).failure | throwError "no failure"
  return toExpr f

/-- `Eq.refl` at the expected type. The kernel alone decides whether it holds. -/
elab "kernel_rfl%" : term <= t => do
  let t ← instantiateMVars t
  let some (a, l, _) := t.eq? | throwError "not an equation"
  return mkApp2 (mkConst ``id [0]) t (mkApp2 (mkConst ``Eq.refl [← Meta.getLevel a]) a l)

end F0.V11
