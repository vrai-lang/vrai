import SymRefine
import Lean.Elab.Command

/-!
# Values from a proof term, by the kernel

The audit needs the certificates that a proof is made of. Compiled code could give other values than the ones that the
kernel has checked: a replacement by an attribute, an extern function or a csimp theorem changes the code and not the
term. So nothing is compiled or run here. The kernel brings a term to its constructor, and the arguments follow in the
same way. Only constructors of the types that are named below are read, so all that comes out is data.
-/

namespace F0.V11.Sym.Term
open Lean

abbrev Read := ReaderT Environment (Except String)

/-- The constructor that a term is, and all of its arguments. A number is a literal. -/
def whole (e : Lean.Expr) : Read Lean.Expr := fun env => do
  let e := e.consumeMData
  let done : Bool := match e, e.getAppFn with
    | .lit _, _ => true
    | _, .const n _ => (env.find? n).any (· matches .ctorInfo _)
    | _, _ => false
  if done then return e
  match Kernel.whnf env {} e with
  | .ok e => return e.consumeMData
  | .error _ => throw "the kernel cannot reduce a certificate"

def made (e : Lean.Expr) : Read (Name × Array Lean.Expr) := do
  let e ← whole e
  let .const n _ := e.getAppFn | throw "a certificate is no constructor"
  let some (.ctorInfo c) := (← readThe Environment).find? n | throw s!"a certificate ends in {n}"
  let args := e.getAppArgs
  unless args.size == c.numParams + c.numFields do throw s!"{n} does not have all of its arguments"
  return (n, args.extract c.numParams args.size)

partial def nat (e : Lean.Expr) : Read Nat := do
  if let .lit (.natVal n) ← whole e then return n
  match ← made e with
  | (``Nat.zero, _) => return 0
  | (``Nat.succ, #[a]) => return (← nat a) + 1
  | _ => throw "no number"

def int (e : Lean.Expr) : Read Int := do
  match ← made e with
  | (``Int.ofNat, #[a]) => return .ofNat (← nat a)
  | (``Int.negSucc, #[a]) => return .negSucc (← nat a)
  | _ => throw "no integer"

def bool (e : Lean.Expr) : Read Bool := do
  match ← made e with
  | (``Bool.true, _) => return true
  | (``Bool.false, _) => return false
  | _ => throw "no Boolean"

/-- Names only serve messages, so what is no literal may have any. -/
def text (e : Lean.Expr) : Read String := do
  match ← whole e with
  | .lit (.strVal s) => return s
  | _ => return "?"

def unit (_ : Lean.Expr) : Read Unit := pure ()

partial def list {α} (one : Lean.Expr → Read α) (e : Lean.Expr) : Read (List α) := go e #[]
where
  go (e : Lean.Expr) (out : Array α) : Read (List α) := do
    match ← made e with
    | (``List.nil, _) => return out.toList
    | (``List.cons, #[a, as]) => go as (out.push (← one a))
    | _ => throw "no list"

def option {α} (one : Lean.Expr → Read α) (e : Lean.Expr) : Read (Option α) := do
  match ← made e with
  | (``Option.none, _) => return none
  | (``Option.some, #[a]) => return some (← one a)
  | _ => throw "no option"

def pair {α β} (one : Lean.Expr → Read α) (two : Lean.Expr → Read β) (e : Lean.Expr) : Read (α × β) := do
  match ← made e with
  | (``Prod.mk, #[a, b]) => return (← one a, ← two b)
  | _ => throw "no pair"

/-! ## The types of a certificate -/

section
open Elab Command Meta

private def readerName (n : Name) : String := "read_" ++ "_".intercalate (n.components.map toString)

/-- The reader of a type, as text. A type variable has its own reader. -/
private partial def readerOf (vars : Array FVarId) (t : Lean.Expr) : MetaM String := do
  let t ← whnfR t
  if let .fvar x := t then
    let some i := vars.idxOf? x | throwError "an unknown variable"
    return s!"r{i}"
  let .const n _ := t.getAppFn | throwError "no reader for {t}"
  let args ← t.getAppArgs.mapM (readerOf vars)
  let base := match n with
    | ``Nat => "nat" | ``Int => "int" | ``Bool => "bool" | ``String => "text" | ``Unit => "unit"
    | ``PUnit => "unit" | ``List => "list" | ``Option => "option" | ``Prod => "pair" | n => readerName n
  return if args.isEmpty then base else s!"({base} {" ".intercalate args.toList})"

/-- Readers of these types, one line for each constructor. A type that is left out is an error here. -/
elab "readers " names:ident+ : command => do
  let mut defs := #[]
  for name in names do
    let n ← liftCoreM <| realizeGlobalConstNoOverload name
    let info ← getConstInfoInduct n
    let text ← liftTermElabM <| forallTelescope info.type fun params _ => do
      let vars := params.map (·.fvarId!)
      let rows ← info.ctors.mapM fun c => do
        let ci ← getConstInfoCtor c
        let type ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => .zero)) params
        forallTelescope type fun fields _ => do
          let reads ← fields.zipIdx.mapM fun (x, i) => return s!"(← {← readerOf vars (← inferType x)} a{i})"
          let bound := ", ".intercalate ((List.range fields.size).map (s!"a{·}"))
          return s!"  | (``{c}, #[{bound}]) => return @{c} {" ".intercalate (params.toList.map fun _ => "_")} {" ".intercalate reads.toList}"
      let types := " ".intercalate ((List.range params.size).map fun i => "{t" ++ s!"{i} : Type}")
      let given := " ".intercalate ((List.range params.size).map fun i => s!"(r{i} : Lean.Expr → Read t{i})")
      let result := " ".intercalate (toString n :: (List.range params.size).map (s!"t{·}"))
      return s!"partial def {readerName n} {types} {given} (e : Lean.Expr) : Read ({result}) := do\n  match ← made e with\n" ++
        "\n".intercalate rows ++ s!"\n  | (n, _) => throw s!\"\{n} is no constructor of {n}\""
    defs := defs.push text
  let whole := "mutual\n" ++ "\n".intercalate defs.toList ++ "\nend"
  match Parser.runParserCategory (← getEnv) `command whole with
  | .ok stx => elabCommand stx
  | .error e => throwError "{e}\n{whole}"

end

readers V Bit Sv Atom Dom Cube Ieee.Width Ieee.Op Pat Arith Rel Op Ty Core Act Prog Table Hint Move Case Total Why Land Pick Live Own Cert Frame
  StepCert Keep EdgeCert Two Image Seen Opened How Moved MapCert Occurrence Refined Constraint Filter FilterKind
  StepProperty Listing Program Context Judged F0.Canonical.Coverage

end F0.V11.Sym.Term
