import FairPastQuote

/-! Experimental F0031 producer. Only data crosses into the decision.
The kernel checks both the reader equation and the certificate equation. -/

namespace FairPastEmit
open Lean F0.V11 FairPastStatementV11

inductive Proposal where
  | holds (ways : Map Way) (histories : Histories)
  | refuted (front : List V) (cut : Nat) (lasso : Loop V)

/-- Print only saturated data constructors and literals from the existing
typed quotations. The expected types supply implicit constructor parameters.
Names come from constructor declarations, never from the source text. -/
private partial def literal (env : Environment) (e : Expr) : Except String String := do
  if let .lit (.strVal s) := e then return s.quote
  if let some n := e.rawNatLit? then return toString n
  if let some z := e.int? then return "(" ++ toString z ++ ")"
  let .const name _ := e.getAppFn | throw "expected a constructor application"
  let some (.ctorInfo ctor) := env.find? name | throw s!"unsupported constant {name}"
  let args := e.getAppArgs.toList
  unless args.length == ctor.numParams + ctor.numFields do
    throw s!"unsaturated constructor {name}"
  let fields ← (args.drop ctor.numParams).mapM (literal env)
  if fields.isEmpty then return name.toString
  return "(" ++ String.intercalate " " (name.toString :: fields) ++ ")"

/-- The proposal is untrusted. In particular the producer never rewrites
a failing index, synthesizes a continuation or repairs a missing product. -/
def emit (env : Environment) (g : Surface.Graph) (model : String) (states : Tree)
    (proposal : Proposal) : Except String String := do
  let some query := readFair g model | throw "unsupported fair past query"
  let common := [
    "import FairPastCert", "",
    "namespace FairJob",
    "open F0.V11 FairPastStatementV11",
    "set_option Elab.async false",
    "set_option maxRecDepth 65536",
    "set_option maxHeartbeats 24000000", "",
    "def subject : Surface.Graph := " ++ (← literal env (toExpr g)),
    "def model : String := " ++ model.quote,
    "def query : Input := " ++ (← literal env (toExpr query)),
    "def states : Tree := " ++ (← literal env (toExpr states)),
    "theorem bound : readFair subject model = some query := Eq.refl (some query)", ""]
  let body ← match proposal with
    | .holds ways hs => do
      pure [
        "def ways : Map Way := " ++ (← literal env (toExpr ways)),
        "def histories : Histories := " ++ (← literal env (toExpr hs)),
        "def answer : Outcome := .holds",
        "theorem checked : positive query states ways histories = true := Eq.refl true",
        "theorem verified : Claim subject model query.request answer :=",
        "  positive_sound (all := states) (ways := ways) (hs := histories) bound checked"]
    | .refuted front cut lasso => do
      pure [
        "def front : List V := " ++ (← literal env (toExpr front)),
        "def cut : Nat := " ++ toString cut,
        "def lasso : Loop V := " ++ (← literal env (toExpr lasso)),
        "def answer : Outcome := .refuted front cut lasso",
        "theorem checked : negative query states front cut lasso = true := Eq.refl true",
        "theorem verified : Claim subject model query.request answer :=",
        "  negative_sound (all := states) (tr := front) (n := cut) (l := lasso) bound checked"]
  return String.intercalate "\n" (common ++ body ++ ["", "end FairJob", ""])

end FairPastEmit
