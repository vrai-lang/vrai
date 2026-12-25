import Projection
import SemQuote

namespace Frontend.Controls
open Surface
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

elab "control_graph%" : term => do SourceSem.quoteGraph (← IO.FS.readFile "stock.json")
private def original : Graph := control_graph%
private def mark : Span := ⟨42,43⟩
private def ident (s : String) : Ident := ⟨s,mark⟩
private def path (ns : List String) : Expr := .mk (.path ⟨ns.map ident,mark⟩) mark
private def ref (s : String) := path ["State",s]
private def seq (xs : List Expr) : Expr := .mk (.seq xs) mark
private def ann (n : String) (e : Expr) := ModelEntry.set (ident n) e mark
private def ind (xs : List Expr) := ann "inductive" (seq xs)
private def expectInv (s : String) := ann "expect"
  (.mk (.call (path ["invariant"]) [.mk none (ref s)]) mark)
private def pred := ref "conservation"

private def change (extra : List ModelEntry) : Graph :=
  { original with files := original.files.map fun u =>
    { u with ast := {items := u.ast.items.map fun
      | .model x => .model (if x.name.text == "conserved" then
          { x with entries := x.entries.filter (!excluded ·) ++ extra } else x)
      | i => i} } }

private def refusal (extra : List ModelEntry) (why : String) : Bool :=
  match project (change extra) "conserved" with
  | .error e => e == why
  | _ => false

private def invalid (k : String) (e : ModelEntry) :=
  refusal [e] ("invalid or unsupported: " ++ k)

theorem negatives :
    refusal [ind [pred],ind [pred]] "duplicate setting" ∧
    refusal [expectInv "conservation",expectInv "conservation"] "duplicate setting" ∧
    invalid "inductive" (ann "inductive" pred) ∧
    invalid "inductive" (ind []) ∧
    invalid "inductive" (ind [pred,pred]) ∧
    invalid "inductive" (ind [path ["Other","conservation"]]) ∧
    invalid "inductive" (ind [ref "missing"]) ∧
    invalid "inductive" (ind [ref "next"]) ∧
    invalid "expect" (ann "expect" pred) ∧
    invalid "expect" (expectInv "missing") ∧
    invalid "expect" (expectInv "nonnegative") ∧
    invalid "properties" (ann "properties" (seq [pred])) ∧
    invalid "step_properties" (ann "step_properties" (seq [pred])) ∧
    invalid "fairness" (ann "fairness" (seq [pred])) ∧
    invalid "symmetry" (ann "symmetry" (seq [path ["Missing"]])) ∧
    refusal [ind [pred],ann "constraints" (seq [pred])] "restricted: constraints" ∧
    refusal [ann "step_constraints" (seq [pred])] "restricted: step_constraints" ∧
    refusal [ann "terminal" pred] "restricted: terminal" ∧
    refusal [ann "hidden" pred] "unknown: hidden" := by decide +kernel

theorem unchanged : candidate (change []) "conserved" = change [] ∧
    (project (change []) "conserved").toOption.isSome := by
  exact ⟨rfl,by decide +kernel⟩

theorem annotated : candidate (change [expectInv "conservation"]) "conserved" = change [] ∧
    (project (change [expectInv "conservation"]) "conserved").toOption.isSome := by
  exact ⟨rfl,by decide +kernel⟩

end Frontend.Controls
