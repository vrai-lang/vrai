import SourceAdapters
import TupleCanonical
import BoundSearch

namespace Pilot
open F0.Canonical Frontend SourceDraft

def scope (xs : List Setting) : Scope :=
  match xs with
  | [] => .Full
  | x :: xs => .Projected x xs

def report (c : Context) : Lean.Json :=
  let requests := c.plan.pending.map fun r =>
    (r.position, r.request.spec.segments.map (·.text), r.request.map.segments.map (·.text))
  Lean.Json.mkObj [("omitted",Lean.toJson (omitted c.plan)), ("pending",Lean.toJson requests)]

def strategy (c : Context) : String :=
  match TupleProof.selectContext c.ctx c.starts with
  | some (.tuple _) => "tuple"
  | some (.finiteMap _) => "map"
  | some (.dispatch _ none) => "dispatch"
  | _ => "finite"

def verdict : Option Finite.Witness → Outcome
  | none => .safe
  | some w => outcome w

theorem finite {g m coverage w} (tag : w.policy = BoundFinite.policy)
    (ok : BoundFinite.verify g m coverage w) :
    result g m coverage (outcome w) := by
  have h := BoundFinite.canonical tag ok
  unfold outcome
  split at h <;> simp_all only [result]

def readModel : IO String := IO.FS.readFile "model"

elab "modelName%" : term => return Lean.toExpr (← readModel)

def select : IO Context := do
  let .ok c := read (← Finite.input) (← readModel) | throw (IO.userError "unsupported")
  return c

theorem scope_exact (xs) : (scope xs).omitted = xs := by
  cases xs <;> rfl

theorem excluded {c : Context} (h : scope (omitted c.plan) = .Full) :
    c.plan.view.metadata.excluded.length = 0 ∧
    ((c.plan.pending.map fun r => ("refines",r.position)).eraseDups).length = 0 := by
  have eq := congrArg List.length ((scope_exact _).symm.trans ((full_iff _).mpr h))
  simpa [omitted] using eq

def packet (c : Context) (w : Option Finite.Witness) : Lean.Json :=
  Lean.Json.mkObj [("model", .str c.model), ("scope", report c),
    ("strategy",.str (strategy c)), ("witness", Lean.toJson w)]

elab "proposal%" : term => do
  let g ← Finite.input
  let m ← readModel
  let .ok c := read g m | do
    IO.FS.writeFile "refusal" "unsupported source"
    throwError "canonical refusal"
  IO.FS.writeFile "scope.json" (report c).compress
  if !(omitted c.plan).isEmpty && (← IO.FS.readFile "consent") != "yes" then
    IO.FS.writeFile "refusal" "projection consent required"
    throwError "projection consent required"
  if BoundFinite.boundedKeys c then
    IO.FS.writeFile "refusal" "unsupported bounded table key"
    throwError "TableResult is outside the canonical claim"
  let mut w : Option Finite.Witness := none
  if strategy c == "finite" then
    let some fuel := (← IO.FS.readFile "limit").toNat? | throwError "missing budget"
    match BoundFinite.propose g m fuel with
    | .error msg =>
      IO.FS.writeFile "refusal" msg
      throwError "no finite candidate"
    | .ok candidate => w := some candidate
  IO.FS.writeFile "packet.json" (packet c w).compress
  return Lean.toExpr w

open Lean.Elab.Tactic in
elab "proveSelected " c:ident b:ident w:ident : tactic => do
  let kind := strategy (← select)
  match kind with
  | "tuple" => evalTactic (← `(tactic| (apply TupleProof.onCanonical $b; canonical_tuple $c)))
  | "map" => evalTactic (← `(tactic| (apply TupleProof.onCanonical $b; canonical_map $c)))
  | "dispatch" => evalTactic (← `(tactic| (apply TupleProof.onCanonical $b; canonical_dispatch $c)))
  | _ => evalTactic (← `(tactic| exact finite (w := ($w).get (by decide +kernel)) rfl (by decide +kernel)))

end Pilot
