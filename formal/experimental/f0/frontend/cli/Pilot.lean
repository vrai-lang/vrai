import SourceAdapters
import CanonicalInduction
import BoundData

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

theorem finite {g m coverage w}
    (ok : BoundFinite.verify g m coverage w) :
    result g m coverage (outcome w) := by
  have h := BoundFinite.canonical ok
  unfold outcome
  split at h <;> simp_all only [result]

def readModel : IO String := IO.FS.readFile "model"

elab "modelName%" : term => return Lean.toExpr (← readModel)

def select : IO Context := do
  let g ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "graph.json") >>= Surface.decodeGraph)
  let .ok c := read g (← readModel) | throw (IO.userError "unsupported")
  return c

theorem scope_exact (xs) : (scope xs).omitted = xs := by
  cases xs <;> rfl

def packet (c : Context) (w : Option Finite.Witness) : Lean.Json :=
  Lean.Json.mkObj [("model", .str c.model), ("scope", report c),
    ("strategy",.str (strategy c)), ("witness", Lean.toJson w)]

elab "proposal%" : term => do
  let data ← IO.FS.readFile "candidate.json"
  match Lean.Json.parse data >>= Lean.fromJson? (α := Option Finite.Witness) with
  | .ok w => return Lean.toExpr w
  | .error why => throwError "{why}"

open Lean.Elab.Tactic in
elab "proveSelected " c:ident b:ident w:ident : tactic => do
  let kind := strategy (← select)
  match kind with
  | "tuple" => evalTactic (← `(tactic| (apply TupleProof.liftCanonical $b; canonical_tuple $c)))
  | "map" => evalTactic (← `(tactic| (apply TupleProof.liftCanonical $b; canonical_map $c)))
  | "dispatch" => evalTactic (← `(tactic| (apply TupleProof.liftCanonical $b; canonical_dispatch $c)))
  | _ => evalTactic (← `(tactic| exact finite (w := ($w).get (by decide +kernel)) (by decide +kernel)))

end Pilot
