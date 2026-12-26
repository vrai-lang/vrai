import V11RefineFast
import V11TemporalQuote
import V11TemporalSplit

/-!
# Temporal properties beside the closures of this lane

`V11TemporalCert` shows that a property holds from a search tree that has every reachable state. Here the same
follows from a table that is checked by slot, so one closure serves the states, the steps, the refinements and
each property. The checks of `V11TemporalSplit` go along the slices of that table, by the commands below.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)

/-- A table checked by slot has every reachable state. -/
theorem Fast.reached {p : Program} {all ns} (starts : Fast.hits all p.starts ns = true)
    (body : Fast.Covered p all all) : ∀ v, Reached p v → all.Mem v := by
  intro v h
  induction h with
  | start h => exact Fast.mem_hits starts _ h
  | step _ e ih =>
    obtain ⟨ws, l, k⟩ := body _ ih
    simp only [Program.edges, l, mem_dedup] at e
    exact k _ e

/-- **Safe, and one more property holds.** As `holdsT`, for any proof that `all` has every reachable state. -/
theorem holdsT_of {g : Graph} {m : String} {scope : Coverage} {c ks k all p} (bound : BoundT g m scope c)
    (older : SafeT g m scope ks) (reached : ∀ v, Reached c.base v → all.Mem v) (h : proves c k all p = true) :
    SafeT g m scope (k :: ks) := by
  obtain ⟨d, b, safe, holds⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact proves_sound reached h
  · exact holds i mem

/-! ## Slices

The commands only write terms, and the kernel checks each of them. -/

open Lean Elab Command

/-- What the checks of `V11TemporalSplit` read of a certificate: a `Proof` without its list of arcs. -/
structure EachProof where
  ways : Map Way
  nodes : Nodes
  empty : Empty
  suffix : Bool

def EachProof.ofJson (j : Json) : Except String EachProof := do
  pure { ways := ← Map.ofJson Way.ofJson (← j.getObjVal? "ways")
         nodes := ← Map.ofJson fromJson? (← j.getObjVal? "nodes")
         empty := ← Empty.ofJson (← j.getObjVal? "empty")
         suffix := ← match j.getObjVal? "suffix" with | .ok b => b.getBool? | .error _ => pure false }

/-- A definition without compiled code, which a long literal has no use for. -/
private def literal (name : String) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl { name := .mkSimple name, levelParams := [], type, value, hints := .abbrev,
                                      safety := .safe }

/-- `waytable "temporal.json" "4.0"` defines `ways_`, from what the file has for that property. -/
elab "waytable " path:str key:str : command => do
  let p ← entry path.getString key.getString "proof" EachProof.ofJson
  literal "ways_" (mkApp (mkConst ``Map) (mkConst ``Way)) (toExpr p.ways)

/-- `nodetable 0 "temporal.json" "4.0"` defines `nodes0_`, `empty0_` and `suffix0_`. -/
elab "nodetable " i:num path:str key:str : command => do
  let p ← entry path.getString key.getString "proof" EachProof.ofJson
  literal s!"nodes{i.getNat}_" (mkConst ``Nodes) (toExpr p.nodes)
  literal s!"empty{i.getNat}_" (mkConst ``Empty) (toExpr p.empty)
  literal s!"suffix{i.getNat}_" (mkConst ``Bool) (toExpr p.suffix)

/-- `eachslice w x good "01"` proves `w_01 : EachState good t_01`, and `x_` for the state that separates this slice
from the next. -/
elab "eachslice " h:ident r:ident good:ident path:str : command => do
  let good := mkConst (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo good)
  Fast.everySlice h.getId.toString r.getId.toString path.getString (mkApp2 (mkConst ``EachState) good) good
    fun parts => mkAppN (mkConst ``EachState.node) (#[good] ++ parts)

end F0.V11
