import Quantified
import SpockIR.ValueJson
import RustSearchQuotation
import Pipeline.SymEval

/-! Non-issuing replay of a differential test. Decoding and quotation are trusted.
    Read source positions before the semantic decoder erases expression spans. -/
namespace F0029.Quantified
open SpockIR
open Lean (Json)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option pp.maxSteps 120

deriving instance Lean.ToExpr for Site

abbrev Emission := Site × Val × Nat × Val
abbrev Row := Val × List Emission

structure Sample where
  src : Program
  dst : Program
  calls : List Site
  kept : List Site
  rows : List Row
  deriving Lean.ToExpr

private def pos (j : Json) : D (Nat × Nat × Nat) := do
  return (← nat (← field j "file"), ← nat (← field j "lo"), ← nat (← field j "hi"))

private def readSample (j : Json) : D Sample := do
  let [p,q,rs] ← arr j | throw "expected two IRs and rows"
  let src ← decodeProgram p
  let dst ← decodeProgram q
  let next ← at_ (← arr (← field p "actions")) src.model.next
  let root ← field (← field next "body") "OneOf"
  let branches ← arr (← field (← field root "then") "Any")
  let calls ← branches.mapM fun branch => do
    let b ← field branch "Bind"
    let [s,k] ← arr (← field b "args") | throw "expected self and key"
    let y ← field (← field b "then") "Yield"
    pure (Site.mk (← nat (← field b "action")) (← pos (← field y "span"))
      (← pos (← field s "span")) (← pos (← field k "span")))
  let kept ← (← arr (← field q "terminal_calls")).mapM fun a => do
    pure (Site.mk (← nat (← field a "target")) (← pos (← field a "call"))
      (← pos (← field a "receiver")) (← pos (← field a "argument")))
  let rows ← (← arr rs).mapM fun row => do
    let [s,vs] ← arr row | throw "expected an input and ordered successors"
    let es ← (← arr vs).mapM fun e => do
      let [i,a,k,v] ← arr e | throw "expected call, arm, key and successor"
      let some site := calls[← nat i]? | throw "bad call index"
      pure (site, ← decodeVal k, ← nat a, ← decodeVal v)
    pure (← decodeVal s, es)
  unless !rows.isEmpty && !calls.isEmpty do throw "empty capture"
  return ⟨src,dst,calls,kept,rows⟩

elab "quantifiedRows%" : term => do
  let some path ← IO.getEnv "VRAI_QUANTIFIED_ROWS" | throwError "missing capture directory"
  let text ← IO.FS.readFile (System.FilePath.mk path / "rows.json")
  return Lean.toExpr (← IO.ofExcept (Json.parse text >>= readSample))

def sample : Sample := quantifiedRows%

def raw (p : Program) (s : Val) : Outs :=
  outs (actionProg ⟨p,#[]⟩ maxDepth p.model.next [s])

def vm (r : Row) : List Named :=
  r.2.map fun (site,k,i,v) => (site,k,i,some (.ok () v))

def expected (r : Row) : Outs := erase (vm r)

theorem sites : sample.calls = sample.kept := by kernel_rfl

theorem source_rows : sample.rows.map (fun r => raw sample.src r.1) =
    sample.rows.map expected := by kernel_rfl

theorem expanded_rows : sample.rows.map (fun r => raw sample.dst r.1) =
    sample.rows.map expected := by kernel_rfl

private def guardArm : Step → Option Arm
  | .ite g (.yield v) .stop => some ⟨g,v⟩
  | _ => none

private def guardedArms : Step → Option (List Arm)
  | .any bs => bs.mapM guardArm
  | b => return [← guardArm b]

/-- Read the two trees independently. The source follows the actual argument
    expressions into a fresh frame, the expansion uses the quantified frame.
    Count pairs of live guards separately from counting successful yields. -/
def observe (p : Program) (sites : List Site) (expanded : Bool) (state : Val) :
    Option (List Named × Nat) := do
  let c : Ctx := ⟨p,#[]⟩
  let S := sem c maxDepth
  let next ← p.actions[p.model.next]?
  let ρ := Env.ofArgs [state] next.locals.length
  let .oneOf l d (.any bs) := next.body | none
  guard (bs.length == sites.length)
  let keys ← (S.domain ρ d).toOption
  let mut es := []
  let mut pairs := 0
  for key in keys do
    let σ := ρ.put l key
    for (b,site) in bs.zip sites do
      let (T,env,step) ← if expanded then pure (S,σ,b) else do
        let .bind slot target args (.yield (.mk (.local_ ret) _)) := b | none
        guard (slot == ret && target == site.target)
        let act ← p.actions[target]?
        let vs ← (S.evals σ args).toOption
        guard (vs == [state,key] && vs.length == act.params && act.params == act.locals.length)
        pure (semAt (budget-2) c maxDepth, Env.ofArgs vs act.locals.length, act.body)
      let arms ← guardedArms step
      es := es ++ named site key T env arms
      if let [a,b] := arms then
        if let (.ok true,.ok true) := (test T env a, test T env b) then
          pairs := pairs + 1
  return (es,pairs)

def observed (expanded : Bool) :=
  sample.rows.map fun r => if expanded then observe sample.dst sample.kept true r.1
    else observe sample.src sample.calls false r.1

def names (expanded : Bool) := (observed expanded).map (Option.map Prod.fst)

theorem source_names : names false = sample.rows.map (some ∘ vm) := by kernel_rfl
theorem expanded_names : names true = sample.rows.map (some ∘ vm) := by kernel_rfl

theorem identities : names false = names true := source_names.trans expanded_names.symm

theorem simultaneous :
    ((observed false).zip (observed true)).any (fun (x,y) =>
      x.any fun a => y.any fun b => a.2 > 0 && a.2 == b.2) = true := by kernel_rfl

#print axioms sites
#print axioms source_rows
#print axioms expanded_rows
#print axioms identities
#print axioms source_names
#print axioms expanded_names
#print axioms simultaneous
run_cmd do
  for root in [``sites,``source_rows,``expanded_rows,``identities,``simultaneous] do
    let axs ← Lean.collectAxioms root
    unless axs.all (fun a => [``propext, ``Quot.sound, ``Classical.choice].contains a) do
      throwError "unexpected axiom for {root}"

end F0029.Quantified
