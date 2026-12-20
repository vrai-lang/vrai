import InductionSelect
import CertificateTree

/- Test only. Find two reachable states with disjoint sets of enabled
   actors. A global move counts for every actor. Neither the author nor
   the generator supplies a trace or expected actor. -/
namespace F0029.Induction.Run.Progress
open Machine Pipeline TypedTLA
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

-- The record grammar admits one primary draw per alternative. Restrict
-- every such choice to the given actor and leave global moves intact.
def restrict (n : Nat) (env : ValEnv) (actor : Val) : Step → Outcomes
  | .either l r => together (restrict n env actor l) (restrict n env actor r)
  | .over x .primary body => body.run n (env.extend x actor)
  | other => other.run n env

def available (v : Val) : List Nat :=
  let s := target.source
  (List.range s.size).filter fun i =>
    let out := restrict s.size (Source.bind v) (.atom i) s.plan.next
    !out.2 && !out.1.isEmpty

abbrev Path := Val × List Val
def disjoint (xs ys : List Nat) :=
  !xs.isEmpty && !ys.isEmpty && xs.all (fun i => !(ys.contains i))

-- Search only proposes data. The kernel checks both paths and profiles.
def findPair : Option (Path × Path) := Id.run do
  let mut queue : Array Path := target.source.initial.1.toArray.map (·,[])
  let mut visited : List (List Nat × Path) := []
  for i in [:1024] do
    let some p := queue[i]? | break
    let actors := available p.1
    if let some (_,q) := visited.find? (fun a => disjoint actors a.1) then
      return some (p,q)
    visited := (actors,p) :: visited
    for w in (target.source.successors p.1).1 do
      unless queue.any (fun q => q.1 == w) do
        queue := queue.push (w,p.1 :: p.2)
  return none

elab "progressPair%" : term => do
  let some pair := findPair | throwError "no reachable disjoint actor profiles in first 1024 states"
  return Lean.toExpr pair

def pair : Path × Path := progressPair%
def reachable (p : Path) := Reachable target.source.starts target.source.follows p.1

theorem atHead {p : Path} (h : isTraceB target.model (p.1 :: p.2) = true) : reachable p :=
  (target.reachable _).mp (isTrace_reachable (isTraceB_sound h) _ (.head _))

theorem changing :
    reachable pair.1 ∧ reachable pair.2 ∧
    disjoint (available pair.1.1) (available pair.2.1) = true := by
  exact ⟨atHead (by decide +kernel),atHead (by decide +kernel),by decide +kernel⟩

#eval (pair.1.2.length,available pair.1.1,pair.2.2.length,available pair.2.1)
#print axioms changing
run_cmd audit ``changing
end F0029.Induction.Run.Progress
