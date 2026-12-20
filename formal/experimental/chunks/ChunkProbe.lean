import SemCheck
import SemFixtures

/- Diagnostic only. Neither closure proof imports this module.
   Checking the first state distinguishes unsupported semantics from
   missing successors without dropping any generated obligation. -/
namespace SourceSem.Chunks.Probe
open Fixtures

def inspect (g : Surface.Graph) (m : String) (fuel : Nat) : String :=
  match load g m with
  | .ready ctx (v :: other) =>
    let a := reach g m fuel
    let reason := match diagnose ctx v with
      | .gap (.construct why _) => why
      | .gap _ => "other gap"
      | .fault => "fault"
      | .ok (some _) => "failure"
      | .ok none => "clean"
    let n := a.foldl (fun s x => s + (successors ctx x).length) 0
    s!"{g.entry} {m}: {other.length+1} starts, first {reason}, {a.length} states, {n} successors, checkSafe={checkSafe g m a}"
  | _ => "load stopped"

#eval inspect countersPilot "good" 256
#eval inspect countersPilot "swapped" 256
#eval inspect twoCounters "m" 4096
#eval inspect initOrder "m" 4096

end SourceSem.Chunks.Probe
