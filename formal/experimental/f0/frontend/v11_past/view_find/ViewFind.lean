import ViewFiberControls
import V11Search

/-! Untrusted proposals for the finite ViewFiber experiment. The proof process
reads lists of values and a failure tag, and supplies its own program and key. -/

namespace F0.V11.ViewFind
open ViewFiber

inductive Candidate where
  | cover (states representatives : List V)
  | trail (states keys : List V) (failure : SourceSem.Failure) (seen : Nat)

def readKey (key : Key) (v : V) : Except String V :=
  match key v with
  | .ok k => .ok k
  | .gap _ => .error "key gap"
  | .fault => .error "key fault"

/-- Retain the first concrete state of each class. Read every key, even
for states whose successors have already been represented. -/
def representatives (key : Key) (states : List V) : Except String (List V) := do
  let mut classes : Std.TreeMap V V V.cmp := ∅
  for v in states do
    let k ← readKey key v
    unless classes.contains k do classes := classes.insert k v
  return classes.toList.map Prod.snd

/-- The limit applies to concrete exploration. There is deliberately no
verdict here, even for a closed set. A class may fail ViewFiber.agrees. -/
def propose (c : Context) (view : Option Key) (limit : Nat) : Except String Candidate := do
  unless c.constraints.isEmpty do throw "constraints"
  let some key := view | throw "missing view"
  match Search.explore c limit with
  | .closed xs => return .cover xs (← representatives key xs)
  | .failed _ .stepFault _ => throw "step fault"
  | .failed _ (.predicateFault _) _ => throw "predicate fault"
  | .failed backwards f seen =>
    let tr := backwards.reverse
    return .trail tr (← tr.mapM (readKey key)) f seen
  | .gap .. => throw "search gap"
  | .hidden .. => throw "hidden failure"
  | .large .. => throw "concrete limit"

namespace Examples
open ViewFiber.Controls

-- Use the existing literal reader for both halves of a proposal. Never
-- generate source text, a model definition or an executable key.
def write (label part : String) (vs : List V) (failure : Option SourceSem.Failure := none) : IO Unit := do
  let cert : Certificate := ⟨label, failure, vs⟩
  let json := cert.toJson.compress
  IO.FS.writeFile (label ++ "." ++ part ++ ".json") (json ++ "\n")
  IO.println s!"{label} {part} {json}"

def emit (label : String) (p : Program) (key : Key) (limit : Nat) : IO Unit := do
  match propose ⟨p, []⟩ (some key) limit with
  | .error why => throw (.userError s!"{label}: {why}")
  | .ok (.cover xs rs) =>
    IO.println s!"CANDIDATE {label} concrete={xs.length} representatives={rs.length}"
    write label "states" xs
    write label "reps" rs
  | .ok (.trail tr ks f seen) =>
    IO.println s!"CANDIDATE {label} concrete={seen} trace={tr.length} distinctTraceKeys={ks.eraseDups.length}"
    write label "trace" tr (some f)
    write label "keys" ks

def refuse (label why : String) (c : Context) (key : Option Key) (limit : Nat) : IO Unit := do
  match propose c key limit with
  | .error err =>
    unless err == why do throw (.userError s!"{label}: expected {why}, got {err}")
    IO.println s!"NO VERDICT {label} ({err})"
  | .ok _ => throw (.userError s!"unexpected proposal for {label}")

def run : IO Unit := do
  emit "toggle" toggle singleKey 2
  emit "split" toggle shifted 2
  emit "parity" modFour parity 4
  emit "inconsistent" modFour half 4
  emit "jump" jump shifted 2
  emit "trap" collision half 3
  emit "lanes" lanes half 2
  refuse "one class, two states" "concrete limit" ⟨toggle, []⟩ (some singleKey) 1
  refuse "trap below limit" "concrete limit" ⟨collision, []⟩ (some half) 2
  refuse "absent" "missing view" ⟨toggle, []⟩ none 2
  refuse "filter" "constraints" ⟨toggle, [⟨⟨.state, 0, "small"⟩, 0⟩]⟩ (some half) 2
  refuse "action unavailable" "search gap" ⟨noStep, []⟩ (some half) 2
  refuse "division" "key fault" ⟨toggle, []⟩ (some badKey) 2
  let partialKey : Key := fun v => if v.same (state 0) then half v else .gap .fuel
  refuse "second member" "key gap" ⟨toggle, []⟩ (some partialKey) 2
  refuse "path endpoint" "key gap" ⟨jump, []⟩ (some partialKey) 2
  refuse "invariant" "predicate fault" ⟨hiddenFault, []⟩ (some half) 2
  refuse "action" "step fault" ⟨counter (arithmetic .div fieldN (num 0)), []⟩ (some half) 2

end Examples
end F0.V11.ViewFind

def main : IO Unit := F0.V11.ViewFind.Examples.run
