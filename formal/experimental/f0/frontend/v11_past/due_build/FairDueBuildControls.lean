import FairDueBuild
import CanonicalQuote
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.FairDueBuild.Controls
open FairDeadlineStatementV11

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def first : Surface.Graph := inputGraph% "deadline.json"
def service : Surface.Graph := inputGraph% "service.json"

def firstTrace : List V := [.con 0 [.int 0], .con 0 [.int 1], .con 0 [.int 2]]
def serviceTrace : List V :=
  [.con 0 [.bool true, .bool false], .con 0 [.bool false, .bool false],
   .con 0 [.bool false, .bool true]]

def request (model : String) (result : Ordinary) : Selection := ⟨model, 16, 1000, result⟩

def miss (history : List V) : Ordinary := .refuted ⟨3, 0⟩ history 0 2

/-- The elaborator runs search and writes only constructor literals.
The kernel re-reads each graph and reduces both checks on those literals. -/
def quotePair (path yes no : String) (history : List V) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let g ← graphFile path
  let some (.inl pos) := propose g (request yes .holds) 16 | throwError "no ways for {yes}"
  let some (.inr neg) := propose g (request no (miss history)) 16 | throwError "no loop for {no}"
  return Lean.toExpr (pos, neg)

elab "firstDueData%" : term =>
  quotePair "deadline.json" "deadline_ok" "deadline_bad" firstTrace

elab "serviceDueData%" : term =>
  quotePair "service.json" "service_ok" "service_bad" serviceTrace

abbrev Pair := (Tree × Map Way × Deadline) × (Tree × Loop V)
def firstData : Pair := firstDueData%
def serviceData : Pair := serviceDueData%

#print firstData
#print serviceData

def accepted (g : Surface.Graph) (yes no : String) (history : List V) (pair : Pair) : Bool :=
  match readDeadline g yes, readDeadline g no with
  | some y, some z =>
    let ((all, ways, d), (tree, l)) := pair
    FairDeadlineCert.positive y.input all ways d &&
      decide (z.input.place = ⟨3, 0⟩) &&
      decide (FairDeadlineCert.negative 16 1000 z.input tree history l ⟨0, 2⟩ = .accepted)
  | _, _ => false

theorem first_pair :
    accepted first "deadline_ok" "deadline_bad" firstTrace firstData = true := by decide +kernel

theorem service_pair :
    accepted service "service_ok" "service_bad" serviceTrace serviceData = true := by decide +kernel

open Lean in
run_cmd do
  for root in [``FairDeadlineStatementV11.source, ``FairDeadlineCert.positive_sound,
      ``FairDeadlineCert.negative_checked, ``FairDeadlineCert.negative_sound,
      ``first_pair, ``service_pair] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

/-! Executable search controls. Supply the ordinary history independently,
including a nonzero trigger and an adjacent repeat. -/

def repeated : List V := .con 0 [.int 0] :: firstTrace

-- Four positions, four stored states at 6 × 2 each and three tree nodes at 3 × 2 each.
def repeatedRequest : Selection :=
  ⟨"deadline_bad", 4, 70, .refuted ⟨3, 0⟩ repeated 1 2⟩

def exactRepeat : Bool :=
  match propose first repeatedRequest 3 with
  | some (.inr (tree, l)) =>
    tree.count == 3 && decide (l.states = repeated) && l.stem.length == 3 && l.tail.isEmpty
  | _ => false

def missingRank : Bool :=
  match readDeadline first "deadline_ok" with
  | some y =>
    let (tree, ways, d) := firstData.1
    FairDeadlineCert.positive y.input tree ways d &&
      !FairDeadlineCert.positive y.input tree ways { d with left := .leaf }
  | none => false

/-! Small evaluator fixtures isolate the branching and fairness cases.
The old context has no duties. Only the expansion supplies the strong duty. -/

def a : V := .int 0
def b : V := .int 1
def t : V := .int 2
def u : V := .int 3

def edge (v w : V) : Act := .require (.op .eq [.var 0, .lit v]) (.ret (.lit w))

def fixture (steps duties : List Act) (k : Nat := 0) : Input :=
  let p : Program := ⟨.full, ⟨[], [.arms steps], []⟩, 0, [], .int, false, false, none, [a]⟩
  let c : TemporalContext := ⟨⟨⟨⟨p, []⟩, p, none, []⟩, [], []⟩, .none, [], []⟩
  let e : Expansion := ⟨⟨[], [.arms duties], []⟩, 0, [⟨1, 0⟩], [⟨⟨1, 0⟩, true, [], []⟩]⟩
  ⟨c, e, ⟨0, 0⟩, "response", ⟨[.lit (.bool true), .lit (.bool false)], [], []⟩, k, 0, 1⟩

def attempt (x : Input) (vs : List V) : Option Data :=
  search x 16 16 1000 (.refuted x.place vs 0 (vs.length - 1))

def witnessed (x : Input) (vs : List V) (inspect : Tree → Loop V → Bool) : Bool :=
  match attempt x vs with
  | some (.inr (tree, l)) =>
    inspect tree l &&
      decide (FairDeadlineCert.negative 16 1000 x tree vs l ⟨0, vs.length - 1⟩ = .accepted)
  | _ => false

-- At b the duty demands t, but only a self-edge exists. The other
-- branch can park. Both cuts and the earlier common cut are tested.
def fork := fixture [edge a u, edge u b, edge u t, edge b b, edge t t] [edge b t] 1

def trapped : Bool :=
  let states := [a, b, t, u]
  FairDeadlineCert.complete fork (build states) &&
    (Search.Deadline.propose fork.context fork.property states 16).isNone &&
    (attempt fork [a, u, b]).isNone &&
    witnessed fork [a, u, t] (fun tree l => tree.count == 4 && l.head.same t)

def parked := fixture [edge a b, edge b b] [edge a b] 1
def exitOpen := fixture [edge a b, edge b b, edge b t, edge t t] [edge a b] 1

def illegalClosing : Bool :=
  let x := { exitOpen with k := 0 }
  let bad : Loop V := ⟨[a], b, [t]⟩
  let tree := build [a, b, t]
  x.context.base.goes b t && !x.context.base.goes t b && goesOn x.context.base bad &&
    decide (FairDeadlineCert.negative 16 1000 x tree [a, b] bad ⟨0, 1⟩ = .rejected) &&
    witnessed x [a, b] (fun _ l => l.head.same t && l.tail.isEmpty)

def stemOnly : Bool :=
  let steps := [edge a b, edge b t, edge t b]
  let x := fixture steps [edge a b, edge b a]
  let y := fixture steps [edge a b, edge b a, edge t b]
  let l : Loop V := ⟨[a], b, [t]⟩
  x.context.fairness.took ⟨true, 0⟩ a b && goesOn x.context.base l &&
    !x.context.fairly l && (attempt x [a, b]).isNone &&
    y.context.fairly l && witnessed y [a, b] (fun _ z => z.head.same b && decide (z.tail = [t]))

def prunedExit : Bool :=
  let steps := [edge a b, edge b a]
  let x := fixture steps [edge b t]
  let idle : Loop V := ⟨[a, b], a, []⟩
  let moving : Loop V := ⟨[], a, [b]⟩
  x.context.fairly idle && !goesOn x.context.base idle &&
    !x.context.fairly moving && goesOn x.context.base moving &&
    (attempt x [a, b]).isNone &&
    witnessed (fixture steps [edge b a]) [a, b] (fun _ l => !l.tail.isEmpty)

-- The fair idle at b and the progressing t/u cycle share no state.
-- Adding the missing closing edge u → b makes one joint cycle possible.
def splitCycles : Bool :=
  let steps := [edge a b, edge b t, edge t u, edge u t]
  let x := fixture steps [edge u b]
  let idle : Loop V := ⟨[a], b, []⟩
  let moving : Loop V := ⟨[a, b], t, [u]⟩
  let fake : Loop V := ⟨[a], b, [t, u]⟩
  let y := fixture (edge u b :: steps) [edge u b]
  x.context.fairly idle && !goesOn x.context.base idle &&
    !x.context.fairly moving && goesOn x.context.base moving &&
    !x.context.base.goes u b && x.context.fairness.kept fake ⟨true, 0⟩ &&
    (attempt x [a, b]).isNone &&
    witnessed y [a, b] (fun _ l => l.steps.cycle.any fun (v, w) => v.same u && w.same b)

def checks : List (String × Bool) :=
  let s := repeatedRequest
  let earlier := { fork with k := 0 }
  [("exact repeated prefix at cap", exactRepeat),
   ("short cap", (propose first { s with cap := 3 } 3).isNone),
   ("no replay work", (propose first { s with work := 0 } 3).isNone),
   ("work too small for full tree", (propose first { s with work := 69 } 3).isNone),
   ("state exhaustion on miss", (propose first s 2).isNone),
   ("state exhaustion on success", (propose first (request "deadline_ok" .holds) 1).isNone),
   ("wrong occurrence", (propose first { s with ordinary := .refuted ⟨3, 1⟩ repeated 1 2 } 3).isNone),
   ("wrong indices", (propose first { s with ordinary := .refuted ⟨3, 0⟩ repeated 2 1 } 3).isNone),
   ("missing rank", missingRank),
   ("ways without a deadline rank", (propose first (request "deadline_bad" .holds) 16).isNone),
   ("response at k", (propose service (request "service_ok" (miss serviceTrace)) 16).isNone),
   ("response at k+1", (propose service (request "service_bad" (miss serviceTrace)) 16).isSome),
   ("true parking", witnessed parked [a, b] (fun _ l => l.head.same b && l.tail.isEmpty)),
   ("idle with exit", (attempt exitOpen [a, b]).isNone),
   ("cross after exit", witnessed exitOpen [a, b, t] (fun _ l => l.head.same t)),
   ("trapped miss before real miss", trapped),
   ("route past trap from shared endpoint", witnessed earlier [a, u] (fun _ l => l.head.same t)),
   ("duty in stem versus closing edge", stemOnly),
   ("pruning cannot create parking", prunedExit),
   ("disjoint fairness and progress", splitCycles),
   ("illegal closing edge", illegalClosing)]

open Lean in
run_cmd do
  for (label, ok) in checks do
    unless ok do throwError "failed: {label}"
    logInfo m!"PASS {label}"

end F0.V11.FairDueBuild.Controls
