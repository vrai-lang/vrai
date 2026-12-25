import SymInduct

/-!
The certificate of `controls/relay.spock`, written by hand. Cells 0 and 1 are the phases of the two
processes, 2 is the turn and 3 the count of turns served. In `init` the first three have the same
places, because `maps` gives one cell to each process and `fresh` the next one to the turn.

The size of the certificate does not depend on `limit`, though the number of states does.
-/

namespace Relay
open F0.V11 F0.V11.Sym

def idle : V := .con 0 []
def waiting : V := .con 1 []
def critical : V := .con 2 []

/-- Another table than the model's. Its function 0 says that the turn is that of a process. -/
def hinted : Prog := ⟨[.ite (.op .eq [.op (.proj 1) [.var 0], .lit (.int 1)]) (.lit (.bool true))
  (.op .eq [.op (.proj 1) [.var 0], .lit (.int 2)])], [], []⟩

def phases (a b : Sv) : Sv := .list [.con 0 [.val (.int 1), a], .con 0 [.val (.int 2), b]]

def hint (limit : Int) : Hint where
  shape := .con 0 [phases (.cell 0) (.cell 1), .cell 2, .cell 3]
  cube := ⟨[.fin [idle, waiting, critical], .fin [idle, waiting, critical], .fin [.int 1, .int 2], .int],
    [⟨0, [(-1, 3)]⟩, ⟨-limit, [(1, 3)]⟩]⟩
  q := hinted
  preds := [(.model, 2), (.hint, 0)]

/-- The hint's predicate, decided once without a look at the phases or the count. -/
def turnOnly : Frame where
  table := .hint
  f := 0
  doms := [.any, .fin [.int 1, .int 2], .any]
  pat := .con 0 [.cell 0, .cell 1, .cell 2]
  tree := .move (.split 1) [.leaf (), .leaf ()]

/-- The same for the whole state, so that a reason may leave out the cells. -/
def turnWide : Frame := { turnOnly with
  doms := [.any, .any, .fin [.int 1, .int 2], .any]
  pat := .con 0 [phases (.cell 0) (.cell 1), .cell 2, .cell 3]
  tree := .move (.split 2) [.leaf (), .leaf ()] }

/-- The same again, as if the predicate read the phases. -/
def turnAll : Frame := { turnWide with
  doms := [.fin [idle, waiting, critical], .fin [idle, waiting, critical], .fin [.int 1, .int 2], .any] }

/-- The two again, as frames that `Land.rest` may use. -/
def turnWhole : Frame := { turnWide with whole := true }
def turnEvery : Frame := { turnAll with whole := true }

/-- Not decided: nobody asks for the turn. -/
def turnOpen : Frame := { turnOnly with tree := .leaf () }

def yes : Why := .case (.leaf ())
def by3 (cell : Nat) (a b c : Case Unit) : Case Unit := .move (.split cell) [a, b, c]
def by2 (cell : Nat) (a b : Case Unit) : Case Unit := .move (.split cell) [a, b]
def ok : Case Unit := .leaf ()
/-- Hypothesis `i` is false here. -/
def never (i : Nat) : Case Unit := .move (.vacuous i) []

/-! ### Starts -/

/-- `pc[i] == Critical ==> turn == i`, for the process whose phase is this cell. -/
def holderTotal (cell : Nat) : Total :=
  .cond (.move (.split cell) [.leaf, .leaf, .leaf]) (.move (.split 2) [.leaf, .leaf]) .leaf

/-- `inv` calls `counted`, and then asks each process on its own. -/
def invTotal : Total := .call (.cond (.call .leaf) (.each [holderTotal 0, holderTotal 1]) .leaf)

def startCert : Cert Landing :=
  .maps (.fresh (.guard invTotal (.done (.leaf (.keep [yes] [.cell 0, .cell 1, .cell 2, .val (.int 0)]
    [.hyp 0, .case (by2 2 ok ok)])))))

/-- Both processes idle, and the turn of the first. -/
def pick : List Pick := [.map [0, 0], .at 0]

/-! ### Steps. The hypotheses are 0, the constraint, 1, `inv` and 2, the hint's predicate. -/

/-- Process `p` is this cell and `o` the other one. `a`, `b` are the phases afterwards. -/
def waits (o : Nat) (a b : Sv) : Landing := .leaf (.keep [yes] [a, b, .cell 2, .cell 3]
  [.case (by3 o ok ok (by2 2 (if o = 1 then never 1 else ok) (if o = 1 then ok else never 1))),
   .same 2 0 [(phases (.cell 0) (.cell 1), phases a b), (.cell 2, .cell 2), (.cell 3, .cell 3)]])

/-- `waits` with the cells of the landing, listed once. -/
def waitsShort (o : Nat) (a b : Sv) (frame : Nat) : Landing := .leaf (.keep [yes] [a, b, .cell 2, .cell 3]
  [.case (by3 o ok ok (by2 2 (if o = 1 then never 1 else ok) (if o = 1 then ok else never 1))), .same 2 frame []])

/-- `waits` with one look at the cells that the step left alone. -/
def waitsRest (o : Nat) (a b : Sv) (still : List Bool) (hyp frame : Nat) : Landing := .leaf (.rest [yes] [a, b, .cell 2, .cell 3]
  still [.case (by3 o ok ok (by2 2 (if o = 1 then never 1 else ok) (if o = 1 then ok else never 1))), .same hyp frame []])

def enters (o : Nat) (a b : Sv) : Landing :=
  .leaf (.keep [yes] [a, b, .cell 2, .cell 3] [.case (by3 o ok ok (never 1)), yes])

def leaves (limit : Int) (o : Nat) (a b : Sv) (turn : Int) : Landing :=
  .move (.ask ⟨1 - limit, [(1, 3)]⟩) [
    .leaf (.keep [yes] [a, b, .val (.int turn), .lin 1 [(1, 3)]] [.case (by3 o ok ok ok), yes]),
    .leaf (.drop [] yes ok [.case (by3 o ok ok ok), yes])]

def firstSteps (limit : Int) (waits : Landing := waits 1 (.val waiting) (.cell 1)) : Cert Landing :=
  .move (.split 0) [
    .done waits,
    .move (.split 2) [.done (enters 1 (.val critical) (.cell 1)), .off],
    .done (leaves limit 1 (.val idle) (.cell 1) 2)]

def secondSteps (limit : Int) : Cert Landing :=
  .move (.split 1) [
    .done (waits 0 (.cell 0) (.val waiting)),
    .move (.split 2) [.off, .done (enters 0 (.cell 0) (.val critical))],
    .done (leaves limit 0 (.cell 0) (.val idle) 1)]

def stepRun (limit : Int) : Cert Landing := .any [firstSteps limit, secondSteps limit]

def exclusive : Case Unit := by3 0 (by3 1 ok ok ok) (by3 1 ok ok ok)
  (by3 1 ok ok (by2 2 (never 1) (never 1)))

/-- The process whose turn it is can always step. -/
def live : Case Live := .move (.split 2) [
  .move (.split 0) [.leaf (.pick [.at 0]), .leaf (.pick [.at 0]), .leaf (.pick [.at 0])],
  .move (.split 1) [.leaf (.pick [.at 1]), .leaf (.pick [.at 1]), .leaf (.pick [.at 1])]]

/-- The source state by itself. -/
def own (invs : List Why := [.case exclusive, yes]) (live : Case Live := live) : Cert (Case Own) :=
  .arms (.done (.leaf (.range (by2 2 ok ok))) :: .done (.leaf (.live live)) :: invs.map fun w => .done (.leaf (.inv w)))

def stepCert (limit : Int) : StepCert where
  frames := [turnOnly]
  run := stepRun limit
  own := own

end Relay
