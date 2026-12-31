import ViewFiber

namespace F0.V11.ViewFiber.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

-- State { n : Int } and State::small from ci/language_pairs/last/duties.spock.
-- Supply the core expressions directly. There is no view reader here.
def state (n : Int) : V := .con 0 [.int n]
def fieldN : Core := .op (.proj 0) [.var 0]
def num (n : Int) : Core := .lit (.int n)
def below (n : Int) : Core := .op (.rel .lt) [fieldN, num n]
def arithmetic (op : Arith) (x y : Core) : Core := .op (.arith op true 64) [x, y]
def counter (step : Core) (inv : Core := below 2) : Program :=
  ⟨.full, ⟨[inv], [.ret (.con 0 [step])], [[[.int]]]⟩, 0, [0], .data 0,
    false, false, none, [state 0]⟩

def cycleStep (n : Int) := arithmetic .intRem (arithmetic .add fieldN (num 1)) (num n)
def collision := counter (cycleStep 3)
def keyOf (body : Core) (v : V) : SourceSem.Res V := eval ⟨[], [], []⟩ budget [v] body
def half := keyOf (arithmetic .div fieldN (num 2))

-- Deliberately unsound. With one kept state per key, stop when all starts
-- and every generated successor have a key already seen.
def firstOnly (p : Program) (key : V → SourceSem.Res V) (kept : List V) : Bool :=
  let seen := fun v => kept.any fun r =>
    match key v, key r with
    | .ok a, .ok b => a.same b
    | _, _ => false
  p.starts.all seen && kept.all fun r =>
    match p.look r with
    | .ok (ws, none) => ws.all seen
    | _ => false

-- view_boundary/check.py replaces jump by (n + 1) % 3 and key by n / 2.
-- Expanding only 0 discards 1, the sole predecessor of the bad state 2.
theorem missed_failure :
    firstOnly collision half [state 0] = true ∧
    collision.Violation [state 2, state 1, state 0] (.predicateFalse 0) := by
  constructor
  · decide +kernel
  · apply broken_sound
    decide +kernel

def pair01 := [state 0, state 1]
def triple := pair01 ++ [state 2]
def four := triple ++ [state 3]
def shifted := keyOf (arithmetic .add fieldN (num 1))
def toggle := counter (arithmetic .sub (num 1) fieldN)
def jump := counter (arithmetic .sub (num 2) fieldN)

-- The weaker checks below deliberately omit one obligation at a time.
def sameDiagnostic (p : Program) (x y : V) : Bool :=
  match p.diagnostic x, p.diagnostic y with
  | .ok f, .ok g => decide (f = g)
  | _, _ => false

def noSuccessorTest (p : Program) (key : Key) (xs : List V) : Bool :=
  containsAll xs p.starts && xs.all (closedAt p key xs) &&
    withinClass key xs (sameDiagnostic p)

theorem successor_collision :
    noSuccessorTest collision half triple = true ∧
    collision.diagnostic (state 0) = .ok none ∧
    collision.diagnostic (state 1) = .ok none ∧
    half (state 0) = .ok (.int 0) ∧ half (state 1) = .ok (.int 0) ∧
    collision.edges (state 0) = [state 1] ∧ collision.edges (state 1) = [state 2] ∧
    half (state 2) = .ok (.int 1) ∧
    agrees collision half (state 0) (state 1) = false ∧
    valid collision half triple = false ∧
    checkSafe collision half triple [state 0] = false := by
  decide +kernel

theorem safe_toggle :
    firstOnly toggle shifted pair01 = true ∧ checkSafe toggle shifted pair01 pair01 = true ∧
    firstOnly toggle half [state 0] = true ∧ checkSafe toggle half pair01 [state 0] = true := by
  decide +kernel

theorem merged_safe : toggle.Safe :=
  checkSafe_sound (p := toggle) (key := half) (xs := pair01) (rs := [state 0]) (by decide +kernel)

def jumpTrace := [state 0, state 2]
def jumpKeys : List V := [.int 1, .int 3]

theorem jump_failure :
    valid jump shifted jumpTrace = true ∧
    checkSafe jump shifted jumpTrace jumpTrace = false ∧
    broken jump jumpTrace.reverse (.predicateFalse 0) = true ∧
    checkFailure jump shifted jumpKeys jumpTrace (.predicateFalse 0) = true ∧
    checkFailure jump shifted [.int 1, .int 2] jumpTrace (.predicateFalse 0) = false ∧
    checkFailure jump shifted [.int 1] jumpTrace (.predicateFalse 0) = false := by
  decide +kernel

theorem lifted_collision :
    checkFailure collision half [.int 0, .int 0, .int 1] triple (.predicateFalse 0) = true ∧
    broken collision triple.reverse (.predicateFalse 0) = true ∧
    broken collision triple (.predicateFalse 0) = false := by
  decide +kernel

-- This missing start has the right key but is a distinct concrete state.
def twoStarts : Program := { counter fieldN with starts := pair01 }

def startsByKey (p : Program) (key : Key) (xs : List V) : Bool :=
  includesKeys key xs p.starts && xs.all (closedAt p key xs) &&
    withinClass key xs (agrees p key)

theorem missing_start :
    startsByKey twoStarts half [state 0] = true ∧
    checkSafe twoStarts half [state 0] [state 0] = false ∧
    checkSafe twoStarts half pair01 [state 0] = true := by
  decide +kernel

-- State 1 is present but is not the representative. Only its successor
-- escapes the list, and that successor has a key already covered.
def saturate := counter (.ite (below 2) (arithmetic .add fieldN (num 1)) fieldN)
def singleKey : Key := fun _ => .ok (.int 0)

def onlyRepsClosed (p : Program) (key : Key) (xs rs : List V) : Bool :=
  containsAll xs p.starts && rs.all (closedAt p key xs) &&
    withinClass key xs (agrees p key) && containsAll xs rs && firstOnly p key rs

theorem omitted_successor :
    onlyRepsClosed saturate singleKey pair01 [state 0] = true ∧
    checkSafe saturate singleKey pair01 [state 0] = false ∧
    saturate.edges (state 1) = [state 2] := by
  decide +kernel

def hiddenFault := counter (arithmetic .sub (num 1) fieldN)
  (.ite (below 1) (.lit (.bool true)) (.op .head [.lit (.list [])]))

def noDiagnosticTest (p : Program) (key : Key) (xs rs : List V) : Bool :=
  containsAll xs p.starts && xs.all (closedAt p key xs) &&
    (withinClass key xs fun v r => includesKeys key (p.edges r) (p.edges v)) &&
    containsAll xs rs && firstOnly p key rs

theorem hidden_fault :
    noDiagnosticTest hiddenFault half pair01 [state 0] = true ∧
    checkSafe hiddenFault half pair01 [state 0] = false ∧
    hiddenFault.diagnostic (state 1) = .ok (some (.predicateFault 0)) ∧
    checkFailure hiddenFault half [.int 0, .int 0] pair01 (.predicateFault 0) = true ∧
    checkFailure hiddenFault half [.int 0, .int 0] pair01 (.predicateFalse 0) = false := by
  decide +kernel

-- Failed reads cannot create empty, apparently closed classes.
def noStep : Program := { toggle with next := 9 }
def badKey := keyOf (arithmetic .div fieldN (num 0))
def edgesOnly (p : Program) (xs : List V) : Bool :=
  containsAll xs p.starts && xs.all fun v => containsAll xs (p.edges v)

theorem failed_reads :
    edgesOnly noStep [state 0] = true ∧ valid noStep half [state 0] = false ∧
    edgesOnly toggle pair01 = true ∧ badKey (state 0) = .fault ∧
    valid toggle badKey pair01 = false ∧
    valid toggle (fun _ => .gap .fuel) pair01 = false := by
  decide +kernel

-- A valid quotient with parallel concrete edges 0 → 2 and 1 → 3.
-- The keys allow [0, 1], but the concrete states may not cross lanes.
def lanes := counter (arithmetic .intRem (arithmetic .add fieldN (num 2)) (num 4))
def laneKeys : List V := [.int 0, .int 1]

def borrowed (p : Program) (key : Key) (xs ks : List V) (v w : V) : Bool :=
  aligned key ks [v, w] && mem v p.starts && legal.good' p v &&
    decide (p.diagnostic w = .ok (some (.predicateFalse 0))) &&
    xs.any fun r => sameValue (key v) (key r) && mem w (p.edges r)

theorem borrowed_edge :
    valid lanes half four = true ∧
    borrowed lanes half four laneKeys (state 0) (state 3) = true ∧
    checkFailure lanes half laneKeys [state 0, state 3] (.predicateFalse 0) = false ∧
    checkFailure lanes half laneKeys [state 0, state 2] (.predicateFalse 0) = true := by
  decide +kernel

def keyStartOnly (p : Program) (key : Key) (ks : List V) (v w : V) : Bool :=
  aligned key ks [v, w] && represented key p.starts (key v) &&
    legal.good' p v && mem w (p.edges v) &&
    decide (p.diagnostic w = .ok (some (.predicateFalse 0)))

theorem wrong_start :
    keyStartOnly lanes half laneKeys (state 1) (state 3) = true ∧
    checkFailure lanes half laneKeys [state 1, state 3] (.predicateFalse 0) = false := by
  decide +kernel

-- Preserve the earliest failure even when all subsequent edges are real.
def late := jumpTrace ++ jumpTrace
def lateKeys := jumpKeys ++ jumpKeys

theorem first_failure :
    aligned shifted lateKeys late = true ∧
    mem (state 0) jump.starts = true ∧ mem (state 2) (jump.edges (state 0)) = true ∧
    mem (state 0) (jump.edges (state 2)) = true ∧
    jump.diagnostic (state 2) = .ok (some (.predicateFalse 0)) ∧
    checkFailure jump shifted lateKeys late (.predicateFalse 0) = false := by
  decide +kernel

-- A second cycle, with two non-contiguous classes {0,2} and {1,3}.
def modFour := counter (cycleStep 4) (below 4)
def parity := keyOf (arithmetic .intRem fieldN (num 2))

theorem other_classes :
    firstOnly modFour parity pair01 = true ∧ checkSafe modFour parity four pair01 = true ∧
    noSuccessorTest modFour half four = true ∧ valid modFour half four = false ∧
    valid modFour parity four = true ∧ checkSafe modFour parity four [state 0] = false := by
  decide +kernel

-- Both members of class 0 lead to classes 0 and 1. Reverse the order
-- and duplicate the crossing edge for one member, then drop that edge.
def branching (extra : List Act) : Program :=
  let stay := Act.ret (.var 0)
  let cross := Act.ret (.lit (state 2))
  let step := Act.ite (below 1) (.arms [stay, cross]) (.arms (extra ++ [stay]))
  { collision with prog := { collision.prog with acts := [step] } }

def repeated : Act := .ret (.lit (state 2))

theorem successor_sets :
    noSuccessorTest (branching [repeated, repeated]) half triple = true ∧
    valid (branching [repeated, repeated]) half triple = true ∧
    noSuccessorTest (branching []) half triple = true ∧
    agrees (branching []) half (state 1) (state 0) = true ∧
    agrees (branching []) half (state 0) (state 1) = false ∧
    valid (branching []) half triple = false := by
  decide +kernel

end F0.V11.ViewFiber.Controls
