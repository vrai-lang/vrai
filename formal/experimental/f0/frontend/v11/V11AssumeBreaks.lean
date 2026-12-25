import V11AssumeQuote
import V11AssumeRules
import CanonicalQuote

/-!
# The breaks of `car_talk_puzzle.spock::model_2`

`breaks()` keeps the ways to break 15 pounds into four pieces, the lightest first, out of the 15^4 = 50625 tables of
`maps(pieces(), 1..=15)`. `partitions` has the 27 that it keeps, and `solutions` the 11 of them with which one can weigh
every weight from 1 to 15. `controls/assume/wide.py` writes and compiles the modules that prove both, one table at a
time, and `V11AssumeWide` has the claim. Here are the parts that they share.

`weighed` says how each solution weighs each weight. The kernel checks every entry with the function of the source.
-/

namespace F0.V11.AssumeWide
set_option Elab.async false
set_option maxRecDepth 65536

def car : Surface.Graph := inputGraph% "car_talk_puzzle.json"
def carContext : AssumeContext := assume% "car_talk_puzzle.json" "model_2"
theorem carBound : readA car "model_2" = .ok carContext := kernel_rfl%

/-- The break into pieces of these weights. -/
def table (a b c d : Int) : V :=
  .list [pairOf (.int 1) (.int a), pairOf (.int 2) (.int b), pairOf (.int 3) (.int c), pairOf (.int 4) (.int d)]

def partitions : List V := [
  table 1 1 1 12, table 1 1 2 11, table 1 1 3 10, table 1 1 4 9, table 1 1 5 8, table 1 1 6 7, table 1 2 2 10,
  table 1 2 3 9, table 1 2 4 8, table 1 2 5 7, table 1 2 6 6, table 1 3 3 8, table 1 3 4 7, table 1 3 5 6,
  table 1 4 4 6, table 1 4 5 5, table 2 2 2 9, table 2 2 3 8, table 2 2 4 7, table 2 2 5 6, table 2 3 3 7,
  table 2 3 4 6, table 2 3 5 5, table 2 4 4 5, table 3 3 3 6, table 3 3 4 5, table 3 4 4 4]

def solutions : List V := [
  table 1 1 3 10, table 1 1 4 9, table 1 1 5 8, table 1 2 2 10, table 1 2 3 9, table 1 2 4 8, table 1 2 5 7,
  table 1 2 6 6, table 1 3 3 8, table 1 3 4 7, table 1 3 5 6]

/-- The solutions as the sequences that `model_2_prints` lists. -/
def sequences : List V := [
  .list [.int 1, .int 1, .int 3, .int 10], .list [.int 1, .int 1, .int 4, .int 9],
  .list [.int 1, .int 1, .int 5, .int 8], .list [.int 1, .int 2, .int 2, .int 10],
  .list [.int 1, .int 2, .int 3, .int 9], .list [.int 1, .int 2, .int 4, .int 8],
  .list [.int 1, .int 2, .int 5, .int 7], .list [.int 1, .int 2, .int 6, .int 6],
  .list [.int 1, .int 3, .int 3, .int 8], .list [.int 1, .int 3, .int 4, .int 7],
  .list [.int 1, .int 3, .int 5, .int 6]]

/-- The body of the comprehension in `breaks`, at the fuel that it has there. It gives the table or nothing. -/
def breaksKeep (t : V) : SourceSem.Res V := evalU carContext.prog (budget - 10) [t] (keep% "car_talk_puzzle.json" "model_2" 2)

/-- The body of the comprehension in `all_solutions`. -/
def solves (t : V) : SourceSem.Res V := evalU carContext.prog (budget - 7) [t] (keep% "car_talk_puzzle.json" "model_2" 5)

/-! ## How the solutions weigh -/

/-- For each solution, how it weighs 1, 2 and so on: the pieces beside the weight, then those on the other side. -/
def weighed : List (V × List (List Int × List Int)) := [
  (table 1 1 3 10, [
    ([], [1]), ([], [1, 2]), ([], [3]), ([], [1, 3]), ([], [1, 2, 3]), ([1, 3], [4]), ([3], [4]), ([3], [1, 4]),
    ([1], [4]), ([], [4]), ([], [1, 4]), ([], [1, 2, 4]), ([], [3, 4]), ([], [1, 3, 4]), ([], [1, 2, 3, 4])]),
  (table 1 1 4 9, [
    ([], [1]), ([], [1, 2]), ([1], [3]), ([], [3]), ([], [1, 3]), ([], [1, 2, 3]), ([3], [1, 2, 4]), ([1], [4]),
    ([], [4]), ([], [1, 4]), ([], [1, 2, 4]), ([1], [3, 4]), ([], [3, 4]), ([], [1, 3, 4]), ([], [1, 2, 3, 4])]),
  (table 1 1 5 8, [
    ([], [1]), ([], [1, 2]), ([3], [4]), ([1], [3]), ([], [3]), ([], [1, 3]), ([], [1, 2, 3]), ([], [4]),
    ([], [1, 4]), ([], [1, 2, 4]), ([1, 2], [3, 4]), ([1], [3, 4]), ([], [3, 4]), ([], [1, 3, 4]),
    ([], [1, 2, 3, 4])]),
  (table 1 2 2 10, [
    ([], [1]), ([], [2]), ([], [1, 2]), ([], [2, 3]), ([], [1, 2, 3]), ([2, 3], [4]), ([1, 2], [4]), ([2], [4]),
    ([1], [4]), ([], [4]), ([], [1, 4]), ([], [2, 4]), ([], [1, 2, 4]), ([], [2, 3, 4]), ([], [1, 2, 3, 4])]),
  (table 1 2 3 9, [
    ([], [1]), ([], [2]), ([], [3]), ([], [1, 3]), ([], [2, 3]), ([], [1, 2, 3]), ([2], [4]), ([1], [4]),
    ([], [4]), ([], [1, 4]), ([], [2, 4]), ([], [3, 4]), ([], [1, 3, 4]), ([], [2, 3, 4]), ([], [1, 2, 3, 4])]),
  (table 1 2 4 8, [
    ([], [1]), ([], [2]), ([], [1, 2]), ([], [3]), ([], [1, 3]), ([], [2, 3]), ([], [1, 2, 3]), ([], [4]),
    ([], [1, 4]), ([], [2, 4]), ([], [1, 2, 4]), ([], [3, 4]), ([], [1, 3, 4]), ([], [2, 3, 4]),
    ([], [1, 2, 3, 4])]),
  (table 1 2 5 7, [
    ([], [1]), ([], [2]), ([], [1, 2]), ([1], [3]), ([], [3]), ([], [1, 3]), ([], [4]), ([], [1, 4]),
    ([], [2, 4]), ([], [1, 2, 4]), ([1], [3, 4]), ([], [3, 4]), ([], [1, 3, 4]), ([], [2, 3, 4]),
    ([], [1, 2, 3, 4])]),
  (table 1 2 6 6, [
    ([], [1]), ([], [2]), ([], [1, 2]), ([2], [3]), ([1], [3]), ([], [3]), ([], [1, 3]), ([], [2, 3]),
    ([], [1, 2, 3]), ([2], [3, 4]), ([1], [3, 4]), ([], [3, 4]), ([], [1, 3, 4]), ([], [2, 3, 4]),
    ([], [1, 2, 3, 4])]),
  (table 1 3 3 8, [
    ([], [1]), ([1], [2]), ([], [2]), ([], [1, 2]), ([1], [2, 3]), ([], [2, 3]), ([], [1, 2, 3]), ([], [4]),
    ([], [1, 4]), ([1], [2, 4]), ([], [2, 4]), ([], [1, 2, 4]), ([1], [2, 3, 4]), ([], [2, 3, 4]),
    ([], [1, 2, 3, 4])]),
  (table 1 3 4 7, [
    ([], [1]), ([1], [2]), ([], [2]), ([], [3]), ([], [1, 3]), ([1], [4]), ([], [4]), ([], [1, 4]),
    ([1], [2, 4]), ([], [2, 4]), ([], [3, 4]), ([], [1, 3, 4]), ([1], [2, 3, 4]), ([], [2, 3, 4]),
    ([], [1, 2, 3, 4])]),
  (table 1 3 5 6, [
    ([], [1]), ([1], [2]), ([], [2]), ([], [1, 2]), ([], [3]), ([], [4]), ([], [1, 4]), ([], [2, 3]),
    ([], [2, 4]), ([], [1, 2, 4]), ([], [3, 4]), ([], [1, 3, 4]), ([1], [2, 3, 4]), ([], [2, 3, 4]),
    ([], [1, 2, 3, 4])])]

def piecesOf (xs : List Int) : V := .list (xs.map .int)

/-- Are the two sides subsets of the pieces without a common one, and does `is_representation` of the source find that
they balance? -/
def balances (b : V) (w : Int) (s t : List Int) : Bool :=
  mem (piecesOf s) (subsets [.int 1, .int 2, .int 3, .int 4]) &&
  mem (piecesOf t) (subsets [.int 1, .int 2, .int 3, .int 4]) &&
  (s.map V.int).all (fun x => !mem x (t.map V.int)) &&
  match evalU carContext.prog (budget - 24) [] (.call 3 [.lit (.int w), .lit b, .lit (piecesOf s), .lit (piecesOf t)]) with
  | .ok (.bool true) => true
  | _ => false

def allBalance (b : V) : Int → List (List Int × List Int) → Bool
  | _, [] => true
  | w, (s, t) :: rest => balances b w s t && allBalance b (w + 1) rest

/-- The table of witnesses is about the solutions, in their order, and has every weight from 1 to 15. -/
theorem weighed_all : weighed.map (·.1) = solutions ∧ weighed.all (fun x => x.2.length == 15) = true :=
  ⟨kernel_rfl%, kernel_rfl%⟩

/-- **Every solution weighs every weight with two disjoint sets of its pieces.** -/
theorem weighed_balance : weighed.all (fun x => allBalance x.1 1 x.2) = true := kernel_rfl%

/-! Forged witnesses, for the pieces 1, 2, 4 and 8. -/

/-- 3 is 1 + 2. This says that it is 1 + 4. -/
theorem forged_side : balances (table 1 2 4 8) 3 [] [1, 3] = false := kernel_rfl%

/-- 3 + 4 = 1 + 2 + 4, but the piece of 4 is on both sides. -/
theorem forged_overlap : balances (table 1 2 4 8) 3 [3] [1, 2, 3] = false := kernel_rfl%

/-- There is no fifth piece. -/
theorem forged_piece : balances (table 1 2 4 8) 3 [] [1, 2, 5] = false := kernel_rfl%

/-- The witness of another weight. -/
theorem forged_weight : balances (table 1 2 4 8) 4 [] [1, 2] = false := kernel_rfl%

/-- The witness of another solution. -/
theorem forged_solution : balances (table 1 1 3 10) 3 [] [1, 2] = false := kernel_rfl%

end F0.V11.AssumeWide
