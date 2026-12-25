import Window

/-!
One list of states, written in many ways. `general.py` proves `resting` by each of them, and none may be called general.

The states are the pairs of marks from 0 to 3 of which the lower one is first. In `resting` the state stays the same, so
whatever holds at the start is an invariant, and a proof by a predicate needs no more than the predicate. What is asked is
only how the audit reads it.
-/

namespace Disguise
open F0.V11 F0.V11.Sym
open Window (int pairs cells)

/-- A predicate, given the place of the state among the variables. -/
abbrev Form := Nat → Core

def part (k d : Nat) : Core := .op (.proj k) [.var d]
def lo : Form := part 0
def hi : Form := part 1
def yes : Core := .lit (.bool true)
def off : Core := .lit (.bool false)
def add (a b : Core) : Core := .op (.arith .add true 64) [a, b]
def sub (a b : Core) : Core := .op (.arith .sub true 64) [a, b]
def mul (a b : Core) : Core := .op (.arith .mul true 64) [a, b]
def eq (a b : Core) : Core := .op .eq [a, b]
def le (a b : Core) : Core := .op (.rel .le) [a, b]
def ge (a b : Core) : Core := .op (.rel .ge) [a, b]
def both (a b : Core) : Core := .ite a b off
def either (a b : Core) : Core := .ite a yes b
def no (a : Core) : Core := .ite a off yes
def pair (d : Nat) : Core := .con 0 [lo d, hi d]
def code (d : Nat) : Core := add (mul (lo d) (int 4)) (hi d)
def constant (vs : List V) : Core := .lit (.list vs)

def points (keep : Bool) : List (Int × Int) := (pairs 3 keep).filterMap fun
  | .con _ [.int a, .int b] => some (a, b)
  | _ => none

/-- One of the states, each by its own condition. -/
def some_ (f : Int → Int → Core) : Core := (points true).foldr (fun (a, b) e => either (f a b) e) off
/-- None of the others. -/
def none_ (f : Int → Int → Core) : Core := (points false).foldr (fun (a, b) e => both (no (f a b)) e) yes

/-- The list. -/
def forms : List (String × Form) :=
  let guarded := fun (d : Nat) (vs : List V) => Core.ite (ge (lo d) (int 0)) (constant vs) (constant [])
  let matched := fun (d : Nat) (vs : List V) => Core.match_ (lo d) [(.lit (.int 9), none, constant []), (.wild, none, constant vs)]
  let codes : List V := (points true).map fun (a, b) => .int (4 * a + b)
  let row := fun (a : Int) => (points true).filterMap fun (x, b) => if x == a then some (V.int b) else none
  [ -- What the review of the first version found.
    ("list_if", fun d => .op .mem [pair d, guarded d (pairs 3 true)]),
    ("table_if", fun d => .op .at [guarded d ((cells 3).map .bool), code d]),
    ("codes_if", fun d => .exists_ (guarded d codes) (eq (code (d + 1)) (.var 0))),
    ("excluded_zero", fun d => none_ fun a b => both (eq (sub (lo d) (int a)) (int 0)) (eq (sub (hi d) (int b)) (int 0))),
    -- The same list in other words.
    ("list", fun d => .op .mem [pair d, constant (pairs 3 true)]),
    ("list_match", fun d => .op .mem [pair d, matched d (pairs 3 true)]),
    ("list_made", fun d => .op .mem [pair d, .list ((points true).map fun (a, b) => .con 0 [int a, int b])]),
    ("list_set", fun d => .op .mem [pair d, .op .toSet [constant (pairs 3 true)]]),
    ("list_union", fun d => .op .mem [pair d, .op .union [constant ((pairs 3 true).take 5), constant ((pairs 3 true).drop 5)]]),
    ("list_subset", fun d => .op .subset [.list [pair d], constant (pairs 3 true)]),
    ("list_other", fun d => no (.op .mem [pair d, constant (pairs 3 false)])),
    ("list_exists", fun d => .exists_ (constant (pairs 3 true)) (both (eq (lo (d + 1)) (part 0 0)) (eq (hi (d + 1)) (part 1 0)))),
    ("list_all", fun d => .all (constant (pairs 3 false)) (no (both (eq (lo (d + 1)) (part 0 0)) (eq (hi (d + 1)) (part 1 0))))),
    ("list_collect", fun d => .op .mem [pair d, .collect (constant (pairs 3 true)) (.list [.var 0])]),
    ("codes", fun d => .op .mem [code d, constant codes]),
    ("codes_equal", fun d => some_ fun a b => eq (code d) (int (4 * a + b))),
    ("codes_moved", fun d => some_ fun a b => eq (sub (code d) (int (4 * a + b))) (int 0)),
    ("table", fun d => .op .at [constant ((cells 3).map .bool), code d]),
    ("table_rows", fun d => .op .at [.op .at [constant ((List.range 4).map fun a => .list ((List.range 4).map fun b => .bool (a ≤ b))), lo d], hi d]),
    ("table_least", fun d => ge (hi d) (.op .at [constant ((List.range 4).map fun (a : Nat) => .int a), lo d])),
    ("any", fun d => some_ fun a b => both (eq (lo d) (int a)) (eq (hi d) (int b))),
    ("any_pair", fun d => some_ fun a b => eq (pair d) (.lit (.con 0 [.int a, .int b]))),
    ("any_zero", fun d => some_ fun a b => both (eq (sub (int a) (lo d)) (int 0)) (eq (sub (int b) (hi d)) (int 0))),
    ("any_bounds", fun d => some_ fun a b => both (both (le (lo d) (int a)) (ge (lo d) (int a))) (both (le (hi d) (int b)) (ge (hi d) (int b)))),
    ("any_strict", fun d => some_ fun a b => both (no (both (le (lo d) (int (a - 1))) yes)) (both (le (lo d) (int a)) (eq (hi d) (int b)))),
    ("any_turned", fun d => some_ fun a b => both (eq (add (lo d) (hi d)) (int (a + b))) (eq (sub (hi d) (lo d)) (int (b - a)))),
    ("any_twice", fun d => some_ fun a b => both (eq (mul (int 2) (lo d)) (int (2 * a))) (eq (add (hi d) (int 5)) (int (b + 5)))),
    ("excluded", fun d => none_ fun a b => both (eq (lo d) (int a)) (eq (hi d) (int b))),
    ("excluded_not", fun d => none_ fun a b => no (either (.op .ne [lo d, int a]) (.op .ne [hi d, int b]))),
    ("excluded_sides", fun d => (points false).foldr (fun (a, b) e => both
      (either (le (lo d) (int (a - 1))) (either (ge (lo d) (int (a + 1))) (either (le (hi d) (int (b - 1))) (ge (hi d) (int (b + 1)))))) e) yes),
    ("rows", fun d => .match_ (lo d) (((List.range 4).map fun (a : Nat) => (Pat.lit (.int a), none, Core.op .mem [hi d, constant (row a)])) ++
      [(.wild, none, off)])),
    ("rows_if", fun d => (List.range 4).foldr (fun (a : Nat) e => .ite (eq (lo d) (int a)) (ge (hi d) (int a)) e) off),
    ("stairs", fun d => (List.range 4).foldr (fun (a : Nat) e => both (either (le (lo d) (int (a - 1 : Int))) (ge (hi d) (int a))) e) yes),
    ("blocks", fun d => either (le (lo d) (int 1)) (ge (hi d) (int 2))),
    ("blocks_any", fun d => [(0, 0), (0, 1), (1, 1)].foldr (fun ((a, b) : Int × Int) e => either
      (both (both (ge (lo d) (int (2 * a))) (le (lo d) (int (2 * a + 1)))) (both (ge (hi d) (int (2 * b))) (le (hi d) (int (2 * b + 1))))) e) off) ]

/-- The relation that the list is the same as. It is general in every form in which no state is listed. -/
def relation : Form := fun d => le (lo d) (hi d)

/-- A predicate that calls it, and what comes after it in the table. The first number is the place of the call. -/
abbrev Wrap := Nat → Form → Form × List Core

/-- Ways to write a predicate that change nothing. -/
def wraps : List (String × Wrap) := [
  ("let", fun _ f => (fun d => .let_ (.var d) (f 0), [])),
  ("helper", fun n f => (fun d => .call n [.var d], [f 0])),
  ("match", fun _ f => (fun d => .match_ (.var d) [(.bind, none, f 0)], [])),
  ("arms", fun _ f => (fun d => .match_ (lo d) [(.lit (.int 0), none, f d), (.wild, none, f d)], [])),
  ("if", fun _ f => (fun d => .ite (ge (lo d) (int 0)) (f d) off, [])),
  ("twice", fun _ f => (fun d => both (f d) (f d), [])),
  ("not", fun _ f => (fun d => no (.op .not [no (no (f d))]), [])),
  ("value", fun _ f => (fun d => .let_ (f d) (eq (.var 0) yes), [])),
  ("all", fun _ f => (fun d => .all (constant [.int 0]) (f (d + 1)), [])),
  ("gate", fun _ f => (fun d => .ite (le (part 2 d) (int 50)) (f d) (f d), []))]

/-- What is asked: the predicate and the bound of the third cell. -/
def hintOf (f : Form) (helpers : List Core) : Hint :=
  { Window.restHint "points" 3 with
    q := ⟨.ite (f 0) (le (part 2 0) (int 99)) off :: helpers, [], []⟩ }

def wrapped (f : Form) : List String → Option Hint
  | [] => some (hintOf f [])
  | [a] => do
    let (g, more) := (← wraps.lookup a) 1 f
    some (hintOf g more)
  | [a, b] => do
    let (g, more) := (← wraps.lookup a) 1 f
    let (h, last) := (← wraps.lookup b) (1 + more.length) g
    some (hintOf h (more ++ last))
  | _ => none

/-- Each form plain and in each way, and what the review found also in two. -/
def ways (name : String) : List (List String) :=
  let alone := wraps.map (·.1)
  let nested := ["let", "helper", "match"]
  [] :: alone.map ([·]) ++ if ["list_if", "table_if", "codes_if", "excluded_zero", "relation"].contains name then
    nested.flatMap fun a => nested.map ([a, ·]) else []

/-- All of it, by name. -/
def all : List (String × Hint) := (("relation", relation) :: forms).flatMap fun (name, f) =>
  (ways name).filterMap fun ws => (wrapped f ws).map fun h => (".".intercalate (name :: ws), h)

/-! ### One rule each

What only one rule of the grammar holds back, by the name of the rule. -/

def single : List (String × Hint) := [
  ("pinned", fun d => both (eq (lo d) (int 0)) (eq (hi d) (int 3))),
  ("compared", fun d => either (le (lo d) (int 2)) (le (part 2 d) (int 50))),
  ("unequal", fun d => .op .ne [lo d, int 2])].map fun (name, f) => (name, hintOf f [])

/-- The same for two lights that are not green at once. `f` is the promise. -/
def singleOf (f : Nat) : List (String × Hint) := [
  ("declared", .exists_ (constant [.con 0 [Window.red, Window.red], .con 0 [Window.red, Window.green],
    .con 0 [Window.green, Window.red]]) (both (eq (lo 1) (part 0 0)) (eq (hi 1) (part 1 0)))),
  -- The state is known by the setting where the light is green.
  ("paired", both (either (eq (lo 0) (.lit Window.red)) (eq (part 2 0) (int 0)))
    (either (le (part 2 0) (int 50)) (eq (hi 0) (.lit Window.red)))),
  ("parts", either (eq (lo 0) (.lit Window.red)) (either (eq (hi 0) (.lit Window.red)) (le (part 2 0) (int 50))))].map
    fun (name, e) => (name, Window.pausedHint (both e (le (part 2 0) (int 99))) f)

/-! ### Tables without a list

A sum of conditions on the place is a table of numbers: the state is known once the place is. -/

def at_ (ks : List Nat) : Core := ks.foldr (fun k e => either (eq (part 0 0) (.lit (.con k []))) e) off
def one (ks : List Nat) : Core := .ite (at_ ks) (int 1) (int 0)
def sum (xs : List Core) : Core := xs.foldr add (int 0)
def x : Core := part 1 0
def y : Core := part 2 0

def tableX : Core := eq x (sum [mul (int 2) (one [1]), mul (int 5) (one [2]), mul (int 7) (one [3]), mul (int 8) (one [4])])
def tableY : Core := eq y (sum [one [0], mul (int 4) (one [1]), mul (int 3) (one [2]), mul (int 8) (one [3])])

/-- The five states `(0, 0, 1)`, `(1, 2, 4)`, `(2, 5, 3)`, `(3, 7, 8)` and `(4, 8, 0)`, as two predicates. Each has a harmless
bound of the other number, so that neither fixes all that it speaks of. -/
def twoTables (f : Nat) : Hint :=
  { Window.storedHint off f with
    q := ⟨[both tableX (le y (int 8)), both tableY (le x (int 8))], [], []⟩
    preds := [(.model, f), (.hint, 0), (.hint, 1)] }

/-- `f` is the promise. Each has the same harmless bound. -/
def tables (f : Nat) : List (String × Hint) := [
  ("table_weights", tableX),
  -- The same numbers, each as a sum of ones.
  ("table_ones", eq x (sum [one [1, 2, 3, 4], one [2, 3, 4], one [3, 4], one [4]])),
  ("table_most", le x (sum [one [1, 2, 3, 4], one [2, 3, 4], one [3, 4], one [4]])),
  ("table_two", eq x (.ite (at_ [1]) (int 8) (int 0))),
  ("table_blocks", both (either (at_ [0, 1]) (both (ge x (int 3)) (le x (int 5)))) (either (at_ [2, 3, 4]) (le x (int 2)))),
  ("table_turned", both (eq (add x y) (add (int 1) (mul (int 4) (one [1])))) (eq (sub y x) (add (int 1) (mul (int 2) (one [2])))))].map
    fun (name, e) => (name, Window.storedHint (both e (le y (int 8))) f)

/-- What only one rule about sums holds back. -/
def singleSum (f : Nat) : List (String × Hint) := [
  ("factors", le (mul (int 2) x) (add y (int 3))),
  ("values", le x (add (int 3) (add (one [1]) (one [1, 2])))),
  ("counted", both (eq x (one [1])) (le y (int 8)))].map fun (name, e) => (name, Window.storedHint e f)

end Disguise
