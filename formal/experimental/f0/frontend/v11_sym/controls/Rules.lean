import SymInduct

/-!
Small programs for the controls of single rules. Function indices matter here: a control often
differs from an accepted check only in one of them.
-/

namespace Rules
open F0.V11 F0.V11.Sym

def top : Int := 9223372036854775807
def add (a b : Core) : Core := .op (.arith .add true 64) [a, b]
def sub (a b : Core) : Core := .op (.arith .sub true 64) [a, b]
def int (z : Int) : Core := .lit (.int z)
def bool (b : Bool) : Core := .lit (.bool b)

/-- 0: the state is positive. 1: ten over the state is above one, which faults at zero.
2: 1, asked only where 0 holds, as `iinv` of the bakery asks for tickets. 3: the state itself. -/
def model : Prog := ⟨[
  .op (.rel .gt) [.var 0, int 0],
  .op (.rel .gt) [.op (.arith .div true 64) [int 10, .var 0], int 1],
  .ite (.call 0 [.var 0]) (.call 1 [.var 0]) (bool false),
  .var 0], [], []⟩

/-- Function 0 of the hint is not function 0 of the model. -/
def other : Prog := ⟨[.op (.rel .lt) [.var 0, int 0]], [], []⟩

def T : Tables
  | .model => model
  | .hint => other

def ints : Dom := .fin [.int 0, .int 1, .int 2]
def bools : Dom := .fin [.bool true, .bool false]
def ctx (ds : List Dom) (facts : List Atom := []) (hs : List Hyp := []) : Ctx := ⟨⟨ds, facts⟩, hs⟩
def says (tb : Table) (f : Nat) (s : Sv) : Hyp := testHyp tb f true s

/-- A leaf for each value of a cell. -/
def each2 (i : Nat) : Total := .move (.split i) [.leaf, .leaf]
def each3 (i : Nat) : Total := .move (.split i) [.leaf, .leaf, .leaf]

/-- The guarded call. At zero the condition is false, so the call is never reached. -/
def guarded : Total := .call (.cond (each3 0)
  (.move (.split 0) [.move (.vacuous 0) [], .leaf, .leaf]) .leaf)

/-- A goal for actions: the state satisfies function 0 of the model, for the given reason. -/
def positive : Ctx → Sv → Why → Bool := fun x s w => w.check T [] x .model 0 true s

def runs (x : Ctx) (env : List Sv) (a : Act) (t : Cert Why) (hole : Holes := noHoles) : Bool :=
  check T positive hole 64 x [] 64 env a t

/-- Holes filled by `subs`. Of the groups from `a` up to `b`, the parts from `p` up to `q` are checked. -/
def fills (subs : Subs Why) (a b : Nat) (p : Nat := 0) (q : Nat := 9) : Holes := filled T positive subs a b p q

/-- Two branches. Only the first has a guard. -/
def forked : Act := .arms [.require (.call 0 [.var 0]) (.ret (.var 0)), .ret (.var 0)]
def first : Cert Why := .guard (.call (each3 0)) (.done (.hyp 0))

def maps (ks vs : List V) : Act := .any (.op .maps [.lit (.list ks), .lit (.list vs)]) (.ret (int 1))
def many (n : Nat) : List V := (List.range n).map fun i => .int (Int.ofNat i)

/-- The pattern hides cell 0 and shows cell 1. Function 0 reads the first field of a pair. -/
def fields : Tables := fun _ => ⟨[.op (.rel .gt) [.op (.proj 0) [.var 0], int 0]], [], []⟩
def frame (a b : Dom) : Frame := ⟨.model, 0, [a, b], .con 0 [.cell 0, .cell 1],
  .move (.split 0) [.leaf (), .leaf (), .leaf ()]⟩
def shown : Frame := frame ints .any
def pair (a b : Sv) : Sv := .con 0 [a, b]

/-- A cube of two counts with a fact that ties them. -/
def tied : Cube := ⟨[.int, .int], [⟨0, [(1, 0), (-1, 1)]⟩, ⟨0, [(-1, 0)]⟩, ⟨-5, [(1, 1)]⟩]⟩

end Rules
