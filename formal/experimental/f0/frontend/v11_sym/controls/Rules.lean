import SymEdge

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

/-- What step properties run on. Variable 0 is the last argument, so the successor. 0: the state rises. 1: ten
over the rise is positive, which faults on a step that changes nothing. -/
def moves : Prog := ⟨[
  .op (.rel .lt) [.var 1, .var 0],
  .op (.rel .gt) [.op (.arith .div true 64) [int 10, sub (.var 0) (.var 1)], int 0]], [], []⟩

def T : Tables
  | .model => model
  | .hint => other
  | .steps => moves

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
/-- A single leaf has to prove the lookup for every possible input bit. -/
def tabulated (keys : List V) (other : Core) (mustHold : Bool := false) : Bool :=
  let value := Core.ite (.var 1) (.op .eq [.var 0, int 0]) other
  let result := Core.op .toMap [.collect (.lit (.list keys)) (.list [.con 0 [.var 0, value]])]
  let goal := fun (x : Ctx) (s : Sv) (_ : Unit) => match sGet x.cube [s, .val (.int 0)] with
    | .ok b => b.wanted x.cube (if mustHold then some true else none)
    | _ => false
  check T goal noHoles 64 (ctx [bools]) [] 64 [.cell 0] (.ret result) (.done ())

def many (n : Nat) : List V := (List.range n).map fun i => .int (Int.ofNat i)

/-- The pattern hides cell 0 and shows cell 1. Function 0 reads the first field of a pair. -/
def fields : Tables := fun _ => ⟨[.op (.rel .gt) [.op (.proj 0) [.var 0], int 0]], [], []⟩
def frame (a b : Dom) : Frame := ⟨.model, 0, [a, b], .con 0 [.cell 0, .cell 1],
  .move (.split 0) [.leaf (), .leaf (), .leaf ()], [], false⟩
def shown : Frame := frame ints .any
def pair (a b : Sv) : Sv := .con 0 [a, b]

/-- The step from `a` to `b` satisfies the properties at these places of `moves`, for the given reason. -/
def keeps (fs : List Nat) (a b : Sv) (k : Keep) (ds : List Dom := []) : Bool :=
  edgeGoal T (fs.map fun f => ⟨f, "p", f⟩) (ctx ds) (pair a b) (.leaf k)
def val (z : Int) : Sv := .val (.int z)

/-- The first field is a sequence. Check a local payload or compare it with the second field. -/
def history (bound : Core) : Tables := fun _ => ⟨[
  .let_ (int 0) (.all (.op .toSet [.op (.proj 0) [.var 1]])
    (.match_ (.var 0) [(.con 1 [.bind], none, .op (.rel .ge) [.var 0, bound]),
                       (.con 0 [], none, bool false)]))], [], []⟩

def preserved (bound : Core) (next : Sv) : Bool :=
  let seq := Sv.list [.con 1 [val 1]]
  Why.check (history bound) [] (ctx [] [] [says .model 0 (pair seq (val 0))])
    .model 0 true next (.hyp 0)

/-- Membership and payload both vary. A single hypothesis must cover every sequence. -/
def maskedHistory : Bool :=
  let slots := List.range 8
  let seq := Sv.pick (slots.map Bit.cell) (slots.map fun i => .con 1 [.cell (8 + i)])
  let ds := List.replicate 8 bools ++ List.replicate 8 Dom.int
  Why.check (history (int 0)) [] (ctx ds [] [says .model 0 (pair seq (val 0))])
    .model 0 true (pair seq (val 2)) (.hyp 0)

/-- The helper receives the state and a gate. The gate can be constant
or come from the field the step writes. A false member breaks the check. -/
def helperRead (gate : Core) (corrupt : Bool) : Bool :=
  let body := Core.ite (.var 0) (.all (.op (.proj 0) [.var 1]) (.var 0)) (bool false)
  let tables : Tables := fun _ => ⟨[.call 1 [.var 0, gate], body], [], []⟩
  let flags := Sv.list [.cell 0, .cell 1]
  let old := pair flags (.val (.bool true))
  let next := pair (if corrupt then .list [.val (.bool false)] else flags) (.val (.bool false))
  Why.check tables [] (ctx [bools, bools] [] [says .model 0 old]) .model 0 true next (.hyp 0)

/-- An integer from 1 to 3. -/
def oneToThree : List Atom := [⟨1, [(-1, 0)]⟩, ⟨-3, [(1, 0)]⟩]

/-- A constructor whose payload ranges from 1 to 3, shifted by a constant. -/
def slotFits (vs : List V) (tag : Nat := 1) (shift : Int := 0) : Bool :=
  let x := if shift == 0 then Sv.cell 0 else Sv.lin shift [(1, 0)]
  Cube.seats ⟨[.int], oneToThree⟩ [.con tag [x]] ⟨[.fin (.con 0 [] :: vs)], []⟩

/-- A cube of two counts with a fact that ties them. -/
def tied : Cube := ⟨[.int, .int], [⟨0, [(1, 0), (-1, 1)]⟩, ⟨0, [(-1, 0)]⟩, ⟨-5, [(1, 1)]⟩]⟩

/-- Cells 0 to 2 hold Booleans, cell 3 is unknown and cell 4 holds an integer. -/
def loose : Cube := ⟨[bools, bools, bools, .any, ints], []⟩
def disjointPair : Cube := ⟨[bools, bools, bools], [⟨-1, [(1, 0), (1, 1)]⟩]⟩
def subsetPair : Cube := ⟨[bools, bools, bools], [⟨0, [(1, 0), (-1, 1)]⟩]⟩
def emptyBits : Cube := ⟨[bools, bools], [⟨0, [(1, 0), (1, 1)]⟩]⟩
def nonemptyBits : Cube := ⟨[bools, bools], [⟨1, [(-1, 0), (-1, 1)]⟩]⟩
def items (zs : List Int) : List Sv := zs.map fun z => .val (.int z)
def exactly (zs : List Int) : Sv := .val (.list (zs.map .int))
/-- 1 is there if cell 0 says so, 2 if cell 1 does, and 3 is not. -/
def some12 : Sv := .pick [.cell 0, .cell 1, .lit false] (items [1, 2, 3])

/-- The expression evaluates to `want` in `c` with `env`. -/
def evals (c : Cube) (env : List Sv) (e : Core) (want : Sv) : Bool :=
  match sev model c 64 env e with
  | .ok s => c.equal s want
  | _ => false

/-- The operator is decided, and its result is this term. -/
def gives (o : Op) (ss : List Sv) (want : Sv) : Bool :=
  match sapply loose o ss with
  | .ok s => loose.equal s want
  | _ => false

/-- The operator asks for this cell first. -/
def asks (o : Op) (ss : List Sv) (i : Nat) : Bool :=
  match sapply loose o ss with
  | .need (.split j) => Nat.beq i j
  | _ => false

def decides (r : Sx Bool) (b : Bool) : Bool :=
  match r with
  | .ok a => beqBool a b
  | _ => false

/-- Room for two elements. Cells 0 and 1 say how many there are, cells 2 and 3 what they are. -/
def room : Sv := .pick [.cell 0, .cell 1] [.cell 2, .cell 3]
def holding (a b : Bool) (x y : Int) (zs : List Int) : Bool :=
  Cube.fits ⟨[], []⟩ [.val (.bool a), .val (.bool b), .val (.int x), .val (.int y)] room (exactly zs)

/-- Cells 0 and 1 hold an integer up to 2. The others say: cell 0 is one, it is two, cell 1 is two, cell 0 is one or two. -/
def asked : Cube := ⟨[ints, ints, .mark 0 [.int 1], .mark 0 [.int 2], .mark 1 [.int 2], .mark 0 [.int 1, .int 2]], []⟩
/-- Two cells that hold one or two, and which of these each holds. -/
def twice : Cube := ⟨[.fin [.int 1, .int 2], .fin [.int 1, .int 2],
  .mark 0 [.int 1], .mark 0 [.int 2], .mark 1 [.int 1], .mark 1 [.int 2]], []⟩

def turns (c : Cube) (o : Op) (ss : List Sv) (want : Sv) : Bool :=
  match sapply c o ss with
  | .ok s => c.equal s want
  | _ => false

def alike : Bit → Bit → Bool
  | .lit a, .lit b => beqBool a b
  | .cell i, .cell j => Nat.beq i j
  | .any is, .any js => zipAll Nat.beq is js
  | _, _ => false
/-- The set of the two cells of `twice` is one and two, each there if its bit is set. -/
def among (gs : List Bit) : Bool :=
  match sapply twice .toSet [.list [.cell 0, .cell 1]] with
  | .ok (.pick hs us) => zipAll alike hs gs && twice.equal (.list us) (exactly [1, 2])
  | _ => false

/-- What a comprehension over the one element 7 makes of this condition on cell 0, and what else it gives. -/
def sieve (cond : Core) (other : V) (want : Sv) (c : Cube := asked) : Bool :=
  match sev model c 64 [.cell 0] (.collect (.lit (.list [.int 7])) (.ite cond (.list [.var 0]) (.lit other))) with
  | .ok s => c.equal s want
  | _ => false
def isOne : Core := .op .mem [.var 1, .lit (.list [.int 1])]

/-- These cases decide whether cell 0 is one or two. -/
def tells (t : Case Unit) : Bool :=
  Case.check T (fun x _ => known x.cube (sapply x.cube .mem [.cell 0, exactly [1, 2]])) 64 ⟨asked, []⟩ t

/-- These values are an assignment of `asked`. -/
def seated (a b : Int) (marks : List Bool) : Bool :=
  Cube.seats ⟨[], []⟩ ([val a, val b] ++ marks.map fun m => .val (.bool m)) asked

/-- The frame `shown`, with only the cases above zero. -/
def above (facts : List Atom) : Frame :=
  { shown with tree := .move (.split 0) [.move (.absurd [1]) [], .leaf (), .leaf ()], facts }
def positiveCell : List Atom := [⟨1, [(-1, 0)]⟩]

/-- Cells 0 and 1 are the ends of a range. The facts can make cell 2 the half of their sum. -/
def ends (facts : List Atom) : Cube := ⟨[.int, .int, .int], facts⟩
/-- The expression has this term as its value, in which variables 0 and 1 are the ends. -/
def yields (facts : List Atom) (e : Core) (want : Sv) : Bool :=
  match sev model (ends facts) 64 [.cell 0, .cell 1] e with
  | .ok s => (ends facts).equal s want
  | _ => false
def faults (facts : List Atom) (e : Core) : Bool :=
  match sev model (ends facts) 64 [.cell 0, .cell 1] e with
  | .fault => true
  | _ => false
def half (a : Core) (by_ : Int := 2) : Core := .op (.arith .div true 64) [a, int by_]
def third : Core := .op .at [.lit (.list [.int 7, .int 8, .int 9]), .var 0]
def span (inclusive : Bool := true) : Core := .op (.range inclusive) [.var 0, .var 1]
def is5 : Core := .op .eq [.var 0, int 5]
def upTo (z : Int) : Core := .op (.rel .le) [.var 0, int z]
def tenOver : Core := .op (.rel .gt) [.op (.arith .div true 64) [int 10, .var 0], int 0]

/-- Whatever integer is picked from the range between cells 0 and 1, the body is true of it, by this certificate. In the body
variable 0 is the pick, and 1 and 2 are the ends. -/
def picked (facts : List Atom) (body : Core) (t : Cert Unit) (inclusive : Bool := true) (fuel : Nat := 64)
    (ds : List Dom := [.int, .int]) (env : List Sv := [.cell 0, .cell 1]) (d : Core := span inclusive) : Bool :=
  check T (fun x s _ => known x.cube (.ok s)) noHoles 64 (ctx ds facts) [] fuel env (.any d (.ret body)) t
def rel (o : Rel) (a b : Core) : Core := .op (.rel o) [a, b]

/-- Bind the minimum and check what the continuation says about it. -/
def minimum (body : Core) (kids : List (Cert Unit)) (args : List Core := [.var 0, .var 1])
    (fuel : Nat := 64) : Bool :=
  check T (fun x s _ => match s.known x.cube with | some (.bool true) => true | _ => false)
    noHoles 64 (ctx [.int, .int]) [] fuel [.cell 0, .cell 1]
    (.let_ (.op .min [.op .toSet [.list args]]) (.ret body)) (.any kids)

/-- Bind the maximum and check what the continuation says about it. -/
def maximum (body : Core) (kids : List (Cert Unit)) (args : List Core := [.var 0, .var 1])
    (fuel : Nat := 64) : Bool :=
  check T (fun x s _ => match s.known x.cube with | some (.bool true) => true | _ => false)
    noHoles 64 (ctx [.int, .int]) [] fuel [.cell 0, .cell 1]
    (.let_ (.op .max [.op .toSet [.list args]]) (.ret body)) (.any kids)

/-- This pick is an integer of the range between cells 0 and 1. -/
def takes (facts : List Atom) (p : Pick) (inclusive : Bool := true) : Bool :=
  (follow model ⟨[.int, .int], facts⟩ 64 [] 64 [.cell 0, .cell 1] (.any (span inclusive) (.ret (.var 0))) [p]).isSome
/-- Cell 0 is at most cell 1, with this many integers between them at least. -/
def apart (k : Int) : List Atom := [⟨k, [(1, 0), (-1, 1)]⟩]

/-- 0: the sorted sequences of 1, 2 and 3 up to this length. 1: a sequence is sorted. 2: it rises everywhere. -/
def growing : Prog := ⟨[
  .ite (.op .eq [.var 0, int 1]) (.op .toSet [.collect (.lit (.list (many 4).tail)) (.list [.list [.var 0]])])
    (.let_ (.call 0 [sub (.var 0) (int 1)]) (.op .union [.var 0, .op .toSet [.collect (.var 0)
      (.collect (.lit (.list (many 4).tail)) (.ite (.op (.rel .le) [.op .at [.var 1, sub (.op .len [.var 1]) (int 1)], .var 0])
        (.list [.op .push [.var 1, .var 0]]) (.lit (.list []))))]])),
  .all (.op (.range false) [int 1, .op .len [.var 0]])
    (.op (.rel .le) [.op .at [.var 1, sub (.var 0) (int 1)], .op .at [.var 1, .var 0]]),
  .all (.op (.range false) [int 1, .op .len [.var 0]])
    (.op (.rel .lt) [.op .at [.var 1, sub (.var 0) (int 1)], .op .at [.var 1, .var 0]])], [], []⟩

def kinds (n : Int) (fuel : Nat := 64) : Nat :=
  match cover growing 64 ⟨[], []⟩ [] fuel [] (.call 0 [int n]) with
  | some k => k.fams.length
  | none => 0
/-- Kind `i` of the sequences up to length 3 has this one. -/
def ofKind (i : Nat) (zs : List Int) : Bool :=
  match cover growing 64 ⟨[], []⟩ [] 64 [] (.call 0 [int 3]) with
  | some k => match nth k.fams i with
    | some f => let σ := items zs
      Cube.seats ⟨[], []⟩ σ f.cube && Cube.fits ⟨[], []⟩ σ f.term (exactly zs)
    | none => false
  | none => false
/-- Every sequence up to length 3 satisfies function `f`, by these certificates. -/
def covers (f : Nat) (kids : List (Cert Unit)) (ds : List Dom := []) : Bool :=
  check (fun _ => growing) (fun x s _ => known x.cube (sev growing x.cube 64 [s] (.call f [.var 0]))) noHoles
    64 (ctx ds) [] 64 [] (.any (.call 0 [int 3]) (.ret (.var 0))) (.cover kids)
def reaches (i : Nat) (zs : List Int) : Bool :=
  match follow growing ⟨[], []⟩ 64 [] 64 [] (.any (.call 0 [int 3]) (.ret (.var 0))) [.member i] with
  | some s => Cube.equal ⟨[], []⟩ s (exactly zs)
  | none => false

end Rules
