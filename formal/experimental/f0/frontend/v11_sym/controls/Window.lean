import SymRefine

/-!
Certificates of `window.spock` that go through its states one by one, each in another disguise. The kernel accepts all of
them, because the claims are true. `general.py` asks the audit about each, and about the proofs by the relation itself,
which the writer finds.

Cell 0 is the lower mark and 1 the upper one. Cell 2 is what `More` says.
-/

namespace Window
open F0.V11 F0.V11.Sym

/-!
How the reachable states get into the proof:

- `nested`: the relation itself, but each case splits both marks, one split above the holes and one in the pieces.
- `points`: a predicate that lists the states.
- `excluded`: a predicate that excludes each of the other states.
- `table`: a predicate that looks up the number `lo * (max + 1) + hi` in a table.
- `bits`: a predicate that asks for one bit of a number.
- `codes`: a quantifier over the states, each written as a number.
- `strange`: a choice from one number, which is harmless and on no reviewed rule.

What the state has besides the two marks:

- `none`: nothing.
- `free`: a counter that no promise speaks of.
- `bounded`: a counter with a promise of its own.
- `joined`: a counter whose bound is part of the one promise.
- `fuel`: what the upper mark uses up when it moves, 3 of it.
- `gate`: a setting that the upper mark is allowed to move by. It never changes, and no guard fixes it.
- `bolts`: two of those, the second in cell 3. -/

section
variable (way more : String) (max : Nat)

def extra : Bool := more != "none"
def both : Bool := more == "bolts"
def most : Int := if more = "fuel" then 3 else 99

def lits (n : Nat) : List V := (List.range n).map fun (i : Nat) => .int i
def num (i : Nat) : Sv := .val (.int i)
def ordered (a b : Nat) : Bool := a ≤ b

def pairs (keep : Bool) : List V := ((List.range (max + 1)).flatMap fun a => ((List.range (max + 1)).filter fun b =>
  ordered a b == keep).map fun (b : Nat) => V.con 0 [.int a, .int b])

def lo : Core := .op (.proj 0) [.var 0]
def hi : Core := .op (.proj 1) [.var 0]
def int (z : Int) : Core := .lit (.int z)
def code : Core := .op (.arith .add true 64) [.op (.arith .mul true 64) [lo, int (max + 1)], hi]
def cells : List Bool := (List.range ((max + 1) * (max + 1))).map fun n => ordered (n / (max + 1)) (n % (max + 1))

def listed : Core := match way with
  | "nested" => .lit (.bool true)
  | "points" => .op .mem [.con 0 [lo, hi], .lit (.list (pairs max true))]
  | "excluded" => (pairs max false).foldr (fun v e => match v with
      | .con _ [a, b] => .ite (.ite (.op .eq [lo, .lit a]) (.op .eq [hi, .lit b]) (.lit (.bool false))) (.lit (.bool false)) e
      | _ => e) (.lit (.bool true))
  | "table" => .op .at [.lit (.list ((cells max).map .bool)), code max]
  | "bits" =>
    let word := ((cells max).zipIdx.foldl (fun n (b, i) => if b then n + 2 ^ i else n) 0 : Nat)
    let all := (cells max).zipIdx.foldr (fun (_, i) e => .ite (.op .eq [code max, int i])
      (.op .eq [.op (.arith .rem true 64) [.op (.arith .div true 64) [int word, int (2 ^ i : Nat)], int 2], int 1]) e)
      (.lit (.bool false))
    all
  | "strange" => .op (.rel .le) [.choose (.lit (.list [.int 0])) (.lit (.bool true)), lo]
  | "codes" => .exists_ (.lit (.list ((cells max).zipIdx.filterMap fun (b, i) => if b then some (.int i) else none)))
      (.op .eq [.op (.arith .add true 64) [.op (.arith .mul true 64) [.op (.proj 0) [.var 1], int (max + 1)],
        .op (.proj 1) [.var 1]], .var 0])
  | _ => .unused

def hint : Hint where
  shape := .con 0 ([.cell 0, .cell 1] ++ (if extra more then [.cell 2] else []) ++ if both more then [.cell 3] else [])
  cube := ⟨[.fin (lits (max + 1)), .fin (lits (max + 1))] ++ (if extra more then [.int] else []) ++
      (if both more then [.int] else []),
    (if way = "nested" then [⟨0, [(1, 0), (-1, 1)]⟩] else []) ++
      (if extra more then [⟨0, [(-1, 2)]⟩, ⟨-most more, [(1, 2)]⟩] else []) ++
      if both more then [⟨0, [(-1, 3)]⟩, ⟨-99, [(1, 3)]⟩] else []⟩
  q := ⟨[listed way max], [], []⟩
  preds := if way = "nested" then [] else [(.hint, 0)]

def dead : Move := if way = "nested" then .absurd [1] else .vacuous 0

def land (a b : Nat) (p : Sv) (bolt : Sv := .cell 3) : Cert Landing := .done (.leaf (.keep []
  ([num a, num b] ++ (if extra more then [p] else []) ++ if both more then [bolt] else [])
  (if way = "nested" then [] else [.case (.leaf ())])))

def opens (a b : Nat) : Cert Landing :=
  if max ≤ b then .off else match more with
    | "fuel" => .move (.ask ⟨1, [(-1, 2)]⟩) [land way more a (b + 1) (.lin (-1) [(1, 2)]), .off]
    | "gate" => .move (.ask ⟨-49, [(1, 2)]⟩) [land way more a (b + 1) (.cell 2), .off]
    | "bolts" => .move (.ask ⟨-49, [(1, 2)]⟩) [.move (.ask ⟨-49, [(1, 3)]⟩) [land way more a (b + 1) (.cell 2), .off], .off]
    | _ => land way more a (b + 1) (.cell 2)

def branches (a b : Nat) : Cert Landing := .arms ([opens way more max a b,
    if a < b then land way more (a + 1) b (.cell 2) else .off] ++ match more with
  | "free" | "bounded" | "joined" =>
    [.move (.ask ⟨-98, [(1, 2)]⟩) [land way more a b (.lin 1 [(1, 2)]), land way more a b (num 0)]]
  | _ => [])

def part (a : Nat) : Cert Landing := .move (.split 1) ((List.range (max + 1)).map fun b =>
  if ordered a b then branches way more max a b else .move (dead way) [])

def start : Cert Landing := land way more 0 0 (num (if more = "fuel" then 3 else 0)) (num 0)

/-- The marks are in order. If the lower one is 0, nobody has to ask for the other one. -/
def inOrder : Case Unit := if way = "nested" then .leaf () else .move (.split 0) ((List.range (max + 1)).map fun a =>
  if a = 0 then .leaf () else .move (.split 1) ((List.range (max + 1)).map fun b =>
    if ordered a b then .leaf () else .move (dead way) []))

def step : StepCert where
  frames := []
  run := .move (.split 0) ((List.range (max + 1)).map .hole)
  subs := (List.range (max + 1)).map fun a => (part way more max a, [])
  own := .arms ([.done (.leaf (.range (.leaf ()))), .done (.leaf (.live (.leaf (.pick [])))),
    .done (.leaf (.inv (.case (inOrder way max))))] ++ match more with
      | "bounded" | "fuel" | "gate" | "bolts" => [.done (.leaf (.inv (.case (.leaf ()))))]
      | _ => [])

/-! ### Predicates alone

In `Resting` no case is needed: the state is the one that the predicate held of, and the facts of the skeleton give the
promise. The predicate also speaks of the third cell. So only its form can be held against it. -/

def restHint : Hint where
  shape := .con 0 [.cell 0, .cell 1, .cell 2]
  cube := ⟨[.fin (lits (max + 1)), .fin (lits (max + 1)), .int],
    [⟨0, [(1, 0), (-1, 1)]⟩, ⟨0, [(-1, 2)]⟩, ⟨-99, [(1, 2)]⟩]⟩
  q := ⟨[.ite (listed way max) (.op (.rel .le) [.op (.proj 2) [.var 0], int 99]) (.lit (.bool false))], [], []⟩
  preds := if way = "nested" then [] else [(.hint, 0)]

def restStart : Cert Landing :=
  .done (.leaf (.keep [] [num 0, num max, num 0] (if way = "nested" then [] else [.case (.leaf ())])))

def restOwn : Cert (Case Own) := .arms [.done (.leaf (.range (.leaf ()))), .done (.leaf (.live (.leaf (.pick [])))),
  .done (.leaf (.inv (.case (.leaf ())))), .done (.leaf (.inv (.case (.leaf ()))))]

def restStep : StepCert where
  frames := []
  run := .done (.leaf (.keep [] [.cell 0, .cell 1, .cell 2] (if way = "nested" then [] else [.hyp 0])))
  own := restOwn

/-! ### A skeleton that is a list of states -/

def states : List V := ((List.range (max + 1)).flatMap fun a => ((List.range (max + 1)).filter fun b =>
  ordered a b).map fun (b : Nat) => V.con 0 [.int a, .int b, .int 0])

def listHint : Hint where
  shape := .cell 0
  cube := ⟨[.fin (states max)], []⟩
  q := ⟨[], [], []⟩
  preds := []

def listStart : Cert Landing := .done (.leaf (.keep [] [.val (.con 0 [.int 0, .int max, .int 0])] []))

def listStep : StepCert where
  frames := []
  run := .move (.split 0) ((states max).map fun s => .done (.leaf (.keep [] [.val s] [])))
  own := .move (.split 0) ((states max).map fun _ => restOwn)

end

/-! ### Marks in blocks

The hint keeps the promise as it is and nothing else about the order of the marks. Each case knows the block of both, so
most pairs of blocks need no more than that, and the promise is only asked for where a block meets itself. This is for
the states with two settings. -/

section
variable (width most : Nat)

/-- Function `f` of the model is the promise. -/
def blocksHint (f : Nat) : Hint where
  shape := .con 0 [.cell 0, .cell 1, .cell 2, .cell 3]
  cube := ⟨[.int, .int, .int, .int],
    [⟨0, [(-1, 0)]⟩, ⟨-(most : Int), [(1, 0)]⟩, ⟨0, [(-1, 1)]⟩, ⟨-(most : Int), [(1, 1)]⟩, ⟨0, [(-1, 2)]⟩,
      ⟨-99, [(1, 2)]⟩, ⟨0, [(-1, 3)]⟩, ⟨-99, [(1, 3)]⟩]⟩
  q := ⟨[], [], []⟩
  preds := [(.model, f)]

/-- The facts of which some, up to three, cannot all hold. -/
def clash (c : Cube) : Option (List Nat) :=
  let n := c.facts.length
  let one := fun (is : List Nat) => (List.range n).map fun i => if is.contains i then 1 else 0
  let pairs := (List.range n).flatMap fun i => (List.range i).map fun j => [i, j]
  ((pairs ++ pairs.flatMap fun is => (List.range n).map (· :: is)).map one).find? c.refutes

/-- A question about something that the case already knows, or that the promise says. -/
def known (c : Cube) (a : Atom) (go : Cube → Cert Landing) : Cert Landing :=
  if c.entails a then go c else .move (.ask a) [go (c.know a), .move (((clash (c.know a.neg)).map .absurd).getD (.vacuous 0)) []]

/-- A question that a guard asks. -/
def asks (c : Cube) (a : Atom) (go : Cube → Cert Landing) : Cert Landing :=
  if c.entails a then go c else if c.entails a.neg then .off else .move (.ask a) [((clash (c.know a)).map fun ws => .move (.absurd ws) []).getD (go (c.know a)),
    ((clash (c.know a.neg)).map fun ws => .move (.absurd ws) []).getD .off]

def blocksLand (a b : Sv) (gate : Sv := .cell 2) (bolt : Sv := .cell 3) : Cert Landing :=
  .done (.leaf (.keep [] [a, b, gate, bolt] [.case (.leaf ())]))

def blocksStart : Cert Landing := blocksLand (num 0) (num 0) (num 0) (num 0)

/-- One case for each block of cell `i`. -/
def inBlocks (i : Nat) (c : Cube) (go : Cube → Cert Landing) : Cert Landing :=
  cut c ((List.range (most + 1)).filter fun a => a % width == 0)
where
  cut (c : Cube) : List Nat → Cert Landing
    | [] => .off
    | [_] => go c
    | a :: as =>
      let atom : Atom := ⟨1 - (a + width : Int), [(1, i)]⟩
      .move (.ask atom) [go (c.know atom), cut (c.know atom.neg) as]

def inBlock (c : Cube) : Cert Landing :=
  -- The promise fails where the block of the upper mark is below that of the lower one.
  if (clash (c.know ⟨0, [(1, 0), (-1, 1)]⟩)).isSome then .move (.vacuous 0) [] else .arms [
    asks c ⟨1 - (most : Int), [(1, 1)]⟩ fun c => asks c ⟨-49, [(1, 2)]⟩ fun c => asks c ⟨-49, [(1, 3)]⟩ fun c =>
      known c ⟨-1, [(1, 0), (-1, 1)]⟩ fun _ => blocksLand (.cell 0) (.lin 1 [(1, 1)]),
    asks c ⟨1, [(1, 0), (-1, 1)]⟩ fun c =>
      known c ⟨1 - (most : Int), [(1, 0)]⟩ fun _ => blocksLand (.lin 1 [(1, 0)]) (.cell 1)]

def blocksStep : StepCert where
  frames := []
  run := inBlocks width most 0 (blocksHint most 0).cube fun c => inBlocks width most 1 c (inBlock most)
  own := .arms [.done (.leaf (.range (.leaf ()))), .done (.leaf (.live (.leaf (.pick [])))),
    .done (.leaf (.inv (.hyp 0))), .done (.leaf (.inv (.case (.leaf ()))))]

/-- The marks stay open, and their distance is taken value by value. Each case still answers the guard of `close`. -/
def placesStep (cuts : List Nat) : StepCert :=
  { blocksStep width most with run := cut (blocksHint most 0).cube cuts }
where
  cut (c : Cube) : List Nat → Cert Landing
    | [] => inBlock most c
    | n :: ns =>
      let atom : Atom := ⟨n, [(1, 0), (-1, 1)]⟩
      .move (.ask atom) [inBlock most (c.know atom), cut (c.know atom.neg) ns]

end

/-! ### Frames that go through the states

The frames of a certificate are checked whether something uses them or not. -/

/-- Every pair of marks, for the promise that they are in order, which is function `f` of the model. -/
def pairsFrame (f : Nat) : Frame where
  table := .model
  f
  doms := [.fin (lits 4), .fin (lits 4), .any]
  pat := .con 0 [.cell 0, .cell 1, .cell 2]
  tree := .move (.split 0) ((List.range 4).map fun a =>
    if a = 0 then .leaf () else .move (.split 1) ((List.range 4).map fun _ => .leaf ()))

/-- The lower mark is known here, so the skeleton has fewer open cells than the frame below. -/
def lowHint : Hint where
  shape := .con 0 [.cell 0, .cell 1, .cell 2]
  cube := ⟨[.int, .int, .int], [⟨0, [(-1, 0)]⟩, ⟨0, [(1, 0)]⟩, ⟨0, [(1, 0), (-1, 1)]⟩, ⟨-3, [(1, 1)]⟩, ⟨0, [(-1, 2)]⟩, ⟨-99, [(1, 2)]⟩]⟩
  q := ⟨[], [], []⟩
  preds := []

/-- The setting in blocks of ten, for its bounds, which are function `f` of the model. -/
def shiftedStep (f : Nat) : StepCert where
  frames := [{
    table := .model
    f
    doms := [.int, .int, .int]
    pat := .con 0 [.cell 0, .cell 1, .cell 2]
    tree := .move (.ask ⟨0, [(-1, 2)]⟩) [
      (List.range 10).foldr (fun (n : Nat) t => .move (.ask ⟨-(10 * n + 9 : Int), [(1, 2)]⟩) [.leaf (), t]) (.leaf ()), .leaf ()] }]
  run := .done (.leaf (.keep [] [.cell 0, .cell 1, .cell 2] []))
  own := restOwn

/-! ### What the source reads and picks -/

/-- Every pair of numbers, where no promise reads either. -/
def wheelsHint : Hint where
  shape := .con 0 [.cell 0, .cell 1]
  cube := ⟨[.fin (lits 10), .fin (lits 10)], []⟩
  q := ⟨[], [], []⟩
  preds := []

def wheelsStart : Cert Landing := .done (.leaf (.keep [] [num 1, num 0] []))

def wheelsStep : StepCert where
  frames := []
  run := .move (.split 0) ((List.range 10).map fun a =>
    if a = 0 then .done (.leaf (.keep [] [.cell 1, .cell 1] [])) else .move (.split 1) ((List.range 10).map fun b =>
      .done (.leaf (.keep [] [num b, num ((a + b) % 10)] []))))
  own := .arms [.done (.leaf (.range (.leaf ()))),
    .done (.leaf (.live (.move (.split 0) ((List.range 10).map fun a =>
      if a = 0 then .leaf (.pick []) else .move (.split 1) ((List.range 10).map fun _ => .leaf (.pick [])))))),
    .done (.leaf (.inv (.case (.leaf ()))))]

def drawnHint : Hint where
  shape := .con 0 [.cell 0, .cell 1]
  cube := ⟨[.int, .int], [⟨0, [(-1, 0)]⟩, ⟨-99, [(1, 0)]⟩, ⟨0, [(-1, 1)]⟩, ⟨-99, [(1, 1)]⟩]⟩
  q := ⟨[], [], []⟩
  preds := []

def drawnStart : Cert Landing := .done (.leaf (.keep [] [num 0, num 0] []))

def drawnLand (level : Sv) : Cert Landing := .done (.leaf (.keep [] [level, .cell 1] []))

def drawnOwn : Cert (Case Own) := .arms [.done (.leaf (.range (.leaf ()))), .done (.leaf (.live (.leaf (.pick [])))),
  .done (.leaf (.inv (.case (.leaf ())))), .done (.leaf (.inv (.case (.leaf ()))))]

/-- One case for each number that a step can pick. -/
def drawnOne : StepCert := { frames := [], run := .any ((List.range 100).map fun n => drawnLand (num n)), own := drawnOwn }

/-- One case for each block of ten of them. -/
def drawnBlocks : StepCert where
  frames := []
  run := .fresh ((List.range 9).foldr
    (fun (n : Nat) t => .move (.ask ⟨-(10 * n + 9 : Int), [(1, 2)]⟩) [drawnLand (.cell 2), t]) (drawnLand (.cell 2)))
  own := drawnOwn

/-! ### Starts that are tried one by one

`started` and `started_ends` pick the upper mark that they start with, and the writer takes it as one unknown. -/

def startsLand (hi : Sv) : Cert Landing := .done (.leaf (.keep [] [num 0, hi] []))

/-- One case for each number that the start can pick. -/
def startsListed (his : List Nat) : Cert Landing := .any (his.map fun n => startsLand (num n))

/-- The same by kinds of element, each of which has one number. -/
def startsCovered (his : List Nat) : Cert Landing := .cover (his.map fun n => startsLand (num n))

/-- One case for each half of the numbers, which is one unknown. -/
def startsPairs : Cert Landing := .cover [startsLand (.cell 0), startsLand (.cell 0)]

/-- One unknown, which is then split into its `n` values. -/
def startsSplit (n : Nat) : Cert Landing :=
  .fresh (.move (.split 0) ((List.range n).map fun _ => startsLand (.cell 0)))

/-! ### Lights: a full split of cells that are no numbers -/

def red : V := .con 0 []
def green : V := .con 1 []

section
-- Whether there is a counter, as in `Lamps` and `Signs`.
variable (counted : Bool)

/-- Hypothesis 0 is the promise itself, function `f` of the model. -/
def lightsHint (f : Nat) : Hint where
  shape := .con 0 ([.cell 0, .cell 1] ++ if counted then [.cell 2] else [])
  cube := ⟨[.fin [red, green], .fin [red, green]] ++ (if counted then [.int] else []),
    if counted then [⟨0, [(-1, 2)]⟩, ⟨-99, [(1, 2)]⟩] else []⟩
  q := ⟨[], [], []⟩
  preds := [(.model, f)]

def lightsLand (a b : Sv) (count : Sv := .cell 2) : Cert Landing :=
  .done (.leaf (.keep [] ([a, b] ++ if counted then [count] else []) [.case (.leaf ())]))

def lightsStart : Cert Landing := lightsLand counted (.val red) (.val red) (num 0)

/-- `promises` counts the invariants. -/
def lightsOwn (promises : Nat) : Cert (Case Own) := .arms ([.done (.leaf (.range (.leaf ()))), .done (.leaf (.live (.leaf (.pick [])))),
  .done (.leaf (.inv (.hyp 0)))] ++ if promises = 2 then [.done (.leaf (.inv (.case (.leaf ()))))] else [])

/-- Each branch knows both lights, though a guard asks for one of them. -/
def lightsBoth (a b : V) (aRed bRed : Bool) : Cert Landing := .arms [
  if bRed then lightsLand counted (.val green) (.val b) else .off,
  if aRed then lightsLand counted (.val a) (.val green) else .off,
  lightsLand counted (.val red) (.val b), lightsLand counted (.val a) (.val red)]

def lightsNested (promises : Nat) : StepCert where
  frames := []
  run := .move (.split 0) [
    .move (.split 1) [lightsBoth counted red red true true, lightsBoth counted red green true false],
    .move (.split 1) [lightsBoth counted green red false true, .move (.vacuous 0) []]]
  own := lightsOwn promises

end

/-- One case for each light that `dimmed_lit` can start with. The light and the count are the whole state. -/
def dimmedListed : Cert Landing := .any ([red, green].map fun v => .done (.leaf (.keep [] [.val v, num 0] [.case (.leaf ())])))

/-! ### Cases in what is proved of a start

The start stays one unknown for each value that it picks, and the cases are in the reason that the promise holds of it,
which is function `f` of the model. The step changes nothing. -/

def shelves : List V := (List.range 5).map fun i => .con i []

def postedHint (f : Nat) : Hint where
  shape := .con 0 [.cell 0, .cell 1, .cell 2, .cell 3, .cell 4]
  cube := ⟨[.fin [red, green], .fin [red, green], .fin shelves, .int, .int],
    [⟨0, [(-1, 3)]⟩, ⟨-9, [(1, 3)]⟩, ⟨0, [(-1, 4)]⟩, ⟨-99, [(1, 4)]⟩]⟩
  q := ⟨[], [], []⟩
  preds := [(.model, f)]

def postedLand (cells : List Sv) (why : Case Unit) : Cert Landing := .done (.leaf (.keep [] cells [.case why]))

/-- Both lights, first the one of cell `i` and then that of cell `j`. The promise asks for the one of cell 0 first. -/
def postedLights (i j : Nat) : Cert Landing :=
  .fresh (.fresh (postedLand [.cell 0, .cell 1, .val red, num 0, num 0]
    (.move (.split i) ((List.range 2).map fun _ => .move (.split j) [.leaf (), .leaf ()]))))

/-- The place, which is one of three. The setting stays open. -/
def postedSlot : Cert Landing :=
  .fresh (.fresh (postedLand [.val red, .val red, .cell 0, num 0, .cell 1]
    (.move (.split 0) ((List.range 3).map fun _ => .leaf ()))))

/-- The number, which is one of `n`. The setting stays open. -/
def postedNumber (n : Nat) : Cert Landing :=
  .fresh (.fresh (postedLand [.val red, .val red, .val (.con 0 []), .cell 0, .cell 1]
    (.move (.split 0) ((List.range n).map fun _ => .leaf ()))))

/-- The number is at most `n`, or it is not. -/
def turnAsk (n : Nat) : Move := .ask ⟨-n, [(1, 0)]⟩

/-- The promise asks where the number is, and the source does not. -/
def postedAsk : Cert Landing :=
  .fresh (.fresh (postedLand [.val red, .val red, .val (.con 0 []), .cell 0, .cell 1] (.move (turnAsk 4) [.leaf (), .leaf ()])))

/-- The reason that the condition has a value asks what the condition asks. -/
def postedAsked : Cert Landing :=
  .fresh (.fresh (.guard (.move (turnAsk 4) [.leaf, .leaf])
    (postedLand [.val red, .val red, .val (.con 0 []), num 0, .cell 1] (.leaf ()))))

/-- The reason that the promise holds asks what the condition asks, before the promise asks for the light. -/
def postedRepeated : Cert Landing :=
  let light := .move (.split 1) [.leaf (), .leaf ()]
  .fresh (.fresh (.fresh (.guard (.move (turnAsk 4) [.leaf, .leaf]) (postedLand [.cell 1, .val red, .val (.con 0 []), .cell 0, .cell 2]
    (.move (turnAsk 4) [light, light])))))

/-- One case for each value of the place, or else of the number. The setting stays open, so each case has many starts. -/
def postedEach (place : Bool) (vs : List V) : List (Cert Landing) := vs.map fun v =>
  .fresh (postedLand [.val red, .val red, if place then .val v else .val (.con 0 []), if place then num 0 else .val v, .cell 0] (.leaf ()))

/-- One case for each half of the numbers. -/
def postedHalves : Cert Landing :=
  let half := .fresh (postedLand [.val red, .val red, .val (.con 0 []), .cell 0, .cell 1] (.leaf ()))
  .cover [half, half]

/-- The source asks where the number is, and each answer leaves a few starts. -/
def postedScant : Cert Landing :=
  let land := postedLand [.val red, .val red, .val (.con 0 []), .cell 0, num 0] (.leaf ())
  .fresh (.move (turnAsk 4) [land, land])

/-- The start needs no case at all. -/
def postedOpen : Cert Landing :=
  .fresh (postedLand [.val red, .val red, .val (.con 0 []), num 0, .cell 0] (.leaf ()))

/-- The cases for the place, in a frame of the starts for the promise `f`. -/
def postedFrame (f : Nat) : Frame where
  table := .model
  f
  doms := [.fin (shelves.take 3), .int]
  pat := .con 0 [.val red, .val red, .cell 0, num 5, .cell 1]
  tree := .move (.split 0) ((List.range 3).map fun _ => .leaf ())
  facts := [⟨0, [(-1, 1)]⟩, ⟨-99, [(1, 1)]⟩]

/-- One end for each place. -/
def postedPlaced : Cert Landing :=
  .fresh (.fresh (.done (.move (.split 0) ((shelves.take 3).map fun v =>
    .leaf (.keep [] [.val red, .val red, .val v, num 0, .cell 1] [.case (.leaf ())])))))

/-- One end for each place, before the guard that reads it. -/
def postedMoved : Cert Landing :=
  .fresh (.fresh (.move (.split 0) ((List.range 3).map fun _ =>
    postedLand [.val red, .val red, .val (.con 0 []), num 0, .cell 1] (.leaf ()))))

/-- The place is only read by a guard. The cases are in the reason that the guard has a value. -/
def postedGuard : Cert Landing :=
  .fresh (.fresh (.guard (.move (.split 0) ((List.range 3).map fun _ => .leaf))
    (postedLand [.val red, .val red, .val (.con 0 []), num 0, .cell 1] (.leaf ()))))

def postedStep : StepCert where
  frames := []
  run := .done (.leaf (.keep [] [.cell 0, .cell 1, .cell 2, .cell 3, .cell 4] [.hyp 0]))
  own := .arms [.done (.leaf (.range (.leaf ()))), .done (.leaf (.live (.leaf (.pick [])))), .done (.leaf (.inv (.hyp 0)))]

/-! ### A can with a bean at least

The source asks whether the sum is in its range before it has the start, as `coffee_can` does. -/

def canHint : Hint where
  shape := .con 0 [.cell 0, .cell 1]
  cube := ⟨[.int, .int], [⟨0, [(-1, 0)]⟩, ⟨0, [(-1, 1)]⟩, ⟨1, [(-1, 0), (-1, 1)]⟩, ⟨-99, [(1, 0), (1, 1)]⟩]⟩
  q := ⟨[], [], []⟩
  preds := []

def canLand : Cert Landing := .done (.leaf (.keep [] [.cell 0, .cell 1] []))

def canStart : Cert Landing :=
  .fresh (.fresh (.move (.ask ⟨1, [(-1, 0), (-1, 1)]⟩) [.move (.ask ⟨-99, [(1, 0), (1, 1)]⟩) [canLand, .off], .off]))

/-- The can may be empty or hold more. -/
def roomyHint : Hint where
  shape := .con 0 [.cell 0, .cell 1]
  cube := ⟨[.int, .int], [⟨0, [(-1, 0)]⟩, ⟨-99, [(1, 0)]⟩, ⟨0, [(-1, 1)]⟩, ⟨-99, [(1, 1)]⟩]⟩
  q := ⟨[], [], []⟩
  preds := []

/-- Is the first number at most 0, at most 1, and so on up to `n`? That takes it value by value, as the source asks. -/
def roomyWalk (n : Nat) : Cert Landing :=
  .fresh (.fresh ((List.range (n + 1)).foldr (fun (k : Nat) (t : Cert Landing) => .move (.ask ⟨-k, [(1, 0)]⟩) [canLand, t]) canLand))

def canStep : StepCert where
  frames := []
  run := canLand
  own := .arms [.done (.leaf (.range (.leaf ()))), .done (.leaf (.live (.leaf (.pick [])))), .done (.leaf (.inv (.case (.leaf ()))))]

/-! ### A step that picks by kinds

The kinds of a set are found before there is any cell, so only a step from a state without one can use them. -/

def idleHint : Hint where
  shape := .con 0 [num 0]
  cube := ⟨[], []⟩
  q := ⟨[], [], []⟩
  preds := []

def idleLand : Cert Landing := .done (.leaf (.keep [] [] []))

def idleStep : StepCert where
  frames := []
  run := .cover [idleLand, idleLand, idleLand]
  own := .arms [.done (.leaf (.range (.leaf ()))), .done (.leaf (.live (.leaf (.pick [.at 0])))), .done (.leaf (.inv (.case (.leaf ()))))]

/-! ### Lights that stay as they are

Hypothesis 0 is the promise, function `f` of the model, and 1 a predicate of the hint. -/

def pausedHint (e : Core) (f : Nat) : Hint where
  shape := .con 0 [.cell 0, .cell 1, .cell 2]
  cube := ⟨[.fin [red, green], .fin [red, green], .int], [⟨0, [(-1, 2)]⟩, ⟨-99, [(1, 2)]⟩]⟩
  q := ⟨[e], [], []⟩
  preds := [(.model, f), (.hint, 0)]

def pausedStart : Cert Landing := .done (.leaf (.keep [] [.val red, .val red, num 0] [.case (.leaf ()), .case (.leaf ())]))

def pausedStep : StepCert where
  frames := []
  run := .done (.leaf (.keep [] [.cell 0, .cell 1, .cell 2] [.hyp 0, .hyp 1]))
  own := .arms [.done (.leaf (.range (.leaf ()))), .done (.leaf (.live (.leaf (.pick [])))), .done (.leaf (.inv (.hyp 0)))]

/-- The step puts the predicate to the test again, light by light. No guard reads a light, so the source has no such cases. -/
def unreadStep : StepCert := { pausedStep with
  run := .done (.leaf (.keep [] [.cell 0, .cell 1, .cell 2] [.hyp 0, .case (.move (.split 0) [.leaf (), .leaf ()])])) }

def unreadHint : Nat → Hint := pausedHint (.ite (.op .eq [.op (.proj 0) [.var 0], .lit red]) (.lit (.bool true))
  (.op (.rel .le) [.op (.proj 2) [.var 0], int 99]))

/-! ### Two numbers for each of five places -/

def slots : List V := (List.range 5).map fun i => .con i []

def storedHint (e : Core) (f : Nat) : Hint where
  shape := .con 0 [.cell 0, .cell 1, .cell 2]
  cube := ⟨[.fin slots, .int, .int], [⟨0, [(-1, 1)]⟩, ⟨-8, [(1, 1)]⟩, ⟨0, [(-1, 2)]⟩, ⟨-8, [(1, 2)]⟩]⟩
  q := ⟨[e], [], []⟩
  preds := [(.model, f), (.hint, 0)]

def storedStart : Cert Landing := .done (.leaf (.keep [] [.val (.con 0 []), num 0, num 1] [.case (.leaf ()), .case (.leaf ())]))

/-- The same with two predicates beside the promise. -/
def twoStart : Cert Landing :=
  .done (.leaf (.keep [] [.val (.con 0 []), num 0, num 1] [.case (.leaf ()), .case (.leaf ()), .case (.leaf ())]))

def twoStep : StepCert :=
  { pausedStep with run := .done (.leaf (.keep [] [.cell 0, .cell 1, .cell 2] [.hyp 0, .hyp 1, .hyp 2])) }

/-! ### Changes to a certificate that is general -/

/-- A question about the marks that nothing asks for. -/
def asked (t : StepCert) : StepCert := { t with own := .move (.ask ⟨1, [(1, 0), (-1, 1)]⟩) [t.own, t.own] }

/-- The setting taken value by value. -/
def pinned (t : StepCert) : StepCert :=
  { t with run := .move (.pin 2 0 100) ((List.range 100).map fun _ => t.run) }

end Window
