import SymSpan

/-!
# What a predicate of a general proof may say

A predicate of the hint is free text, so it could be a list of the states in any disguise. Nothing here looks for
disguises. A predicate is evaluated to a formula over the cells of the state, brought into clauses, and then each clause
has to be one that this file knows. Helpers, bindings, matches, constant folding and the order of the parts are gone by
then. Whatever has no rule on the way is refused.

The clauses that are known:

- A clause speaks of at most two parts of the state. A part is one cell, or all cells of a family at once, as in a count
  over all keys of a map or an element of it that exists.
- At most one of its parts is a comparison of numbers: a linear form that is at most 0, or that is 0. A form has
  factors of one size, and a cell that is no number adds one of two numbers to it.
- Of a cell that is no number it may say which of its values it has. A list of values in the text of the hint has to be
  in the text of the source too, or a range, or all of a type.

So once the cells that are no numbers are known, what is left says of the numbers that they are in one convex set. That
is why no list of points fits, other than one that has a point for each value of a cell. The last rule is against those:

- No more than one number has a single value, in all cases of all clauses together.

This decides which predicates have a general form and proves nothing. A true relation that does not fit is refused.
-/

namespace F0.V11.Sym.Grammar

/-! ## Formulas over the cells -/

mutual
/-- A number of a state: a cell, or how many of these hold. -/
inductive Part where
  | cell (i : Nat)
  | count (fs : List F)
/-- The form k + Σ a · part. -/
inductive Lin where
  | mk (k : Int) (ts : List (Int × Part))
inductive F where
  | lit (b : Bool)
  | not (a : F)
  | and (as : List F)
  | or (as : List F)
  | cond (c a b : F)
  /-- The cell has one of these values. -/
  | is (i : Nat) (vs : List V)
  /-- The form is at most 0. -/
  | le (a : Lin)
  | zero (a : Lin)
  | same (i j : Nat)
  /-- What a quantifier says, one for each element of its domain. -/
  | every (as : List F)
  | some_ (as : List F)
end

instance : Inhabited F := ⟨.lit false⟩
instance : Inhabited Lin := ⟨.mk 0 []⟩
instance : Inhabited Part := ⟨.cell 0⟩

/-- A value over the cells. The elements of pick are there if their condition holds. -/
inductive T where
  | val (v : V)
  | cell (i : Nat)
  | con (tag : Nat) (as : List T)
  | list (xs : List T)
  | pick (xs : List (F × T))
  | num (a : Lin)
  | prop (f : F)

instance : Inhabited T := ⟨.val default⟩

abbrev M := ExceptT String (StateM Nat)

def refuse {α} (why : String) : M α := throw why

/-- Each step of the evaluation and each clause costs one. -/
def pay (n : Nat := 1) : M Unit := do
  let left ← get
  if left < n then refuse "too large to check"
  set (left - n)

partial def V.text : V → String
  | .bool b => toString b
  | .int z => toString z
  | .con t as => s!"{t}({",".intercalate (as.map V.text)})"
  | .list vs => s!"[{",".intercalate (vs.map V.text)}]"

mutual
/-- The text of a formula with a gap for each cell, and the cells in the order of the gaps. -/
partial def F.form : F → String × List Nat
  | .lit b => (toString b, [])
  | .not a => let (s, is) := a.form; (s!"!({s})", is)
  | .and as => many "and" as
  | .or as => many "or" as
  | .every as => many "every" as
  | .some_ as => many "some" as
  | .cond c a b => many "cond" [c, a, b]
  | .is i vs => (s!"_ in {V.text (.list vs)}", [i])
  | .le a => let (s, is) := a.form; (s!"{s} <= 0", is)
  | .zero a => let (s, is) := a.form; (s!"{s} == 0", is)
  | .same i j => ("_ == _", [i, j])
partial def many (what : String) (as : List F) : String × List Nat :=
  let xs := as.map F.form
  (s!"{what}({"; ".intercalate (xs.map (·.1))})", xs.flatMap (·.2))
partial def Part.form : Part → String × List Nat
  | .cell i => ("_", [i])
  | .count fs => many "count" fs
partial def Lin.form : Lin → String × List Nat
  | .mk k ts =>
    let xs := ts.map fun (a, t) => let (s, is) := t.form; (s!" + {a} * {s}", is)
    (toString k ++ String.join (xs.map (·.1)), xs.flatMap (·.2))
end

def keyOf (x : String × List Nat) : String := s!"{x.1} {x.2}"

def Lin.const (z : Int) : Lin := .mk z []
def Lin.scale (z : Int) : Lin → Lin
  | .mk k ts => .mk (z * k) (if z == 0 then [] else ts.map fun (a, t) => (z * a, t))
def Lin.add : Lin → Lin → Lin
  | .mk k ts, .mk j us => .mk (k + j) <| (us.foldl (init := ts) fun ts (a, u) =>
      let key := keyOf u.form
      if ts.any (fun t => keyOf t.2.form == key) then
        ts.map fun (b, t) => if keyOf t.form == key then (a + b, t) else (b, t)
      else ts ++ [(a, u)]).filter (·.1 != 0)
def Lin.sub (a b : Lin) : Lin := a.add (b.scale (-1))

def no : F → F
  | .lit b => .lit !b
  | .not a => a
  | a => .not a

def both (as : List F) : F :=
  let as := (as.flatMap fun | .and bs => bs | a => [a]).filter fun | .lit true => false | _ => true
  if as.any (· matches .lit false) then .lit false else match as with
    | [] => .lit true
    | [a] => a
    | as => .and as

def either (as : List F) : F :=
  let as := (as.flatMap fun | .or bs => bs | a => [a]).filter fun | .lit false => false | _ => true
  if as.any (· matches .lit true) then .lit true else match as with
    | [] => .lit false
    | [a] => a
    | as => .or as

def cond (c a b : F) : F := match c, a, b with
  | .lit true, a, _ => a
  | .lit false, _, b => b
  | c, .lit true, b => either [c, b]
  | c, .lit false, b => both [no c, b]
  | c, a, .lit true => either [no c, a]
  | c, a, .lit false => both [c, a]
  | c, a, b => .cond c a b

/-- A quantifier over what is left to say of its elements. -/
def overAll (as : List F) : F :=
  let as := as.filter fun | .lit true => false | _ => true
  if as.any (· matches .lit false) then .lit false else match as with
    | [] => .lit true
    | [a] => a
    | as => .every as

def overSome (as : List F) : F := no (overAll (as.map no))

/-! ## From the text to a formula -/

structure Scene where
  /-- The table that the predicate is in. -/
  p : Prog
  cube : Cube
  /-- The lists that the source has in its text. -/
  declared : List V

section
variable (s : Scene)

def domain (i : Nat) : List V := match nth s.cube.doms i with
  | some (.fin vs) => vs
  | _ => []

def isInt : V → Bool
  | .int _ => true
  | _ => false

/-- The cell is a number with more than two values. One with two is a flag. -/
def isNumber (i : Nat) : Bool := match nth s.cube.doms i with
  | some .int => true
  | some (.fin vs) => vs.length > 2 && vs.all isInt
  | _ => false

def intsOf (vs : List V) : Option (List Int) := vs.mapM fun | .int z => some z | _ => none

/-- Numbers without a gap, in order. -/
def isRange (vs : List V) : Bool := match intsOf vs with
  | some (z :: zs) => (z :: zs) == intsFrom z (zs.length + 1)
  | _ => false

/-- Every value of a type whose constructors have no arguments, in order. -/
def isType (vs : List V) : Bool :=
  !vs.isEmpty && vs == (List.range vs.length).map (fun t => V.con t []) &&
    s.p.defs.any fun d => d.length == vs.length && d.all List.isEmpty

/-- A list of values that only the hint has. -/
def isChosen (vs : List V) : Bool := !(vs.isEmpty || isRange vs || isType s vs || s.declared.contains (.list vs))

/-- Has the value a list in it that only the hint has? -/
partial def hasChosen : V → Bool
  | .con _ as => as.any hasChosen
  | .list vs => isChosen s vs || vs.any hasChosen
  | _ => false

/-- The same of a text. One element alone is as good as an equality, and a comprehension with a condition gives it. -/
partial def writes : V → Bool
  | .con _ as => as.any writes
  | .list vs => vs.length > 1 && isChosen s vs || vs.any writes
  | _ => false

def cellLin (i : Nat) : Lin := .mk 0 [(1, .cell i)]

/-- The cell has one of these values. Of a number this is a comparison. -/
def among (i : Nat) (vs : List V) : M F := do
  let all := domain s i
  let here := all.filter vs.contains
  if here.isEmpty then return .lit false
  if here.length == all.length then return .lit true
  unless isNumber s i do return .is i here
  let some zs := intsOf all | refuse "an unknown number"
  let some ws := intsOf here | refuse "an unknown number"
  unless isRange here && isRange all do refuse "a number that has one of some chosen values"
  let (lo, hi) := (ws.headD 0, ws.getLastD 0)
  if lo == hi then return .zero ((cellLin i).sub (.const lo))
  return both [if lo == zs.headD 0 then .lit true else .le ((Lin.const lo).sub (cellLin i)),
    if hi == zs.getLastD 0 then .lit true else .le ((cellLin i).sub (.const hi))]

/-- A cell as a flag. -/
def flag (i : Nat) : M F := match s.cube.value i, nth s.cube.doms i with
  | some (.bool b), _ => pure (.lit b)
  | _, some (.mark j vs) => among s j vs
  | _, some (.fin vs) => if vs.all aBool then among s i [.bool true] else refuse "a condition that is no Boolean"
  | _, _ => refuse "a condition that is no Boolean"

def ofBit : Bit → M F
  | .lit b => pure (.lit b)
  | .cell i => flag s i
  | .any is => return either (← is.mapM (flag s))

def single (f : F) : Lin := match f with
  | .lit b => .const (if b then 1 else 0)
  | f => .mk 0 [(1, .count [f])]

/-- One term of a form of the skeleton. -/
def ofTerm (a : Int) (i : Nat) : M Lin := match s.cube.value i, nth s.cube.doms i with
  | some v, _ => pure (.const (a * num v))
  | _, some .int => pure ((cellLin i).scale a)
  | _, some (.fin vs) => do
    if vs.all isInt then return (cellLin i).scale a
    return (single (← flag s i)).scale a
  | _, _ => return (single (← flag s i)).scale a

def ofAtom (a : Atom) : M Lin := do
  a.ts.foldlM (fun sum (b, i) => return sum.add (← ofTerm s b i)) (Lin.const a.k)

partial def ofSv : Sv → M T
  | .val v => pure (.val v)
  | .cell i => match s.cube.value i, nth s.cube.doms i with
    | some v, _ => pure (.val v)
    | _, some .int => pure (.num (cellLin i))
    | _, some (.fin vs) => pure (if vs.all isInt then .num (cellLin i) else .cell i)
    | _, _ => refuse "a part of the state of which nothing is known"
  | .con t as => return .con t (← as.mapM ofSv)
  | .list xs => return .list (← xs.mapM ofSv)
  | .lin k ts => return .num (← ofAtom s ⟨k, ts⟩)
  | .pick gs xs => return .pick (← (gs.zip xs).mapM fun (g, x) => return (← ofBit s g, ← ofSv x))

/-- Larger constants could make a sum overflow, which is a condition as well. -/
def most : Int := 1099511627776

def linOf : T → Option Lin
  | .val (.int z) => some (.const z)
  | .num a => some a
  | _ => none

def ofLin : Lin → M T
  | .mk k [] => pure (.val (.int k))
  | a@(.mk k _) => if k.natAbs > most.natAbs then refuse "a number that could overflow" else pure (.num a)

def flagOf : T → Option (M F)
  | .val (.bool b) => some (pure (.lit b))
  | .prop f => some (pure f)
  | .cell i => if (domain s i).all aBool then some (flag s i) else none
  | _ => none

def truth (t : T) : M F := (flagOf s t).getD (refuse "a condition that is no Boolean")

partial def known : T → Option V
  | .val v => some v
  | .con t as => return .con t (← as.mapM known)
  | .list xs => return .list (← xs.mapM known)
  | .prop (.lit b) => some (.bool b)
  | .num (.mk k []) => some (.int k)
  | _ => none

/-- A value without a cell in it, as one. -/
def settled (t : T) : T := match known t with
  | some v => .val v
  | none => t

/-- The elements of a set, a sequence or a map, each with its condition. -/
def elements : T → M (List (F × T))
  | .val (.list vs) => pure (vs.map fun v => (.lit true, .val v))
  | .list xs => pure (xs.map fun x => (.lit true, x))
  | .pick xs => pure xs
  | .cell i => do
    let vs := domain s i
    let some lists := vs.mapM (fun | .list us => some us | _ => none) | refuse "the elements of a value that is no list"
    unless lists.all ascends do refuse "a cell that holds a sequence"
    (lists.flatten.eraseDups).mapM fun u => return (← among s i (vs.filter fun | .list us => us.contains u | _ => false), .val u)
  | _ => refuse "the elements of a value that is no list"

/-- The same of a list that the text has: it must not be one that only the hint has. -/
def members (t : T) : M (List (F × T)) := do
  if let .val v := t then
    if hasChosen s v then refuse "a list of values that the source does not have"
  elements s t

def listed (xs : List (F × T)) : T :=
  let xs := xs.filter fun | (.lit false, _) => false | _ => true
  settled (if xs.all (·.1 matches .lit true) then .list (xs.map (·.2)) else .pick xs)

/-- Known elements, each once, with the condition that one of its places holds. -/
def merged (xs : List (F × T)) : M (List (F × V)) := do
  let mut out : Array (F × V) := #[]
  for (f, x) in xs do
    let some v := known x | refuse "a set with an element that is not known"
    match out.findIdx? (·.2 == v) with
    | some k => out := out.modify k fun (g, v) => (either [g, f], v)
    | none => out := out.push (f, v)
  return out.toList

def condOf (v : V) (xs : List (F × V)) : F := ((xs.find? (·.2 == v)).map (·.1)).getD (.lit false)

partial def equal (a b : T) : M F := do
  pay
  let (a, b) := (settled a, settled b)
  if let (some x, some y) := (linOf a, linOf b) then
    return match x.sub y with
      | .mk k [] => .lit (k == 0)
      | d => .zero d
  match a, b with
  | .val v, .val w => return .lit (v == w)
  | .cell i, .cell j =>
    if i == j then return .lit true
    unless (domain s i).all aBool && (domain s j).all aBool do return .same (min i j) (max i j)
    let (f, g) := (← flag s i, ← flag s j)
    return cond f g (no g)
  | .cell i, .val v | .val v, .cell i =>
    if hasChosen s v then refuse "a list of values that the source does not have"
    among s i [v]
  | .con t as, .con u bs => fields t as u bs
  | .con t as, .val (.con u vs) | .val (.con u vs), .con t as => fields t as u (vs.map .val)
  | .con t as, .cell i | .cell i, .con t as =>
    let row := fun (v : V) (rest : F) => return cond (← among s i [v]) (← equal (.con t as) (.val v)) rest
    (domain s i).foldrM row (.lit false)
  | a, b =>
    if let (some f, some g) := (flagOf s a, flagOf s b) then
      let (f, g) := (← f, ← g)
      return cond f g (no g)
    -- Two sets, or a sequence and another one.
    let (xs, ys) := (← members s a, ← members s b)
    if a matches .list _ || b matches .list _ then refuse "two sequences that are compared"
    let (xs, ys) := (← merged xs, ← merged ys)
    unless ascends (xs.map (·.2)) && ascends (ys.map (·.2)) do refuse "two sequences that are compared"
    let vs := (xs ++ ys).map (·.2) |>.eraseDups
    return overAll (vs.map fun v => let g := condOf v ys; cond (condOf v xs) g (no g))
where
  fields (t : Nat) (as : List T) (u : Nat) (bs : List T) : M F := do
    if t != u || as.length != bs.length then return .lit false
    return both (← (as.zip bs).mapM fun (a, b) => equal a b)

/-- One of two values, as a condition decides. -/
partial def choose (c : F) (a b : T) : M T := do
  pay
  match c with
  | .lit true => return a
  | .lit false => return b
  | _ => pure ()
  let (a, b) := (settled a, settled b)
  if let (some f, some g) := (flagOf s a, flagOf s b) then return .prop (cond c (← f) (← g))
  if let (some x, some y) := (linOf a, linOf b) then
    let .mk d [] := x.sub y | refuse "a number that a condition chooses"
    return ← ofLin (y.add ((single c).scale d))
  match a, b with
  | .val v, .val w => if v == w then return a
  | .cell i, .cell j => if i == j then return a
  | _, _ => pure ()
  let parts := fun
    | T.con t as => some (t, as)
    | .val (.con t vs) => some (t, vs.map .val)
    | _ => none
  if let (some (t, as), some (u, bs)) := (parts a, parts b) then
    if t != u || as.length != bs.length then refuse "a value that a condition chooses"
    return .con t (← (as.zip bs).mapM fun (a, b) => choose c a b)
  if a matches .con .. | .prop _ | .num _ || b matches .con .. | .prop _ | .num _ then
    refuse "a value that a condition chooses"
  -- A comprehension with a condition gives its element or nothing.
  let (xs, ys) := (← elements s a, ← elements s b)
  if ys.isEmpty then return listed (xs.map fun (f, x) => (both [c, f], x))
  if xs.isEmpty then return listed (ys.map fun (f, x) => (both [no c, f], x))
  let (xs, ys) := (← merged xs, ← merged ys)
  let vs := (xs ++ ys).map (·.2) |>.eraseDups
  unless ascends (xs.map (·.2)) && ascends (ys.map (·.2)) && ascends vs do refuse "a sequence that a condition chooses"
  return listed (vs.map fun v => (cond c (condOf v xs) (condOf v ys), .val v))

/-- What a pattern binds of a known value, the last one first. -/
partial def bindsOf : Pat → V → Option (List V)
  | .wild, _ => some []
  | .bind, v => some [v]
  | .lit w, v => if v == w then some [] else none
  | .con t ps, .con u vs => if t != u || ps.length != vs.length then none else
      (ps.zip vs).foldlM (fun out (p, v) => return (← bindsOf p v) ++ out) []
  | .con .., _ => none
  | .or ps, v => ps.findSome? (bindsOf · v)

/-- When a pattern fits, and what it binds then. -/
partial def fits (p : Pat) (t : T) : M (F × List T) := do
  match p, settled t with
  | .wild, _ => return (.lit true, [])
  | .bind, t => return (.lit true, [t])
  | p, .val v => return match bindsOf p v with
    | some vs => (.lit true, vs.map .val)
    | none => (.lit false, [])
  | .lit w, t => return (← equal s (.val w) t, [])
  | .con t ps, .con u as =>
    if t != u || ps.length != as.length then return (.lit false, [])
    let mut (f, out) := (F.lit true, [])
    for (p, a) in ps.zip as do
      let (g, vs) ← fits p a
      (f, out) := (both [f, g], vs ++ out)
    return (f, out)
  | p, .cell i =>
    let found := (domain s i).filterMap fun v => (bindsOf p v).map (v, ·)
    let (_, vs) :: _ := found | return (.lit false, [])
    unless found.all (·.2 == vs) do refuse "a pattern inside a pattern"
    return (← among s i (found.map (·.1)), vs.map .val)
  | .or ps, t =>
    let found ← ps.mapM (fits · t)
    unless found.all (·.2.isEmpty) do refuse "a pattern inside a pattern"
    return (either (found.map (·.1)), [])
  | _, _ => refuse "a pattern for an unknown value"

def constant (o : Op) (vs : List V) : M T := match apply o vs with
  | .ok v => pure (.val v)
  | _ => refuse "a constant that has no value"

def item : T → M T
  | .con _ [_, v] => pure v
  | .val (.con _ [_, v]) => pure (.val v)
  | _ => refuse "a map with an unknown entry"

def keyed : T → M T
  | .con _ [k, _] => pure k
  | .val (.con _ [k, _]) => pure (.val k)
  | _ => refuse "a map with an unknown entry"

def sizeLin (fs : List F) : Lin :=
  let open_ := fs.filter fun | .lit _ => false | _ => true
  .mk (fs.filter (· matches .lit true)).length (if open_.isEmpty then [] else [(1, .count open_)])

/-- Whether a set has this element. Both answers are clauses about the value and one element at a time. -/
def hasIn (x a : T) : M F := do
  let xs ← members s a
  match known x with
  | some v =>
    if xs.all fun e => (known e.2).isSome then return condOf v (← merged xs)
    return overSome (← xs.mapM fun (f, e) => return both [f, ← equal s x e])
  | none =>
    if let (.cell i, some (.list vs)) := (x, known a) then return ← among s i vs
    if let (some l, some (.list vs)) := (linOf x, known a) then
      unless isRange vs do refuse "a number that has one of some chosen values"
      let some zs := intsOf vs | refuse "an unknown number"
      return both [.le ((Lin.const (zs.headD 0)).sub l), .le (l.sub (.const (zs.getLastD 0)))]
    if (known a).isSome then refuse "several parts that are looked up in a list"
    let row := fun (e : F × T) (rest : F) => return cond (← equal s x e.2) e.1 rest
    if xs.all fun e => (known e.2).isSome then
      (← merged xs).foldrM (fun (f, v) rest => row (f, .val v) rest) (.lit false)
    else return overSome (← xs.mapM fun (f, e) => return both [f, ← equal s x e])

def operator (o : Op) (as : List T) : M T := do
  let as := as.map settled
  let sets := fun (a b : T) (f : F → F → F) => do
    let (xs, ys) := (← merged (← members s a), ← merged (← members s b))
    let vs := (xs ++ ys).map (·.2) |>.eraseDups
    let vs := vs.mergeSort fun a b => V.cmp a b != .gt
    return listed (vs.map fun v => (f (condOf v xs) (condOf v ys), .val v))
  match o, as with
  | .get, [m, _] | .at, [m, _] | .hasKey, [m, _] =>
    if let .val v := m then
      if hasChosen s v then refuse "a table that the source does not have"
  | _, _ => pure ()
  if let some vs := as.mapM known then
    let known ← constant o vs
    return known
  match o, as with
  | .not, [a] => return .prop (no (← truth s a))
  | .eq, [a, b] => return .prop (← equal s a b)
  | .ne, [a, b] => return .prop (no (← equal s a b))
  | .rel r, [a, b] =>
    let (some x, some y) := (linOf a, linOf b) | refuse "an order of something that is no number"
    let (x, y, k) := match r with
      | .lt => (x, y, 1)
      | .le => (x, y, 0)
      | .gt => (y, x, 1)
      | .ge => (y, x, 0)
    return .prop (match (x.sub y).add (.const k) with
      | .mk k [] => .lit (k ≤ 0)
      | d => .le d)
  | .arith o true 64, [a, b] =>
    let (some x, some y) := (linOf a, linOf b) | refuse "arithmetic with something that is no number"
    match o, x, y with
    | .add, x, y => ofLin (x.add y)
    | .sub, x, y => ofLin (x.sub y)
    | .mul, .mk k [], y => ofLin (y.scale k)
    | .mul, x, .mk k [] => ofLin (x.scale k)
    | _, _, _ => refuse "arithmetic that is not linear"
  | .neg true 64, [a] =>
    let some x := linOf a | refuse "arithmetic with something that is no number"
    ofLin (x.scale (-1))
  | .len, [a] => ofLin (sizeLin ((← members s a).map (·.1)))
  | .isEmpty, [a] => return .prop (overAll ((← members s a).map fun (f, _) => no f))
  | .mem, [x, a] => return .prop (← hasIn s x a)
  | .subset, [a, b] =>
    let (xs, ys) := (← merged (← members s a), ← merged (← members s b))
    return .prop (overAll (xs.map fun (f, v) => either [no f, condOf v ys]))
  | .union, [a, b] => sets a b fun f g => either [f, g]
  | .inter, [a, b] => sets a b fun f g => both [f, g]
  | .diff, [a, b] => sets a b fun f g => both [f, no g]
  | .toSet, [a] =>
    let xs ← elements s a
    if let [_] := xs then return listed xs
    return listed ((← merged xs).map fun (f, v) => (f, .val v))
  | .concat, [a, b] => return listed ((← members s a) ++ (← members s b))
  | .keys, [m] => return listed (← (← elements s m).mapM fun (f, e) => return (f, ← keyed e))
  | .get, [m, k] =>
    let es ← elements s m
    unless es.all (·.1 matches .lit true) do refuse "a map whose keys are not known"
    let rows ← es.mapM fun (_, e) => return (← equal s k (← keyed e), ← item e)
    if let some (_, v) := rows.find? (·.1 matches .lit true) then return v
    let rows := rows.filter fun | (.lit false, _) => false | _ => true
    let some (_, last) := rows.getLast? | refuse "a key that a map does not have"
    -- The key has one of these values, since each of its values is a key.
    let .cell i := k | refuse "a key that is not known"
    let some keys := es.mapM (fun
      | (_, .con _ [k, _]) => known k
      | (_, .val (.con _ [k, _])) => some k
      | _ => none) | refuse "a map with an unknown key"
    unless (domain s i).all keys.contains do refuse "a key that a map may not have"
    rows.dropLast.foldrM (fun (f, v) rest => choose s f v rest) last
  | .at, [a, .val (.int z)] =>
    let xs ← elements s a
    unless xs.all (·.1 matches .lit true) do refuse "a place in a sequence whose length is not known"
    let some (_, x) := if z < 0 then none else xs[z.toNat]? | refuse "a place that a sequence does not have"
    return x
  | .proj i, [.con _ as] =>
    let some a := as[i]? | refuse "a part that a value does not have"
    return a
  | .proj n, [.cell i] =>
    let rows ← (domain s i).mapM fun
      | .con _ vs => match vs[n]? with
        | some v => pure (v, V.con 0 [])
        | none => refuse "a part that a value does not have"
      | _ => refuse "a part that a value does not have"
    unless rows.all (aBool ·.1) do refuse "a part of a cell"
    return .prop (← among s i ((domain s i).filter fun
      | .con _ vs => vs[n]? == some (.bool true)
      | _ => false))
  | .sum, [a] =>
    let sum ← (← elements s a).foldlM (init := Lin.const 0) fun sum (f, x) => do
      let some x := linOf x | refuse "a sum of something that is no number"
      match f, x with
      | .lit true, x => return sum.add x
      | f, .mk k [] => return sum.add ((single f).scale k)
      | _, _ => refuse "a sum of numbers that may be there"
    ofLin sum
  | _, _ => refuse "an operator that is not in the grammar"

/-- The value of an expression over the cells. -/
partial def value (n : Nat) (env : List T) (e : Core) : M T := do
  pay
  let n + 1 := n | refuse "too deep to check"
  let domainOf := fun (d : Core) => do members s (settled (← value n env d))
  match e with
  | .lit v =>
    if writes s v then refuse "a list of values that the source does not have"
    return .val v
  | .var i =>
    let some t := nth env i | refuse "a variable that nothing binds"
    return t
  | .op o as => operator s o (← as.mapM (value n env))
  | .con t as => return settled (.con t (← as.mapM (value n env)))
  | .list as =>
    let t := settled (.list (← as.mapM (value n env)))
    if let .val v := t then
      if writes s v then refuse "a list of values that the source does not have"
    return t
  | .ite c a b => match ← truth s (← value n env c) with
    | .lit true => value n env a
    | .lit false => value n env b
    | c => choose s c (← value n env a) (← value n env b)
  | .let_ a b => value n ((← value n env a) :: env) b
  | .call f as =>
    let some b := nth s.p.funcs f | refuse "an unknown function"
    value n (← as.mapM (value n env)).reverse b
  | .all d b =>
    return .prop (overAll (← (← domainOf d).mapM fun (f, x) => return either [no f, ← truth s (← value n (x :: env) b)]))
  | .exists_ d b =>
    return .prop (overSome (← (← domainOf d).mapM fun (f, x) => return both [f, ← truth s (← value n (x :: env) b)]))
  | .collect d b =>
    let rows ← (← domainOf d).mapM fun (f, x) => do
      return (← elements s (settled (← value n (x :: env) b))).map fun (g, y) => (both [f, g], y)
    return listed rows.flatten
  | .match_ e arms =>
    if arms.any fun (_, g, _) => g.isSome then refuse "a pattern with a condition"
    match settled (← value n env e) with
    | .cell i =>
      -- One case for each arm and what it binds.
      let mut cases : Array (List V × List V × Core) := #[]
      let mut keys : Array (Nat × List V) := #[]
      for v in domain s i do
        let some (k, vs, b) := arms.zipIdx.findSome? fun ((p, _, b), k) => (bindsOf p v).map (k, ·, b)
          | refuse "a match that may have no arm"
        match keys.findIdx? (· == (k, vs)) with
        | some at_ => cases := cases.modify at_ fun (us, x) => (us ++ [v], x)
        | none => keys := keys.push (k, vs); cases := cases.push ([v], vs, b)
      let some (_, vs, b) := cases.back? | refuse "a cell without a value"
      let last ← value n (vs.map .val ++ env) b
      cases.pop.foldrM (init := last) fun (us, vs, b) rest => do
        choose s (← among s i us) (← value n (vs.map .val ++ env) b) rest
    | t =>
      let mut rows : Array (F × T) := #[]
      for (p, _, b) in arms do
        let (f, vs) ← fits s p t
        if f matches .lit false then continue
        rows := rows.push (f, ← value n (vs ++ env) b)
        if f matches .lit true then break
      let some (.lit true, last) := rows.back? | refuse "a match that may have no arm"
      rows.pop.foldrM (fun (f, v) rest => choose s f v rest) last
  | .choose .. | .store .. | .enabled _ | .unused => refuse "an expression that is not in the grammar"

/-! ## Clauses -/

inductive Lit where
  | is (i : Nat) (vs : List V)
  | le (a : Lin)
  | zero (a : Lin)
  /-- The form is not 0. -/
  | other (a : Lin)
  | same (i j : Nat) (yes : Bool)
  /-- One element of a family has all of this. What each of them has is in the text, with these cells for one of them. -/
  | one (key : String) (parts : List String) (numbers : Nat)

abbrev Clause := List Lit

def Lit.key : Lit → String
  | .is i vs => keyOf (F.form (.is i vs))
  | .le a => keyOf (F.form (.le a))
  | .zero a => keyOf (F.form (.zero a))
  | .other a => "not " ++ keyOf (F.form (.zero a))
  | .same i j b => s!"{b} {i} {j}"
  | .one key .. => key

/-- A step on the way from the state to a cell. The flag says that the step could go to other places in the same way: it
is a key, an index or an element. -/
abbrev Path := List (Bool × String)

partial def keyPath : V → Path
  | .con t [] => [(true, s!"c{t}")]
  | .con t as => (false, s!"c{t}") :: as.flatMap keyPath
  | v => [(true, V.text v)]

partial def paths (at_ : Path) : Sv → List (Nat × Path)
  | .cell i => [(i, at_)]
  | .con t as => as.zipIdx.flatMap fun (a, k) => paths (at_ ++ [(false, s!"{t}.{k}")]) a
  | .list xs =>
    let keys := xs.map fun
      | .con 0 [.val k, v] => some (k, v)
      | _ => none
    if keys.all Option.isSome then keys.flatMap fun
      | some (k, v) => paths (at_ ++ keyPath k) v
      | none => []
    else xs.zipIdx.flatMap fun (x, k) => paths (at_ ++ [(true, toString k)]) x
  | .pick gs xs => (gs.zip xs).flatMap fun
    | (.cell i, .val v) => [(i, at_ ++ keyPath v)]
    | _ => []
  | _ => []

/-- The family that these cells are, by its name: every cell of the state that differs from them only in its keys. -/
def familyOf (family : List (Nat × Path)) (is : List Nat) : Option String := do
  let is := is.eraseDups
  let first :: rest ← is.mapM fun (i : Nat) => List.lookup i family | none
  let shape := first.map (·.1)
  unless rest.all fun p => p.map (·.1) == shape do none
  -- What all of them have in common, step by step.
  let common ← first.zipIdx.mapM fun ((free, x), k) =>
    if rest.all fun p => p[k]? == some (free, x) then some (some x) else if free then some none else none
  let member := fun (p : Path) => p.map (·.1) == shape && (p.zip common).all fun ((_, y), x) => x.all (· == y)
  unless (family.filter fun (_, p) => member p).length == is.length do none
  return "/".intercalate (common.map (·.getD "*"))

structure Rules where
  s : Scene
  family : List (Nat × Path)
  /-- The numbers that have at most two values in all states, by the forms that every state satisfies. Those are flags. -/
  small : List Nat := []

def Rules.isNumber (r : Rules) (i : Nat) : Bool := Grammar.isNumber r.s i && !r.small.contains i

/-- The truth of a formula about one cell, for one of its values. -/
partial def truthAt (i : Nat) (v : V) : F → Option Bool
  | .lit b => some b
  | .not a => return !(← truthAt i v a)
  | .and as | .every as => return (← as.mapM (truthAt i v)).all id
  | .or as | .some_ as => return (← as.mapM (truthAt i v)).any id
  | .cond c a b => do if ← truthAt i v c then truthAt i v a else truthAt i v b
  | .is j vs => if i == j then some (vs.contains v) else none
  | _ => none

def Lin.at_ (i : Nat) (v : V) : Lin → Option Int
  | .mk k ts => ts.foldlM (init := k) fun sum (a, t) => match t with
    | .cell j => if i == j then some (sum + a * num v) else none
    | .count fs => return sum + a * ((← fs.mapM (truthAt i v)).filter id).length

/-- The form where cell `i` has the value `v`. -/
def Lin.when (i : Nat) (v : V) : Lin → Lin
  | .mk k ts => ts.foldl (init := .const k) fun sum (a, t) => match t with
    | .cell j => sum.add (if i == j && General.isNumber v then .const (a * num v) else .mk 0 [(a, t)])
    | .count fs =>
      let known := fs.filterMap (truthAt i v)
      let rest := fs.filter fun f => (truthAt i v f).isNone
      (sum.add (.const (a * (known.filter id).length))).add (if rest.isEmpty then .const 0 else .mk 0 [(a, .count rest)])

def Lit.when (i : Nat) (v : V) : Lit → Lit
  | .le a => .le (a.when i v)
  | .zero a => .zero (a.when i v)
  | l => l

/-- The cells that a condition speaks of. -/
partial def F.cells (f : F) : List Nat := f.form.2.eraseDups

/-- A comparison as a literal. One about a cell with a few listed values says which of them it has. -/
def Rules.compared (r : Rules) (a : Lin) (f : Int → Bool) (lit : Lin → Lit) : M (Option Lit) := do
  let .mk k ts := a
  if ts.isEmpty then return if f k then none else some (.is 0 [])
  if let [i] := a.form.2.eraseDups then
    let vs := domain r.s i
    if !Grammar.isNumber r.s i && !vs.isEmpty then
      let some rows := vs.mapM fun v => (a.at_ i v).map (v, ·) | refuse "an unknown number"
      let here := (rows.filter fun x => f x.2).map (·.1)
      return if here.length == vs.length then none else some (.is i here)
  return some (lit a)

/-- Another literal in a clause. Nothing is left if the clause is true then. -/
def joined (s : Scene) (c : Clause) (l : Lit) : Option Clause := match l with
  | .is i vs =>
    let old := c.flatMap fun | .is j us => if i == j then us else [] | _ => []
    let all := domain s i
    let vs := all.filter fun v => old.contains v || vs.contains v
    if !all.isEmpty && vs.length == all.length then none
    else some ((c.filter fun | .is j _ => i != j | _ => true) ++ if vs.isEmpty then [] else [.is i vs])
  | .same i j b => if c.any fun | .same k l d => i == k && j == l && b != d | _ => false then none
    else some (if c.any (·.key == l.key) then c else c ++ [l])
  | l => some (if c.any (·.key == l.key) then c else c ++ [l])

def product (s : Scene) (xs ys : List Clause) : M (List Clause) := do
  let mut out := #[]
  for x in xs do for y in ys do
    pay
    if let some c := y.foldlM (joined s) x then
      -- No later part makes a clause shorter, and one of this length is none of those that are known.
      if c.length > 6 then refuse "a clause about more than two parts of the state"
      out := out.push c
  return out.toList

/-- What a comparison speaks of: its flags, a family as one, and whether there is a number in it. -/
def Rules.partsOf (r : Rules) (a : Lin) (unit : F → M (Nat × String)) : M (List String × Bool) := do
  let .mk _ ts := a
  if ts.any fun t => t.1.natAbs > 8 then refuse "a form with a large factor"
  if (ts.map (·.1.natAbs)).eraseDups.length > 1 then refuse "several factors in one form"
  let mut groups : Array ((Int × String) × List Nat) := #[]
  let mut number := false
  for (b, t) in ts do
    let new ← match t with
      | .cell i => pure (if r.isNumber i then [] else [(i, "")])
      | .count fs => fs.mapM unit
    if t matches .cell _ && new.isEmpty then number := true
    for (i, what) in new do
      match groups.findIdx? (·.1 == (b, what)) with
      | some at_ => groups := groups.modify at_ fun (key, is) => (key, i :: is)
      | none => groups := groups.push ((b, what), [i])
  -- A cell says one of two things in a form. With a third number for a third value the form looks them up in a table.
  for i in (groups.toList.flatMap (·.2)).eraseDups do
    let terms ← ts.filterMapM fun (b, t) => do match t with
      | .cell j => return if i == j then some (b, t) else none
      | .count fs => return some (b, Part.count (← fs.filterM fun f => return (← unit f).1 == i))
    let some sums := (domain r.s i).mapM (Lin.at_ i · (Lin.mk 0 terms)) | refuse "an unknown number"
    if sums.eraseDups.length > 2 then refuse "a number for each value of a cell"
  let names := groups.toList.flatMap fun (_, is) => match familyOf r.family is with
    | some name => if is.eraseDups.length == is.length then [name] else is.map fun i => s!"cell {i}"
    | none => is.map fun i => s!"cell {i}"
  return (names.eraseDups, number)

mutual
/-- The formula, or its negation, as clauses. -/
partial def Rules.clauses (r : Rules) (yes : Bool) (f : F) : M (List Clause) := do
  pay
  let all := fun (yes : Bool) (as : List F) => return (← as.mapM (r.clauses yes)).flatten
  let any := fun (yes : Bool) (as : List F) => do
    (← as.mapM (r.clauses yes)).foldlM (product r.s) [[]]
  let one := fun (l : Option Lit) => return match l with
    | none => []
    | some (.is _ []) => [[]]
    | some l => [[l]]
  match f, yes with
  | .lit b, _ => return if b == yes then [] else [[]]
  | .not a, _ => r.clauses (!yes) a
  | .and as, true | .every as, true => all true as
  | .or as, false | .some_ as, false => all false as
  | .or as, true => any true as
  | .and as, false => any false as
  | .some_ as, true => r.element as
  | .every as, false => r.element (as.map no)
  | .cond c a b, _ =>
    let (a, b) := (← r.clauses yes a, ← r.clauses yes b)
    return (← product r.s (← r.clauses false c) a) ++ (← product r.s (← r.clauses true c) b)
  | .is i vs, true => one (some (.is i vs))
  | .is i vs, false => one (some (.is i ((domain r.s i).filter (!vs.contains ·))))
  | .le a, true => do one (← r.compared a (· ≤ 0) .le)
  | .le a, false => do one (← r.compared ((Lin.const 1).sub a) (· ≤ 0) .le)
  | .zero a, true => do one (← r.compared a (· == 0) .zero)
  | .zero a, false => do one (← r.compared a (· != 0) .other)
  | .same i j, _ => one (some (.same i j yes))

/-- One of these holds. If they say the same of each member of a family, that is one part and not one for each. -/
partial def Rules.element (r : Rules) (as : List F) : M (List Clause) := do
  let rows ← as.mapM (r.clauses true)
  if rows.any List.isEmpty then return []
  let rows := rows.filter fun row => !row.any List.isEmpty
  let plain := rows.foldlM (product r.s) [[]]
  let first :: _ := rows | return [[]]
  if rows.length == 1 then return first
  let some lits := rows.mapM (fun row => row.mapM fun | [l] => some l | _ => none) | plain
  let forms := lits.map fun row =>
    let xs := row.map fun
      | .is i vs => F.form (.is i vs)
      | .le a => F.form (.le a)
      | .zero a => F.form (.zero a)
      | .other a => let (s, is) := F.form (.zero a); ("not " ++ s, is)
      | .same i j b => (s!"{b} _ _", [i, j])
      | .one key .. => (key, [])
    (xs.map (·.1), xs.flatMap (·.2))
  let some (texts, cells) := forms.head? | plain
  if (lits.flatten.any (· matches .one ..)) || !forms.all (·.1 == texts) then return ← plain
  let mut (parts, numbers) := (#[], 0)
  for k in List.range cells.length do
    let column := forms.filterMap (·.2[k]?)
    let name := if column.eraseDups.length == 1 then some s!"cell {cells[k]!}" else
      if column.eraseDups.length == column.length then familyOf r.family column else none
    let some name := name | return ← plain
    unless column.all r.isNumber do parts := parts.push name
  for l in lits.head! do
    match l with
    | .le a | .zero a => if (← r.partsOf a r.unit).2 then numbers := numbers + 1
    | .other _ => return ← plain
    | _ => pure ()
  return [[.one s!"one of {texts} {forms.map (·.2)}" parts.toList.eraseDups numbers]]

/-- The cell that a counted condition is about, and what it says of it. -/
partial def Rules.unit (r : Rules) (f : F) : M (Nat × String) := do
  match ← r.clauses true f with
  | [[.is i vs]] => return (i, V.text (.list vs))
  | _ => refuse "a count of a condition with several parts"
end

/-- Is the clause one of those that are known? -/
def Rules.known (r : Rules) (c : Clause) : M Unit := do
  let mut (parts, numbers) := (([] : List String), 0)
  for l in c do
    match l with
    | .is i _ => parts := s!"cell {i}" :: parts
    | .same i j _ => parts := s!"cell {i}" :: s!"cell {j}" :: parts
    | .other _ => refuse "a number that is not a certain one"
    | .le a | .zero a =>
      let (more, number) ← r.partsOf a r.unit
      parts := more ++ parts
      if number then numbers := numbers + 1
    | .one _ more n => parts := more ++ parts; numbers := numbers + n
  if numbers > 1 then refuse "several comparisons of numbers in one clause"
  if parts.eraseDups.length + numbers > 2 then refuse "a clause about more than two parts of the state"

/-! ## Numbers with one value -/

/-- Rows over the rationals, each solved for one cell. The first of a row is its constant. -/
def solved (rows : List (Rat × List (Nat × Rat))) : List (Rat × List (Nat × Rat)) := Id.run do
  let add := fun (a : Rat × List (Nat × Rat)) (c : Rat) (b : Rat × List (Nat × Rat)) =>
    let keys := (a.2 ++ b.2).map (·.1) |>.eraseDups
    let at_ := fun (xs : List (Nat × Rat)) (i : Nat) => (xs.lookup i).getD 0
    (a.1 + c * b.1, (keys.map fun i => (i, at_ a.2 i + c * at_ b.2 i)).filter (·.2 != 0))
  let mut done : List (Nat × (Rat × List (Nat × Rat))) := []
  for row in rows do
    let mut row := row
    for (i, d) in done do row := add row (-((row.2.lookup i).getD 0)) d
    let some (i, a) := row.2.head? | continue
    let new := add (0, []) (1 / a) row
    done := (i, new) :: done.map fun (j, d) => (j, add d (-((d.2.lookup i).getD 0)) new)
  return done.map (·.2)

/-- What the cells can be if all of these forms hold. A count is a new cell. Nothing if the bounds do not settle. -/
def Rules.spans (r : Rules) (forms : List Lit) : Option (Array General.Span × List Nat) := do
  let mut counts : Array (String × Nat) := #[]
  let n := r.s.cube.doms.length
  let mut facts : Array Atom := #[]
  for l in forms do
    let .mk k ts := match l with
      | .le a | .zero a => a
      | _ => .mk 0 []
    let mut us := []
    for (a, t) in ts do
      let i ← match t with
        | .cell i => pure i
        | .count fs =>
          let key := keyOf t.form
          match counts.findIdx? (·.1 == key) with
          | some at_ => pure (n + at_)
          | none =>
            counts := counts.push (key, fs.length)
            pure (n + counts.size - 1)
      us := (a, i) :: us
    facts := facts.push ⟨k, us⟩
    if l matches .zero _ then facts := facts.push ((Atom.const 0).sub ⟨k, us⟩)
  let doms := r.s.cube.doms ++ counts.toList.map fun (_, most) => .fin ((List.range (most + 1)).map fun (i : Nat) => .int i)
  let rows := fun (facts : List Atom) => facts.filterMap fun f =>
    if facts.any fun g => g.k == -f.k && g.ts.length == f.ts.length && f.ts.all fun (a, i) => g.ts.contains (-a, i) then
      some ((f.k : Rat), f.ts.map fun (a, i) => (i, (a : Rat))) else none
  let single := fun (facts : List Atom) => (solved (rows facts)).filterMap fun
    | (_, [(i, _)]) => some i
    | _ => none
  let (spans, done) := General.spansIn ⟨doms, facts.toList⟩
  unless done do none
  return (spans, single facts.toList)

/-- How many values are left of a number, if there is a bound. -/
def width (x : Array General.Span × List Nat) (i : Nat) : Option Nat :=
  if x.2.contains i then some 1 else match x.1[i]?.getD (none, none) with
    | (some a, some b) => some (b - a + 1).toNat
    | _ => none

/-- How many values are left of a number. More than two are all the same. -/
def left (x : Array General.Span × List Nat) (i : Nat) : Nat :=
  if x.2.contains i then 1 else match x.1[i]?.getD (none, none) with
    | (some a, some b) => min 3 (b - a + 1).toNat
    | _ => 3

/-! ## A whole invariant -/

/-- Lists that the source has in its text, with those inside other values and the ranges between constants. -/
partial def listsOf (p : Prog) : List V := (p.funcs.flatMap core ++ p.acts.flatMap act).eraseDups
where
  inside : V → List V
    | v@(.list vs) => v :: vs.flatMap inside
    | .con _ vs => vs.flatMap inside
    | _ => []
  plain : Core → Option V
    | .lit v => some v
    | .con t as => return .con t (← as.mapM plain)
    | .list as => return .list (← as.mapM plain)
    | .op .toSet [a] => do match apply .toSet [← plain a] with
      | .ok v => some v
      | _ => none
    | _ => none
  core (e : Core) : List V := ((plain e).map inside).getD [] ++ match e with
    | .op _ as | .con _ as | .list as | .call _ as => as.flatMap core
    | .ite a b c => core a ++ core b ++ core c
    | .let_ a b | .all a b | .exists_ a b | .choose a b | .collect a b => core a ++ core b
    | .match_ e arms => core e ++ arms.flatMap fun (_, g, b) => ((g.map core).getD []) ++ core b
    | .store _ e => core e
    | .enabled a => act a
    | _ => []
  act : Act → List V
    | .ret e => core e
    | .require e a | .let_ e a | .any e a => core e ++ act a
    | .ite e a b => core e ++ act a ++ act b
    | .arms as => as.flatMap act
    | .call _ as => as.flatMap core
    | .bind a b => act a ++ act b
    | .match_ _ e arms => core e ++ arms.flatMap fun (_, g, b) => ((g.map core).getD []) ++ act b
    | .unused => []

/-- What a predicate or a form may cost. -/
def budget : Nat := 20000

def run {α} (m : M α) : Except String α := ((ExceptT.run m).run budget).1

/-- The values of a cell differ as they like, and its numbers have no gap. -/
partial def natural (vs : List V) : Bool :=
  if vs.all isInt then isRange vs else General.rectangular vs && (vs.filterMap fun
    | .con t as => some (t, as)
    | _ => none).all fun (t, as) => (List.range as.length).all fun k =>
      natural ((vs.filterMap fun | .con u bs => if t == u && bs.length == as.length then bs[k]? else none | _ => none).eraseDups)

/-- What is not known to be a relation in a skeleton and in what the predicates say of it. The source is the first table. -/
def outside (source : Prog) (shape : Sv) (cube : Cube) (quots : List Atom) (preds : List (String × Prog × Nat)) :
    List String := Id.run do
  let declared := listsOf source
  let scene := fun (p : Prog) => (⟨p, cube, declared⟩ : Scene)
  let open_ := (paths [] shape).filter fun (i, _) => (cube.value i).isNone
  let rules : Rules := { s := scene source, family := open_ }
  let mut out := #[]
  for (d, i) in cube.doms.zipIdx do
    let fine := match d with
      | .fin vs | .mark _ vs => vs.isEmpty || natural vs
      | .int => true
      -- Nothing is said of it, so nothing is listed.
      | .any => true
    unless fine do out := out.push s!"the values of cell {i} are in no known form"
  let mut clauses : Array (String × Rules × Clause) := #[]
  for (a, i) in cube.facts.zipIdx do
    match run (do rules.clauses true (.le (← ofAtom rules.s a))) with
    | .ok cs => clauses := clauses ++ cs.map (s!"form {i} of the skeleton", rules, ·)
    | .error why => out := out.push s!"form {i} of the skeleton: {why}"
  for (name, p, f) in preds do
    let rules := { rules with s := scene p }
    match run (do rules.clauses true (← truth rules.s (← value rules.s 4096 [← ofSv rules.s shape] (.call f [.var 0])))) with
    | .ok cs => clauses := clauses ++ cs.map (name, rules, ·)
    | .error why => out := out.push s!"{name}: {why}"
  -- What holds of the numbers in every state, and then in each case of one other part.
  let number := fun (l : Lit) => l matches .le _ || l matches .zero _
  let always := clauses.toList.filterMap fun | (_, _, [l]) => if number l then some l else none | _ => none
  let cells := (List.range cube.doms.length).filter (Grammar.isNumber rules.s)
  let some base := rules.spans always | return (out.push "the bounds of the numbers do not settle").toList
  let small := cells.filter fun i => left base i ≤ 2
  -- A form that counts or adds a flag says something else for each value of it, like a clause for each would.
  let mut cases : Array (String × List Lit) := #[]
  for (_, _, c) in clauses do
    for l in c do
      let .mk _ ts := match l with
        | .le a | .zero a => a
        | _ => .mk 0 []
      unless number l do continue
      let counted := if c.length > 1 then [] else (ts.flatMap fun (_, t) => match t with
        | .cell i => if small.contains i then [i] else []
        | .count fs => fs.flatMap F.cells).eraseDups
      let values := fun (i : Nat) => match domain rules.s i, base.1[i]? with
        | [], some (some a, some b) => (List.range (min 3 (b - a + 1).toNat)).map fun (k : Nat) => V.int (a + k)
        | vs, _ => vs
      let own := counted.flatMap fun i => (values i).map fun v => (s!"cell {i} {V.text v}", l.when i v)
      let others := c.flatMap fun
        | .is i vs => ((domain rules.s i).filter (!vs.contains ·)).map fun v => (s!"cell {i} {V.text v}", l.when i v)
        | m => if m.key == l.key then [] else [(m.key, l)]
      for (key, l) in own ++ others do
        match cases.findIdx? (·.1 == key) with
        | some at_ => cases := cases.modify at_ fun (key, ls) => (key, l :: ls)
        | none => cases := cases.push (key, [l])
  -- A flag that has one value in every state is as fixed as a number.
  let flags := (List.range cube.doms.length).filter fun i => !cells.contains i && (domain rules.s i).length > 1 &&
    ((domain rules.s i).filter fun v => clauses.all fun
      | (_, _, [.is j vs]) => i != j || vs.contains v
      | _ => true).length ≤ 1
  let mut fixed := flags ++ cells.filter fun i => left base i ≤ 1
  let mut paired := []
  for (_, forms) in cases do
    let some here := rules.spans (forms ++ always) | return (out.push "the bounds of the numbers do not settle").toList
    fixed := fixed ++ cells.filter fun i => !small.contains i && left here i ≤ 2
    paired := paired ++ cells.filter fun i => width base i != width here i && General.isBlock (width base i) (width here i)
  if fixed.eraseDups.length > 1 then
    out := out.push s!"the cells {fixed.eraseDups.mergeSort} have single values in some case"
  -- The case fixes another part, so that is a pair of constants, or of a constant and a block.
  if !paired.isEmpty then
    out := out.push s!"the numbers {paired.eraseDups.mergeSort} have a few values in a case of another part"
  for (name, rules, c) in clauses do
    if let .error why := run (Rules.known { rules with small := small } c) then out := out.push s!"{name}: {why}"
  for a in quots do
    if let .error why := run (do Rules.known { rules with small := small } [.le (← ofAtom rules.s a)]) then
      out := out.push s!"a quotient of the skeleton: {why}"
  return out.toList.eraseDups

end
end F0.V11.Sym.Grammar
