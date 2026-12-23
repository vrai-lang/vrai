import F0Discharge

namespace TupleProof
open SourceSem
abbrev Row := List Int

-- The reader resolves names once. Positions in arithmetic always refer to
-- the old tuple. An open source equation checks the entire proposed layout.
def atI (xs : Row) (i : Nat) : Int := xs[i]?.getD 0

-- Integer coordinates for atoms are ordinal codes, never source integers.
inductive Kind where
  | int
  | range (lo hi : Int)
  | atom (domain : String) (members : List String)

def Kind.encode : Kind → Val → Option Int
  | .atom d labels, .atom e i => if d == e && i < labels.length then some (Int.ofNat i) else none
  | .int, .int z | .range .., .int z => some z
  | _, _ => none

def Kind.decode : Kind → Int → Val
  | .atom d _, z => .atom d z.toNat
  | _, z => .int z

-- Independent of generated range checks. No negative or out-of-domain
-- ordinal can enter the inductive invariant, even with strengthening.
def validAtoms : List Kind → Row → Prop
  | [], [] => True
  | .atom _ labels :: ks, z :: zs => (0 ≤ z ∧ z < (labels.length : Int)) ∧ validAtoms ks zs
  | _ :: ks, _ :: zs => validAtoms ks zs
  | _, _ => False

def checks : List Kind → Row → List Bool
  | .range a b :: ks, z :: zs => (decide (a ≤ z) && decide (z ≤ b)) :: checks ks zs
  | _ :: ks, _ :: zs => true :: checks ks zs
  | _, _ => []

structure Layout where
  owner : String
  names : List String
  kinds : List Kind

def Layout.row (l : Layout) (xs : Row) :=
  Val.record l.owner l.names (.ofList (List.zipWith Kind.decode l.kinds xs))

inductive Operand where
  | lit (z : Int)
  | col (i : Nat)

def Operand.value (xs : Row) : Operand → Int
  | .lit z => z
  | .col i => atI xs i

inductive Guard where
  | always
  | eq (i : Nat) (r : Operand)
  | ne (i : Nat) (r : Operand)
  | gt (i : Nat) (z : Int)

def Guard.test (xs : Row) : Guard → Bool
  | .always => true
  | .eq i r => decide (Val.int (atI xs i) = Val.int (r.value xs))
  | .ne i r => decide (Val.int (atI xs i) ≠ Val.int (r.value xs))
  | .gt i z => decide (atI xs i > z)

inductive Write where
  | atom (domain : String) (index : Nat)
  | reflect (k : Int) (i : Nat)
  | put (z : Int)
  | copy (i : Nat)
  | shift (i : Nat) (d : Int)
  | wrap (i : Nat) (d k : Int)
  | branch (guard : Guard) (yes no : Write)

def Write.value (xs : Row) : Write → Int
  | .atom _ i => Int.ofNat i
  | .reflect k i => k - atI xs i
  | .branch g a b => if g.test xs then a.value xs else b.value xs
  | .put z => z
  | .copy i => atI xs i
  | .shift i d => atI xs i + d
  | .wrap i d k => (atI xs i + d) % k

-- Definedness follows the selected branch, just like source evaluation.
def Write.valid (xs : Row) : Write → Prop
  | .branch g a b => if g.test xs then a.valid xs else b.valid xs
  | .wrap i d k => F0.defined ((atI xs i + d) % k) ∧
      F0.defined (atI xs i + d) ∧ 0 ≤ atI xs i + d ∧ 0 < k
  | w => F0.defined (w.value xs)

def Write.output (xs : Row) : Write → Val
  | .atom d i => .atom d i
  | .branch g a b => if g.test xs then a.output xs else b.output xs
  | w => .int (w.value xs)

def Write.eval (xs : Row) : Write → Res Val
  | .atom d i => .ok (.atom d i)
  | .reflect k i => sub k (atI xs i)
  | .branch g a b => do
    if ← boolOf (.ok (.bool (g.test xs))) then a.eval xs else b.eval xs
  | .put z => .ok (.int z)
  | .copy i => .ok (.int (atI xs i))
  | .shift i d => add (atI xs i) d
  | .wrap i d k => do
    let a ← intOf (← add (atI xs i) d)
    rem a k

inductive Test where
  | generated (kinds : List Kind)
  | lower (i : Nat) (z : Int)
  | upper (i : Nat) (z : Int)
  | omit (i : Nat) (z : Int)
  | bounds (i : Nat) (lo hi : Int)
  | sum (i j : Nat) (z : Int)
  | member (i : Nat) (zs : List Int)
  | both (a b : Test)

def both (x y : Res Val) : Res Val := do
  if ← boolOf x then pure (.bool (← boolOf y)) else pure (.bool false)

def Test.eval (xs : Row) : Test → Res Val
  | .generated ks => .ok (.bool ((checks ks xs).all id))
  | .lower i z => .ok (.bool (decide (atI xs i ≥ z)))
  | .upper i z => .ok (.bool (decide (atI xs i ≤ z)))
  | .omit i z => .ok (.bool (decide (Val.int (atI xs i) ≠ Val.int z)))
  | .bounds i a b => .ok (.bool (decide (a ≤ atI xs i) && decide (atI xs i ≤ b)))
  | .sum i j z => do
    let v ← add (atI xs i) (atI xs j)
    pure (.bool (decide (v = Val.int z)))
  | .member i zs => .ok (.bool (decide (Val.int (atI xs i) ∈ zs.map Val.int)))
  | .both a b => TupleProof.both (a.eval xs) (b.eval xs)

def Test.observe (xs : Row) : Test → Pred
  | .generated ks => .verdict (if (checks ks xs).all id then .holds else .fails)
  | .bounds i a b => .verdict (if [decide (a ≤ atI xs i) && decide (atI xs i ≤ b)].all id
      then .holds else .fails)
  | t => predOf (t.eval xs)

structure Update where
  fields : List (String × Write)
  columns : List Write
  spread : Bool
  site : Surface.Span

-- Output in declaration order, independently of assignment order.
def Update.result (u : Update) (_l : Layout) (xs : Row) : Row :=
  u.columns.map (Write.value xs)

def Update.emit (u : Update) (l : Layout) (c : Ctx) (xs : Row)
    (ev : Write → Res Val) : Run := Run.ofRes do
  let written ← mapM' (fun (k,w) => do pure (k,← ev w)) u.fields
  let vs ← assemble c c.frame.state.fields written
    (if u.spread then some (l.row xs) else none) u.site
  pure (.record l.owner l.names (.ofList vs))

-- Distinguish one action from source any, including a disabled action.
inductive Batch where
  | one (u : Update)
  | many (us : List Update)

def Batch.items : Batch → List Update
  | .one u => [u]
  | .many us => us

def Batch.run (l : Layout) (c : Ctx) (xs : Row) : Batch → Run
  | .one u => u.emit l c xs (Write.eval xs)
  | .many us => Run.concat (us.map fun u => u.emit l c xs (Write.eval xs))

structure Rule where
  guard : Guard
  yes : Batch
  no : Batch

def Rule.choose (r : Rule) (xs : Row) :=
  if r.guard.test xs then r.yes else r.no

def Rule.run (l : Layout) (c : Ctx) (xs : Row) (r : Rule) : Run :=
  match boolOf (.ok (.bool (r.guard.test xs))) with
  | .ok true => r.yes.run l c xs
  | .ok false => r.no.run l c xs
  | .fault => .done [] true
  | .gap g => .gap g

inductive Actions where
  | one (r : Rule)
  | any (rs : List Rule)

def Actions.rules : Actions → List Rule
  | .one r => [r]
  | .any rs => rs

def Actions.run (l : Layout) (c : Ctx) (xs : Row) : Actions → Run
  | .one r => r.run l c xs
  | .any rs => Run.concat [Run.concat (rs.map (Rule.run l c xs))]

structure Program where
  layout : Layout
  starts : List Row
  actions : Actions
  deadlock : Bool
  requested : List Test
  candidate : List Test

end TupleProof
