import SemObservation

/-!
# Source values (#531)

Values of the finite safety fragment, with signed 64-bit checked arithmetic as the Rust
engine computes it: `/` and `%` round toward zero, `MIN / -1` overflows and `MIN % -1` is 0.
Atoms and variant constructors carry their declaration position, which is their canonical
order. Sets are kept sorted and duplicate free over scalar elements.
-/

namespace SourceSem

mutual
inductive Val where
  | bool (b : Bool)
  | int (z : Int)
  | atom (domain : String) (index : Nat)
  | ctor (type : String) (index : Nat) (args : Vals)
  | set (elems : Vals)
  /-- `nat` marks a table stored in a `Map<K, Nat>` destination: its updates are checked. -/
  | map (nat : Bool) (keys vals : Vals)
  | seq (elems : Vals)
  | record (type : String) (names : List String) (vals : Vals)
/-- An explicit list, so that equality on values derives. -/
inductive Vals where
  | nil
  | cons (v : Val) (vs : Vals)
end

deriving instance DecidableEq for Val, Vals

instance : Inhabited Val := ⟨.bool false⟩

def Vals.toList : Vals → List Val
  | .nil => []
  | .cons v vs => v :: vs.toList

def Vals.ofList : List Val → Vals
  | [] => .nil
  | v :: vs => .cons v (Vals.ofList vs)

mutual
/-- Forget storage marks, for comparisons: a table equals its unmarked copy. -/
def Val.erase : Val → Val
  | .set xs => .set xs.erase
  | .map _ ks vs => .map false ks.erase vs.erase
  | .seq xs => .seq xs.erase
  | .record t ns vs => .record t ns vs.erase
  | .ctor t i args => .ctor t i args.erase
  | v => v
def Vals.erase : Vals → Vals
  | .nil => .nil
  | .cons v vs => .cons v.erase vs.erase
end

/-- The result of evaluating an expression. -/
inductive Res (α : Type) where
  | ok (v : α)
  | fault
  | gap (g : Gap)
  deriving DecidableEq

namespace Res
def bind {α β} : Res α → (α → Res β) → Res β
  | .ok v, f => f v
  | .fault, _ => .fault
  | .gap g, _ => .gap g
instance : Monad Res where
  pure := .ok
  bind := bind
end Res

def minI64 : Int := -9223372036854775808
def maxI64 : Int := 9223372036854775807

def inRange (z : Int) : Bool := decide (minI64 ≤ z) && decide (z ≤ maxI64)

def checkedInt (z : Int) : Res Int := if inRange z then .ok z else .fault

/-- A checked result: out of range is an overflow fault. -/
def checked (z : Int) : Res Val := if inRange z then .ok (.int z) else .fault

def add (x y : Int) := checked (x + y)
def sub (x y : Int) := checked (x - y)
def mul (x y : Int) := checked (x * y)
def div (x y : Int) : Res Val := if y = 0 then .fault else checked (x.tdiv y)
def rem (x y : Int) : Res Val :=
  if y = 0 then .fault else if y = -1 then .ok (.int 0) else checked (x.tmod y)
def neg (x : Int) := checked (-x)

/-- Canonical order on scalars: Booleans, then integers, atoms, constructors. -/
def scalarKey : Val → Option (Nat × Int × String)
  | .bool b => some (0, if b then 1 else 0, "")
  | .int z => some (1, z, "")
  | .atom d i => some (2, i, d)
  | .ctor t i .nil => some (3, i, t)
  | _ => none

def before (a b : Val) : Option Bool :=
  match scalarKey a, scalarKey b with
  | some (k, z, s), some (k', z', s') =>
    some (decide (k < k') || (k == k' && (decide (s < s') || (s == s' && decide (z < z')))))
  | _, _ => none

/-- Insert into a sorted duplicate-free list. Non-scalar elements are a gap. -/
def insert (v : Val) : List Val → Option (List Val)
  | [] => some [v]
  | w :: ws =>
    if v = w then some (w :: ws)
    else match before v w with
      | some true => some (v :: w :: ws)
      | some false => (insert v ws).map (w :: ·)
      | none => none

def canon : List Val → Option (List Val)
  | [] => some []
  | v :: vs => (canon vs).bind (insert v)

/-- Keep the first occurrence of each value. -/
def dedup : List Val → List Val
  | [] => []
  | v :: vs => v :: (dedup vs).filter (fun w => decide (w ≠ v))

def lookup (k : Val) : List Val → List Val → Option Val
  | k' :: ks, v :: vs => if k = k' then some v else lookup k ks vs
  | _, _ => none

def replace (k v : Val) : List Val → List Val → Option (List Val)
  | k' :: ks, w :: ws =>
    if k = k' then some (v :: ws) else (replace k v ks ws).map (w :: ·)
  | _, _ => none

def field (n : String) : List String → List Val → Option Val
  | n' :: ns, v :: vs => if n = n' then some v else field n ns vs
  | _, _ => none

end SourceSem
