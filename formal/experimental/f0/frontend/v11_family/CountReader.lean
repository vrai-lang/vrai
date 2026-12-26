import V11Step
import WideAbstract

/-!
# The reader with three of its functions as parameters

A constant that varies matters to the reader in few places: where it compares two integers, where it lists the elements of a range, and
where it runs `init` over them. `abstract_constant` writes `readS` with those functions as arguments, so that the kernel stops exactly
there when it evaluates, and `CountEval` answers with the rules below. No statement mentions the copies, and `read_same` says that
with the original functions they are `readS`.

The rules are about every environment. No model has a rule of its own.
-/

abstract_constant F0.V11.icmp in F0.V11.readS as F0.V11.Cmp
abstract_constant F0.V11.Cmp.domainOf in F0.V11.Cmp.readS as F0.V11.Dom
abstract_constant F0.V11.Cmp.run in F0.V11.Dom.readS as F0.V11.Go

namespace F0.V11.Count
open Surface
open SourceSem (Gap Res)

/-- The integers `lo, lo + 1, ...`, `k` of them, as values. -/
def numbers (lo : Int) (k : Nat) : List V := (List.range k).map fun i => .int (lo + Int.ofNat i)

/-- The reader lists a range of up to `mostValues` integers. -/
theorem domain_range {cmp env a b k} (count : (b + 1 - a).toNat = k) (few : k ≤ mostValues) :
    Cmp.domainOf cmp env (.range a b) = .ok (.lit (.list (numbers a k))) := by
  subst count
  have sized : ∀ n, Cmp.size cmp env (n + 1) (.range a b) = .ok (b + 1 - a).toNat := by
    intro n
    change (if Nat.ble (b + 1 - a).toNat mostValues then Except.ok (b + 1 - a).toNat else _) = _
    rw [Nat.ble_eq.mpr few]
    rfl
  change (Cmp.size cmp env (11999 + 1) (.range a b)).bind _ = _
  rw [sized]
  rfl

theorem icmp_lt {a b : Int} (h : a < b) : icmp a b = .lt := match a, b, h with
  | .ofNat _, .ofNat _, h => ncmp_lt.mpr (Int.ofNat_lt.mp h)
  | .negSucc _, .ofNat _, _ => rfl
  | .negSucc _, .negSucc _, h => ncmp_lt.mpr (by omega)
  | .ofNat _, .negSucc _, h => absurd h (by simp only [Int.ofNat_eq_natCast]; omega)

theorem icmp_eq {a b : Int} (h : a = b) : icmp a b = .eq := by
  subst h
  cases a <;> exact ncmp_eq.mpr rfl

theorem ncmp_gt {a b : Nat} (h : b < a) : ncmp a b = .gt := by
  cases e : ncmp a b with
  | gt => rfl
  | lt => have := ncmp_lt.mp e; omega
  | eq => have := ncmp_eq.mp e; omega

theorem icmp_gt {a b : Int} (h : b < a) : icmp a b = .gt := match a, b, h with
  | .ofNat _, .ofNat _, h => ncmp_gt (Int.ofNat_lt.mp h)
  | .ofNat _, .negSucc _, _ => rfl
  | .negSucc _, .negSucc _, h => ncmp_gt (by omega)
  | .negSucc _, .ofNat _, h => absurd h (by simp only [Int.ofNat_eq_natCast]; omega)

/-- What `F0.V11.readS` is, for the three functions that the copies take. -/
theorem read_same {g m} : readS g m = Go.F0.V11.Dom.readS Cmp.run Cmp.domainOf icmp g m := by
  rw [← Go.F0.V11.Dom.readS.same, ← Dom.readS.same, ← Cmp.readS.same]

theorem run_same : F0.V11.run = Cmp.run icmp := Cmp.run.same
end F0.V11.Count
