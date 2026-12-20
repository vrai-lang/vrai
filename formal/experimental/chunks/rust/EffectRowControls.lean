import EffectFrontiers

/- Mutate the values *after* input custody and decoding. An input digest
   mismatch or a JSON failure cannot discharge any of these controls. -/
namespace SourceSem.Chunks.Rust.Controls
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem missing : ∀ ys, ¬Agreement twoCounters "m" two.program (two.rows.take 624) ys 625 := by
  intro ys h
  exact (by decide +kernel : (two.rows.take 624).length ≠ 625) h.raw.1

private def repeatFirst {α} : List α → List α
  | x :: _ :: xs => x :: x :: xs
  | xs => xs

private theorem repeat_duplicate {α} (xs : List α) (long : 2 ≤ xs.length) :
    ¬(repeatFirst xs).Nodup := by
  match xs with
  | [] | [_] => contradiction
  | _ :: _ :: _ => exact fun nd => (List.nodup_cons.mp nd).1 List.mem_cons_self

theorem repeated : (repeatFirst order.rows).length = 625 ∧
    ∀ ys, ¬Agreement initOrder "m" order.program (repeatFirst order.rows) ys 625 := by
  refine ⟨by decide +kernel, ?_⟩
  intro ys h
  exact repeat_duplicate order.rows (by decide +kernel) h.raw.2

private def substitute : SpockIR.Val → SpockIR.Val
  | .struct d (.struct _ fs :: rest) => .struct d (.struct d fs :: rest)
  | x => x

private def crossDirect : SpockIR.Val → SpockIR.Val
  | .struct d (l :: r :: xs) => .struct d (r :: l :: xs)
  | x => x

private def copyRight : SpockIR.Val → SpockIR.Val
  | .struct d (_ :: r :: xs) => .struct d (r :: r :: xs)
  | x => x

private def crossKinds : SpockIR.Val → SpockIR.Val
  | .struct d [l, r, .map ((k, x) :: xs)] => .struct d [x, r, .map ((k, l) :: xs)]
  | x => x

private def table (change : List (SpockIR.Val × SpockIR.Val) →
    List (SpockIR.Val × SpockIR.Val)) : SpockIR.Val → SpockIR.Val
  | .struct d [l, r, .map kvs] => .struct d [l, r, .map (change kvs)]
  | x => x

private def crossKeyed := table fun
  | [(k, x), (j, y)] => [(k, y), (j, x)]
  | kvs => kvs

private def changeKey (n : Int) := table fun
  | [a, (_, v)] => [a, (.int n, v)]
  | kvs => kvs

private def raw (i : Nat) := two.rows[i]?.getD (.bool false)

-- Same fields, other nominal id. The IR ordering cannot distinguish them.
theorem wrongHandler :
    SpockIR.Val.cmp (raw 1) (substitute (raw 1)) = .eq ∧
    project shared (substitute (raw 1)) = none ∧
    ¬Agreement twoCounters "m" two.program (two.rows.set 1 (substitute (raw 1))) twoRows 625 := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_⟩
  exact Bool.false_ne_true ((by decide +kernel :
    compareRows shared (two.rows.set 1 (substitute (raw 1))) twoRows = false).symm.trans
    (h.compared two_layout))

theorem badKeys :
    project shared (table (·.take 1) (raw 3)) = none ∧
    project shared (changeKey 0 (raw 3)) = none ∧
    project shared (table List.reverse (raw 3)) = none ∧
    project shared (changeKey 2 (raw 3)) = none := by
  decide +kernel

-- The row tags alone are insufficient if the IR definition at the
-- given id is a different record with exactly the same field layout.
private def alien : SpockIR.Program :=
  { two.program with types := two.program.types.map fun t =>
      if t.name == "Cell" then { t with name := "OtherCell" } else t }

theorem wrongDefinition : layout twoCounters "m" alien = none := by decide +kernel

-- Both swapped values remain valid. Each full list still covers the
-- product, but the crossing is visible at the first asymmetric position.
private theorem crossed (f : SpockIR.Val → SpockIR.Val)
    (bad : compareRows shared (two.rows.map f) twoRows = false) :
    ¬Agreement twoCounters "m" two.program (two.rows.map f) twoRows 625 := by
  intro h
  exact Bool.false_ne_true (bad.symm.trans (h.compared two_layout))

theorem crossedInstances :
    (project shared (crossDirect (raw 1))).isSome = true ∧
    (project shared (crossKeyed (raw 3))).isSome = true ∧
    (project shared (crossKinds (raw 1))).isSome = true ∧
    ¬Agreement twoCounters "m" two.program (two.rows.map crossDirect) twoRows 625 ∧
    ¬Agreement twoCounters "m" two.program (two.rows.map crossKeyed) twoRows 625 ∧
    ¬Agreement twoCounters "m" two.program (two.rows.map crossKinds) twoRows 625 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    crossed _ (by decide +kernel), crossed _ (by decide +kernel),
    crossed _ (by decide +kernel)⟩

theorem substitutedValue :
    (project shared (copyRight (raw 1))).isSome = true ∧
    ¬Agreement twoCounters "m" two.program (two.rows.map copyRight) twoRows 625 :=
  ⟨by decide +kernel, crossed _ (by decide +kernel)⟩

private def swap {α} : List α → List α
  | x :: y :: xs => y :: x :: xs
  | xs => xs

-- Reorder both sides together. The positional relation survives, but
-- both independent singleton initializations disagree with the new head.
theorem wrongStart :
    SameRows shared (swap order.rows) (swap orderRows) ∧
    irStarts order.program ≠ some ((swap order.rows).take 1) ∧
    sourceStarts initOrder "m" ≠ some ((swap orderRows).take 1) ∧
    ¬Agreement initOrder "m" order.program (swap order.rows) (swap orderRows) 625 := by
  have ir : irStarts order.program ≠ some ((swap order.rows).take 1) := by decide +kernel
  refine ⟨?_, ir, by decide +kernel, fun h => ir h.initialIR⟩
  have aux {xs ys} (h : SameRows shared xs ys) : SameRows shared (swap xs) (swap ys) := by
    cases h with
    | nil => exact .nil
    | cons hx t =>
      cases t with
      | nil => exact .cons hx .nil
      | cons hy rest => exact .cons hy (.cons hx rest)
  exact aux order_paired

#print axioms missing
#print axioms repeated
#print axioms wrongHandler
#print axioms badKeys
#print axioms wrongDefinition
#print axioms crossedInstances
#print axioms substitutedValue
#print axioms wrongStart
run_cmd audit ``missing
run_cmd audit ``repeated
run_cmd audit ``wrongHandler
run_cmd audit ``badKeys
run_cmd audit ``wrongDefinition
run_cmd audit ``crossedInstances
run_cmd audit ``substitutedValue
run_cmd audit ``wrongStart
end SourceSem.Chunks.Rust.Controls
