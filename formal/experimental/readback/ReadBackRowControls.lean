import ReadBackRows
import ReadBackIRControls

namespace F0029.RustSearch.ReadBack.Tests

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def size (p : Packet) := (admit p).map fun a => a.more.length + 1

theorem inputs : size tail = some 13 ∧ size zero = some 2 := by decide +kernel

def first (p : Packet) := (raw p.answer).head?

theorem erasedCollision : first tail ≠ first zero ∧
    (first tail).map (Pipeline.Lowering.bk tail.program) =
    (first zero).map (Pipeline.Lowering.bk zero.program) := by decide +kernel

open SpockIR

def replaceFirst (p other : Packet) : Packet :=
  match first other, p.answer with
  | some x, .closure (_ :: xs) => {p with answer := .closure (x :: xs)}
  | some x, .invariant name (_ :: xs) => {p with answer := .invariant name (x :: xs)}
  | _, _ => p

def reads (p : Packet) := (do
  let l ← source p.graph p.id.model
  readRows p l (← nominal l p.program) (raw p.answer)).isSome

/-- Exchange the actual rows without changing the source or executed IR.
    Refusal is already forced by the nominal map reader. -/
theorem crossedRows :
    reads (replaceFirst tail zero) = false ∧ reads (replaceFirst zero tail) = false ∧
    size (replaceFirst tail zero) = none ∧ size (replaceFirst zero tail) = none := by
  decide +kernel

abbrev Cells := List (Val × Val)

def alter (f : Cells → Cells) : Val → Val
  | .struct s xs => .struct s (xs.map fun | .map cells => .map (f cells) | v => v)
  | v => v

/-- Mutate a noninitial row, so the check cannot be satisfied by comparing
    the singleton starts alone. -/
def later (f : Cells → Cells) : Packet :=
  match tail.answer with
  | .closure (v :: x :: xs) => {tail with answer := .closure (v :: alter f x :: xs)}
  | _ => tail

def swapKeys : Cells → Cells
  | [(i,x),(j,y)] => [(j,x),(i,y)]
  | xs => xs

theorem malformed :
    size (later swapKeys) = none ∧ size (later List.tail) = none ∧
    size (later fun xs => xs.take 1 ++ xs.take 1) = none ∧
    size (later fun xs => xs.map fun (_,v) => (.atom 9 0,v)) = none ∧
    size (later fun xs => xs.map fun (key,_) => (key,.struct 3 [.int 0])) = none := by
  decide +kernel

/-- A well-tagged but noninitial state also fails. -/
def reversed : Packet := {zero with answer := .invariant "State::read_back" (raw zero.answer).reverse}
theorem order : reads reversed = true ∧ size reversed = none := by decide +kernel

end F0029.RustSearch.ReadBack.Tests
