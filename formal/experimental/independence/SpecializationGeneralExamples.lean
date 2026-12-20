import SpecializationGeneralFresh
import Pipeline.Surface.Tr.Model

/-! Executable checks for the held-out declarations. A failed translation
is separate from a fault returned by the evaluator. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

namespace Fresh
open Pipeline.Surface.Tr

/-- A colliding declaration, a duplicate method, wrong arity, missing
parameter, bad bound predecessor and two recorded paths at one span. -/
def collision : Catalog := ⟨2,fun _ => east⟩
def duplicate : Catalog := ⟨1,fun _ => {west with methods := [retain,retain]}⟩
def overlap : Decl :=
  {method := "pick"
   params := [("enabled",.fixed .bool),("x",.var),("y",.var)]
   tail := .mk (.if_ (refAt "enabled" 3) (.mk [] (refAt "x" 8) (atPos 6))
     (some (refAt "y" 8))) (atPos 1)}

theorem reject :
    Infer.accepts collision [closed] = false ∧
    Infer.accepts duplicate [peer] = false ∧
    Infer.accepts catalog [{closed with extra := none}] = false ∧
    Infer.method .int {retain with params := []} = false ∧
    Infer.accepts catalog [{closed with extra := some (interval 0 (-9223372036854775808) 240 true)}]
      = false ∧
    Infer.method .nat overlap = false := by
  decide +kernel

/-- These executable guards observe the real production checker and
translator in addition to the universal proofs in Fresh.accepted. -/
def evaluate (xs : List Call) (q : Call) (name : String) (live : TypedTLA.Val)
    (online := true) : Except String TypedTLA.EvalRes := do
  let key := (catalog.spec q).name ++ "::" ++ name
  let e ← catalog.batch.code xs key 100
  let env : TypedTLA.ValEnv
    | "online" => some (.bool online)
    | "warm" => some (.bool false)
    | "queued" => some (.bool true)
    | "live" => some live
    | "saved" => some (.int 7)
    | "fallback" => some (.int 9)
    | _ => none
  return TypedTLA.evalM F0029.cfg .empty env e

def result (v : Except String TypedTLA.EvalRes) (expected : TypedTLA.EvalRes) : Bool :=
  match v with
  | .ok actual => decide (actual = expected)
  | .error _ => false

def outcomes (xs : List Call) :=
  result (evaluate xs closed "route" (.int (-1))) .err &&
  result (evaluate xs opened "route" (.int (-1)) false) (.ok (.int 9)) &&
  result (evaluate xs signed "route" (.int (-1))) (.ok (.int (-1))) &&
  result (evaluate xs shifted "route" (.int 4)) (.ok (.int 4)) &&
  result (evaluate xs peer "route" (.int 5)) (.ok (.int 5)) &&
  result (evaluate xs flag "route" (.bool false)) (.ok (.bool false)) &&
  result (evaluate xs series "retain" (.seq [.int 8])) (.ok (.seq [.int 8]))

#guard outcomes left
#guard outcomes right

def refused (xs : List Call) :=
  match catalog.batch.code xs ((catalog.spec closed).key (route (.fixed .int))) 0 with
  | .error msg => msg == "translator: out of fuel"
  | .ok _ => false

#guard refused left && refused right

def low : Call := ⟨1,1,.nat,some (interval 1 3 260),atPos 258⟩

/-- Observe both consumers after actual specialization allocation and
pending work. Neither a missing entry nor a failed translation can pass. -/
def rangeResult (xs : List Call) (lo hi : Int) (expected : List Int) : Bool := Id.run do
  let .ok s := catalog.batch.check xs | return false
  let ty := Surface.Check.Ty.range (toString lo) (toString hi)
  let .ok d := tyDom 4 .empty (fun _ => none) {st := s,unit := 1,fn := "sample"} ty
    | return false
  let .ok (some check) := typeOkOf s ty .int 1 | return false
  let accepts := fun n => TypedTLA.evalM F0029.cfg .empty (Pipeline.Model.env (.int n)) check.e
  return TypedTLA.evalM F0029.cfg .empty (fun _ => none) d.tm.e ==
      .ok (.set (expected.map TypedTLA.Val.int)) &&
    accepts lo == .ok (.bool true) && accepts (hi+1) == .ok (.bool false)

#guard rangeResult left 0 1 [0,1]
#guard rangeResult right 0 1 [0,1]

-- #584. The first entry at key 1 may be an exclusive upper, the target
-- lower itself, or an inclusive upper. The same holds on cache hits.
#guard rangeResult [opened,low] 1 3 [1,2,3]
#guard rangeResult [low,opened] 1 3 [1,2,3]
#guard rangeResult [closed,low] 1 3 [1,2,3]
#guard rangeResult [opened,closed,low,opened,low] 1 3 [1,2,3]

-- Both target keys coincide. The second spelling hits the first one's ID.
def single : Call := {low with extra := some (interval 1 1 280)}
def singleOpen : Call := {low with extra := some (interval 1 2 300 true)}
#guard rangeResult [opened,single,singleOpen] 1 1 [1]
#guard rangeResult [singleOpen,opened,single] 1 1 [1]

-- MIN is a valid predecessor, and MAX is a valid exclusive upper literal.
private def top : Int := 9223372036854775808
def edge (n : Int) : List Call :=
  [{opened with extra := some (interval 0 (n+1) 320 true)},
   {low with extra := some (interval n n 340)}]

#guard rangeResult (edge (-top)) (-top) (-top) [-top]
#guard rangeResult (edge (top-2)) (top-2) (top-2) [top-2]
#guard rangeResult (edge (-top)).reverse (-top) (-top) [-top]
#guard rangeResult (edge (top-2)).reverse (top-2) (top-2) [top-2]

/-- A single source check covers every order and repetition of the calls
above, including added unrelated specializations from the original batch. -/
def rangeVocabulary := [low,single,singleOpen] ++ edge (-top) ++ edge (top-2) ++ vocabulary

theorem roles : Accepted catalog rangeVocabulary :=
  Infer.certify (by decide +kernel)

end Fresh

end Independence.General
