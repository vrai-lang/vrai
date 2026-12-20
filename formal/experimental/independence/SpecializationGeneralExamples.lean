import SpecializationGeneralFresh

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

def domain (xs : List Call) (lo hi : String) : Except String TypedTLA.EvalRes := do
  let s ← (catalog.batch.check xs).mapError (·.msg)
  let values ← tyDom 100 .empty (fun _ => none) {st := s,unit := 1,fn := "sample"} (.range lo hi)
  return TypedTLA.evalM F0029.cfg .empty (fun _ => none) values.tm.e

#guard result (domain left "0" "1") (.ok (.set [.int 0,.int 1]))
#guard result (domain right "0" "1") (.ok (.set [.int 0,.int 1]))
#guard result (domain [low,opened] "1" "3") (.ok (.set [.int 1,.int 2,.int 3]))

/-- The order-sensitive lower-bound consumer lies outside selector method
translation. Keep this comparison visible without requiring the bug to
remain in production. tyDom discards the lower entry's exclusive flag. -/
def lowerComparison := (domain [opened,low] "1" "3",domain [low,opened] "1" "3")
#eval lowerComparison

end Fresh

end Independence.General
