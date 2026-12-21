import B1Violation
import B1SafetyControls

namespace B1.V1.Violation.Tests
open Surface F0029
open SetupProof.Controls (idAt int invocation write permuted)
open PreLoad.Tests (mixed row)
open Bridge.Tests (clear view)
open Safety.Tests (nextBody blocked sibling update)
open Production.Controls (sample cmd)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 100

-- Keep both identical requests (including their written spans).
def ask (g : Graph) (test : Expr) :=
  LoadProof.Tests.change g fun items => items.map fun
    | .impl i => .impl {i with items := i.items.map fun f =>
        if f.name.text == "valid" then {f with body := .mk [] test default} else f}
    | it => it

def failBoth (g : Graph) := ask g (.mk (.bool false) default)
def why (i : Nat) := Finite.Failure.invariant i (1+i) "State" "valid"
def current (x : String) : Expr := .mk (.field (.mk .selfValue default) (idAt x)) default
def route := [view clear,view (row 2)]
def single := [view (row 2)]
def clean := ask (mixed 2) (current "live")

-- x starts at 2 and ends at 0. Only the prefix overflows. The other
-- arm yields the same genuine successor as in the clean control.
def faulty :=
  let rhs := Expr.mk (.binary .add (int 9223372036854775807) (current "x")) default
  ask (nextBody [] (.mk (.any [] (.arms [update rhs,write permuted])) default)) (current "live")

def inspect (g : Graph) (tr : List TypedTLA.Val) (why : Finite.Failure) := do
  let k ← Machine.produce g invocation.model
  let v ← tr.head?
  return (Pipeline.isTraceB k.model tr,tr.tail.all (fun w => !Pipeline.badAt k.model w),
    Finite.diagnose k v,Finite.accepts k (.failure why tr))

def Bridged (g : Graph) (tr : List TypedTLA.Val) : Prop :=
  ∃ h q k ss, Located h q invocation (g := g) k 0 1 "State" "valid" ∧
    Projects (SetupProof.columns h.state) h.state.name.text tr ss ∧
    SourceSem.Replay g invocation.model ss (.predicateFalse 1)

private theorem exercise {g tr} (hit : (classify g invocation).isSome)
    (obs : inspect g tr (why 0) = some (true,true,some (why 0),true)) :
    Bridged g tr := by
  obtain ⟨_,⟨_,s⟩,room⟩ := eligible_iff.mp hit
  simp only [inspect,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,
    Prod.mk.injEq] at obs
  obtain ⟨k,_,_,_,_,_,_,ok⟩ := obs
  obtain ⟨site,ss,ident,replay⟩ := produced s room ok
  exact ⟨_,_,k,ss,site,ident,SourceSem.checkReplay_sound replay⟩

-- When the step is stuck with deadlock enabled, two false slots still
-- select the first written occurrence. The second really is false too.
theorem duplicate :
    inspect (failBoth blocked) single (why 0) = some (true,true,some (why 0),true) ∧
    inspect (failBoth blocked) single (why 1) = some (true,true,some (why 0),false) ∧
    inspect blocked single (why 0) = some (true,true,some .deadlock,false) ∧
    SourceSem.checkReported (failBoth blocked) invocation.model [row 2] (.predicateFalse 1) = true ∧
    SourceSem.checkReported (failBoth blocked) invocation.model [row 2] (.predicateFalse 2) = false :=
  ⟨by rfl',by rfl',by rfl',by rfl',by rfl'⟩

theorem stuckPath : Bridged (failBoth blocked) single :=
  exercise (g := failBoth blocked) (tr := single) (by decide +kernel) duplicate.1

theorem edges :
    inspect clean route (why 0) = some (true,true,some (why 0),true) ∧
    inspect clean (route ++ single) (why 0) = some (false,true,some (why 0),false) ∧
    inspect faulty route (why 0) = some (true,false,some (why 0),false) ∧
    SourceSem.checkReported clean invocation.model [row 2,clear] (.predicateFalse 1) = true ∧
    SourceSem.checkReplay clean invocation.model [row 2,row 2,clear] (.predicateFalse 1) = false ∧
    SourceSem.checkReplay faulty invocation.model [row 2,clear] (.predicateFalse 1) = false :=
  ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by rfl'⟩

theorem actualPath : Bridged clean route :=
  exercise (g := clean) (tr := route) (by decide +kernel) edges.1

-- Both orders are checked on the original sources. Engine priority
-- conflicts are real refusals even when the named predicate is false.
theorem conflicts :
    (classify faulty invocation).isSome ∧
    (classify (failBoth sibling) invocation).isSome ∧
    inspect (failBoth sibling) single (why 0) = some (true,true,some .stepFault,false) ∧
    SourceSem.agreeAt (failBoth sibling) invocation.model [row 2] = false ∧
    SourceSem.checkReplay (failBoth sibling) invocation.model [row 2] (.predicateFalse 1) = false ∧
    SourceSem.checkReplay (failBoth sibling) invocation.model [row 2] .stepFault = true ∧
    SourceSem.checkReported (failBoth sibling) invocation.model [row 2] .stepFault = false :=
  ⟨by decide +kernel,by decide +kernel,by rfl',by rfl',by rfl',by rfl',by rfl'⟩

-- A false q in slot 0 with a later faulting p and another q. The
-- earlier false cannot be credited, and engine order disagrees.
theorem predicate :
    SourceSem.agreeAt (sample true) cmd.model [.record "Switch" ["count"] (.ofList [.int 1])] = false ∧
    ((Machine.produce (sample true) cmd.model).map fun k =>
      (Finite.diagnose k (.int 1),Finite.accepts k
        (.failure (.invariant 0 0 "Switch" "q") [.int 1]))) = some (some (.predicateFault 1),false) ∧
    Safety.Tests.initial (SourceSem.load (sample true) cmd.model) = some (.ok (some (.predicateFault 1))) :=
  ⟨by rfl',by rfl',by rfl'⟩

theorem generated :
    (classify (failBoth (mixed 3)) invocation).isSome ∧
    inspect (failBoth (mixed 3)) [view (row 3)] (why 0) = some (true,true,some .generated,false) ∧
    SourceSem.checkReported (failBoth (mixed 3)) invocation.model [row 3] (.predicateFalse 0) = true ∧
    SourceSem.checkReported (failBoth (mixed 3)) invocation.model [row 3] (.predicateFalse 1) = false :=
  ⟨by decide +kernel,by rfl',by rfl',by rfl'⟩

#print axioms duplicate
#print axioms stuckPath
#print axioms edges
#print axioms actualPath
#print axioms conflicts
#print axioms predicate
#print axioms generated
end B1.V1.Violation.Tests
