import B1SafetyProduced
import ProductionControls
import B1BridgeControls

namespace B1.V1.Safety.Tests
open Surface F0029
open SetupProof.Controls (idAt int invocation permuted write)
open PreLoad.Tests (mixed row)
open Bridge.Tests (clear)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

-- Check both implications on the actual producer, including its load.
def SafeCase (g : Graph) (c : _root_.Scope.Invocation) :=
  ∃ k, Machine.produce g c.model = some k ∧ Finite.ready k = true ∧
    SourceSem.Safe g c.model ∧ Pipeline.Safe k.model ∧ k.source.safe

def Failing (g : Graph) (c : _root_.Scope.Invocation) :=
  ∃ k, Machine.produce g c.model = some k ∧ Finite.ready k = true ∧
    ¬ SourceSem.Safe g c.model ∧ ¬ Pipeline.Safe k.model ∧ ¬ k.source.safe

private theorem yes {g c states} (hit : (classify g c).isSome)
    (closure : SourceSem.checkSafe g c.model states = true) : SafeCase g c := by
  obtain ⟨_,⟨_,s⟩,room⟩ := eligible_iff.mp hit
  obtain ⟨k,prod,ready,model,source⟩ := produced s room
  have safe := SourceSem.checkSafe_sound closure
  exact ⟨k,prod,ready,safe,model.mp safe,source.mp safe⟩

-- Observe a real failure at the original start. A failed closure test
-- alone would be insufficient, even in a negative regression.
def initial : SourceSem.Loaded → Option (SourceSem.Res (Option SourceSem.Failure))
  | .ready ctx [v] => some (SourceSem.diagnose ctx v)
  | _ => none

private theorem no {g c} (hit : (classify g c).isSome) (why : SourceSem.Failure)
    (fail : initial (SourceSem.load g c.model) = some (.ok (some why))) : Failing g c := by
  obtain ⟨_,⟨_,s⟩,room⟩ := eligible_iff.mp hit
  obtain ⟨k,prod,ready,model,source⟩ := produced s room
  have bad : ¬ SourceSem.Safe g c.model := by
    unfold SourceSem.Safe
    unfold initial at fail
    split at fail <;> try contradiction
    next ctx v loaded =>
      rw [loaded]
      intro ok
      have deny := ok v (.start List.mem_cons_self)
      rw [deny] at fail
      cases fail
  exact ⟨k,prod,ready,bad,fun ok => bad (model.mpr ok),fun ok => bad (source.mpr ok)⟩

def nextBody (ss : List Stmt) (tail : Expr) :=
  LoadProof.Tests.change (mixed 2) fun items => items.map fun
    | .impl i => .impl {i with items := i.items.map fun f =>
        if f.name.text == "next" then {f with body := .mk ss tail default} else f}
    | it => it

def update (v : Expr) : Expr := .mk (.struct ⟨[idAt "State"],default⟩ []
  [(idAt "x",some v)] (some (.mk .selfValue default))) default

def stay := update (int 2)
def loop := nextBody [] (.mk (.any [] (.arms [stay,stay])) default)
def blocked := nextBody [.require (.mk (.bool false) default) default] stay
def overflow := update (.mk (.binary .add (int 9223372036854775807) (int 1)) default)
def sibling := nextBody [] (.mk (.any [] (.arms [overflow,write permuted])) default)

theorem twoStates : SafeCase (mixed 2) invocation :=
  yes (states := [row 2,clear]) (by decide +kernel) (by rfl')

theorem selfLoop : SafeCase loop invocation :=
  yes (states := [row 2]) (by decide +kernel) (by rfl')

theorem stuck : Failing blocked invocation :=
  no (by decide +kernel) .deadlock (by rfl')

theorem rangeStart : Failing (mixed 3) invocation :=
  no (by decide +kernel) (.predicateFalse 0) (by rfl')

theorem mixedFault : Failing sibling invocation :=
  no (by decide +kernel) .stepFault (by rfl')

-- The two q requests have identical written spans. The false value in
-- slot 0 cannot hide the fault in slot 1. All three slots are present.
open Production.Controls (sample cmd)
theorem repeated : Failing (sample true) cmd :=
  no (by decide +kernel) (.predicateFault 1) (by rfl')

#print axioms twoStates
#print axioms selfLoop
#print axioms stuck
#print axioms rangeStart
#print axioms mixedFault
#print axioms repeated

-- Force the emitted model too. In particular the unsuccessful case
-- with a sibling must keep that sibling, not just the step-fault bit.
private def inspect (g : Graph) (c : _root_.Scope.Invocation) := do
  let k ← Machine.produce g c.model
  let ([v],false) := k.model.evA (fun _ => none) k.model.init | none
  let env := Pipeline.Model.env v
  return (k.model.deadlock,k.source.index 0,k.model.evA env k.model.next,
    k.model.invs.map (k.model.ev env))

private def tt := TypedTLA.EvalRes.ok (.bool true)
private def ff := TypedTLA.EvalRes.ok (.bool false)

theorem emitted :
    let v := Bridge.Tests.view (row 2)
    let other := Bridge.Tests.view clear
    inspect loop invocation = some (true,1,([v,v],false),[tt,tt,tt]) ∧
    inspect blocked invocation = some (true,1,([],false),[tt,tt,tt]) ∧
    inspect sibling invocation = some (true,1,([other],true),[tt,tt,tt]) ∧
    inspect (mixed 3) invocation = some (true,1,([other],false),[ff,tt,tt]) ∧
    inspect (sample true) cmd = some (true,0,([.int 1],false),[ff,.err,ff]) := by
  exact ⟨by rfl',by rfl',by rfl',by rfl',by rfl'⟩

#print axioms emitted
end B1.V1.Safety.Tests
