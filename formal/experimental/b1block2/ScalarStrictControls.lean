import ScalarSamples
import ScalarRoom

namespace B1.V1.Tests.Calls
open Surface F0029 Strict

set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option pp.maxSteps 100

def start : Point := ⟨7,1,none⟩
def later := sourceGraph% "laterActual"
def nested := sourceGraph% "nestedActual"
def restoreSlot := sourceGraph% "restoreSlot"
def unused := sourceGraph% "unusedFault"
def masked := sourceGraph% "maskedBranch"
def disabled := sourceGraph% "maskedGuard"

example : Proven later "probe" start := exercise ⟨by rfl,by decide +kernel⟩
example : Proven nested "probe" start := exercise ⟨by rfl,by decide +kernel⟩
example : Proven restoreSlot "probe" start := exercise ⟨by rfl,by decide +kernel⟩
example : Proven unused "probe" start := exercise ⟨by rfl,by decide +kernel⟩
example : Proven masked "probe" start := exercise ⟨by rfl,by decide +kernel⟩

-- Compare the actual direct RHS, including the source gap at too little fuel.
def rhsCheck (g : Graph) (point : Point) (expected : Option Int) : Bool := Id.run do
  let some s := locate g "probe" point | return false
  let p := s.atCall
  let some t := Machine.expression s.reader.layout true s.reader.locals none s.rhs | return false
  let source := SourceSem.eval (p.fuel+1) p.ctx p.env s.rhs
  let machine := t.evalIn p.depth p.calls s.machine
  let some c := prepare p s.reader s.rhs | return false
  unless decide (SourceSem.eval 1 p.ctx p.env s.rhs = .gap .fuel) &&
      !checkParts {p with fuel := 0} s.machine s.reader s.rhs &&
      !checkParts p s.machine {s.reader with fuel := 0} s.rhs do return false
  return match expected, children p s.machine c.args with
  | some z, some (.values _ _) =>
    decide (source = .ok (.int z)) && decide (machine = .ok (.int z))
  | none, some .fault => decide (source = .fault) && decide (machine = .err)
  | _, _ => false

example : [later,nested,restoreSlot].all (fun g => rhsCheck g start (some 7)) = true :=
  by decide +kernel
example : rhsCheck unused start none = true ∧ rhsCheck unused ⟨7,0,none⟩ (some 0) = true :=
  by decide +kernel
example : rhsCheck masked start (some 0) = true ∧ rhsCheck masked ⟨7,2,none⟩ none = true :=
  by decide +kernel

def exactStep (g : Graph) (m : String) (point : Point) (xs : List Point) (fault : Bool)
    (initial : Bool := false) : Bool := Id.run do
  let .ready ctx starts := SourceSem.load g m | return false
  let some src := Machine.readSource g m | return false
  if initial then
    unless decide (starts = [point.source ctx]) && decide (src.initial = ([point.machine],false))
      do return false
  return decide (SourceSem.step ctx (point.source ctx) = .done (xs.map (·.source ctx)) fault) &&
    decide (src.successors point.machine = (xs.map Point.machine,fault))

example : exactStep unused "probe" start [] true true = true ∧
    exactStep disabled "probe" start [] false true = true ∧
    exactStep disabled "probe" ⟨0,1,none⟩ [] true = true := by decide +kernel

#eval show IO Unit from do
  for (id,xs,fault) in [("laterActual",[start],false),("nestedActual",[start],false),
      ("restoreSlot",[start],false),("unusedFault",[],true),("maskedGuard",[],false),
      ("maskedBranch",[Point.mk 0 1 none],false)] do
    let g ← load id
    let some q := classify g (strict "probe") | throw (IO.userError s!"{id} admission")
    unless cross g (strict "probe") q.reading.layout &&
        (Surface.Check.checkModel g "probe" false).toOption.isSome &&
        (Machine.produce g "probe").isSome && exactStep g "probe" start xs fault true do
      throw (IO.userError s!"{id} crossing, ordinary, production or transition")
    IO.println s!"{id} candidates={xs.length} fault={fault}"

end B1.V1.Tests.Calls
