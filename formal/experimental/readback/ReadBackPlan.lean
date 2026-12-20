import ReadBackProduction
import ReadBackIdentity

namespace F0029.RustSearch.ReadBack.Tests
open _root_.Surface _root_.Surface.Check SourceSem.Fixtures Production Kernel.Plain
open Pipeline.Surface.Tr.Fragment (headerKey)

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
set_option pp.maxSteps 80

deriving instance Lean.ToExpr for SrcUnit
deriving instance Lean.ToExpr for ResolvedModel

/-- Compact, untrusted proposals. The kernel checks the first against the
    selected units, resolved model and substitution before declaration, and
    the second against the full reference map after each body sweep. -/
elab "checkerInput% " role:str : term => do
  let .ok a := Production.select writeRead role.getString | throwError "unknown selection"
  return Lean.toExpr a.data

elab "checkerEdges% " role:str : term => do
  let .ok st := checkModel writeRead role.getString false | throwError "checker refused"
  let .ok (hs,_) := (inUnit 0 fnItems).run st | throwError "missing headers"
  let events := hs.flatMap fun h =>
    let name := headerKey (h.1,h.2.2)
    (st.refs.getD name []).map (name, ·)
  return Lean.toExpr events

structure Plan {p : Packet} {m i h : String} {id : Nat} (x : Identity p m i h id)
    (input : Input) (edges : List Edge) where
  choice : Selected writeRead m
  entry : choice.data = input
  table : choice.table = bindingOf x.admitted.layout
  safe : traversal edges 16 = true

def tailData : Input := checkerInput% "tail"
def tailEdges : List Edge := checkerEdges% "tail"

def tailPlan : Plan tailInput tailData tailEdges where
  choice := (Production.select writeRead "tail").toOption.get (by decide +kernel)
  entry := by kernel_rfl
  table := by kernel_rfl
  safe := by decide +kernel

def zeroData : Input := checkerInput% "zero"
def zeroEdges : List Edge := checkerEdges% "zero"

def zeroPlan : Plan zeroInput zeroData zeroEdges where
  choice := (Production.select writeRead "zero").toOption.get (by decide +kernel)
  entry := by kernel_rfl
  table := by kernel_rfl
  safe := by decide +kernel

end F0029.RustSearch.ReadBack.Tests
