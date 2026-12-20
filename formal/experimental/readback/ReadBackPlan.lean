import ReadBackProposals
import ReadBackProduction
import ReadBackIdentity

namespace F0029.RustSearch.ReadBack.Tests
open _root_.Surface _root_.Surface.Check SourceSem.Fixtures Production Kernel.Plain
open Pipeline.Surface.Tr.Fragment (headerKey)

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
set_option pp.maxSteps 80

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
