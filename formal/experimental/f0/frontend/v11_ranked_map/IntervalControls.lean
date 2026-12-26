import Verify

open F0.V11 F0.V11.Sym
namespace Job

-- The upper bounds and conservation imply both lower bounds. Check that
-- they made it into the invariant accepted by the kernel.
example : hint.cube.entails ⟨0, [(-1, 0)]⟩ = true := kernel_rfl%
example : hint.cube.entails ⟨0, [(-1, 1)]⟩ = true := kernel_rfl%

-- Once addition is in range, keep both directions of conservation.
example : hint.cube.entails ⟨-3, [(1, 0), (1, 1)]⟩ = true := kernel_rfl%
example : hint.cube.entails ⟨3, [(-1, 0), (-1, 1)]⟩ = true := kernel_rfl%

-- On the transfer example, the first cell starts at zero and can increase.
-- Reject unsound interval candidates even with a good proof for the original.
def excludesStart : Hint :=
  { hint with cube := hint.cube.know ⟨1, [(-1, 0)]⟩ }

def excludesNext : Hint :=
  { hint with cube := hint.cube.know ⟨0, [(1, 0)]⟩ }

example : startCheck context excludesStart place startFrames start pick startSubs = false := kernel_rfl%
example : stepCheck context excludesNext step = false := kernel_rfl%

end Job
