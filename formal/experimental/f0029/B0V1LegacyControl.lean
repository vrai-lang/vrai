import B0V1CopyControl
import Pipeline.Surface.Tr.Model

/-! Distinguish an unused forbidden import from a dependency hidden
    behind an ordinary definition in a theorem's proof. -/
namespace F0029.B0.V1.Control

theorem unused : True := True.intro
def indirect := Pipeline.Surface.Tr.stateless
theorem used : True := consume indirect

end F0029.B0.V1.Control
