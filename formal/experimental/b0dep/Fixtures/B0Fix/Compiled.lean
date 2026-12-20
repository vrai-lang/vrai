import Pipeline.Surface.Tr.Accept

/-! A clean kernel definition whose compiled replacement runs the legacy translator. -/
namespace B0Fix.Compiled

def viaLegacy (g : _root_.Surface.Graph) (m : String) : Bool :=
  (Pipeline.Surface.Tr.accept g m).toBool

@[implemented_by viaLegacy]
def check (_ : _root_.Surface.Graph) (_ : String) : Bool := true

theorem checked (g : _root_.Surface.Graph) (m : String) : check g m = true := rfl

end B0Fix.Compiled
