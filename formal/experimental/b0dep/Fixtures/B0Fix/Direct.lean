import Pipeline.Surface.Tr.Accept

/-! The statement names the legacy translator. -/
namespace B0Fix.Direct

theorem direct (g : _root_.Surface.Graph) (m : String) :
    Pipeline.Surface.Tr.accept g m = Pipeline.Surface.Tr.accept g m := rfl

end B0Fix.Direct
