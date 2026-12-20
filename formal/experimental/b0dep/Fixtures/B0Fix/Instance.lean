import Pipeline.Surface.Tr.Accept

/-! The legacy translator reached through a type-class instance field. -/
namespace B0Fix.Instance

class Translator (α : Type) where
  run : _root_.Surface.Graph → String → α

instance : Translator (Pipeline.Surface.Tr.E Pipeline.Surface.Tr.TFull) where
  run := Pipeline.Surface.Tr.accept

theorem viaInstance (g : _root_.Surface.Graph) (m : String) :
    (Translator.run g m : Pipeline.Surface.Tr.E Pipeline.Surface.Tr.TFull) =
      Translator.run g m := rfl

end B0Fix.Instance
