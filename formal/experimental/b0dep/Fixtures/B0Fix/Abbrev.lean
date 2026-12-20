import Pipeline.Surface.Tr.Accept

/-! A contract-named wrapper around the legacy translator. -/
namespace B0Fix.Abbrev

abbrev translate := @Pipeline.Surface.Tr.accept

theorem wrapped (g : _root_.Surface.Graph) (m : String) : translate g m = translate g m := rfl

end B0Fix.Abbrev
