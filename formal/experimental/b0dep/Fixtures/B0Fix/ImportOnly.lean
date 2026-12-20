import Pipeline.Model
import Pipeline.Surface.Verify

/-! A clean theorem in a module that imports the legacy verifier without using it. -/
namespace B0Fix.ImportOnly

theorem importOnly (M : Pipeline.Model) (h : Pipeline.Safe M) : Pipeline.Safe M := h

end B0Fix.ImportOnly
