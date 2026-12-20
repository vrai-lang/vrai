import Pipeline.Model
import Pipeline.Surface.Tr.Accept

/-! A clean statement whose proof term mentions the legacy translator. -/
namespace B0Fix.ProofOnly

theorem proofOnly (M : Pipeline.Model) (h : Pipeline.Safe M) : Pipeline.Safe M :=
  (fun (_ : _root_.Surface.Graph → String → _) => h) Pipeline.Surface.Tr.accept

end B0Fix.ProofOnly
