import Pipeline.Surface.Tr.Accept

/-! The legacy translator re-exported under a contract namespace. -/
namespace B0Fix.ReExport
export Pipeline.Surface.Tr (accept)
end B0Fix.ReExport

namespace B0Fix.ReExportUse

theorem reExport (g : _root_.Surface.Graph) (m : String) :
    B0Fix.ReExport.accept g m = B0Fix.ReExport.accept g m := rfl

end B0Fix.ReExportUse
