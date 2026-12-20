import RustFamilyInventory
import RustSearchSweep

/- This endpoint has the same type as the Lost Update endpoint. Its
   dependencies include the production plain check and the aligned
   production translation of the exact packet. -/
namespace F0029.RustSearch.Kernel
set_option Elab.async false
set_option maxRecDepth 32768

theorem established : Established capture.1 capture.2.2 :=
  Anchor.attachFamily Plain.acceptance (fun _ c => (Anchor.alignment c).1)

#print axioms established
run_cmd Induction.audit ``established
end F0029.RustSearch.Kernel
