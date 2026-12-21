import B1V1Packet
import RustSearchQuotation

namespace B1.V1.Scheduled
open F0029.RustSearch

-- The type quoted on each read. Keep the *observed* outer fields, including
-- the capture digest, even when an issuer and schema were checked already.
-- Byte custody is external. There is no second wire format or reader here.
structure Wrapper extends Retained where
  packet : Packet
  result : Report

deriving instance Lean.ToExpr for Settings
deriving instance Lean.ToExpr for Listing
deriving instance Lean.ToExpr for Retained
deriving instance Lean.ToExpr for NamedReport
deriving instance Lean.ToExpr for Report
deriving instance Lean.ToExpr for Wrapper

def propose (expected : CertifiedRun.Identity) (e : Retained) (p : Packet) (l : Layout) :
    Except String Wrapper := do
  let ⟨t,_⟩ ← components expected e p l
  return ⟨e,p,t⟩

-- Preserve the original JSON text across reads, including any nested
-- graph and program data erased by the semantic projections.
structure WireRead extends Wrapper where
  raw : String
  deriving Lean.ToExpr

def Wrapper.confirms (expected : CertifiedRun.Identity) (l : Layout) (w : Wrapper) : Bool :=
  match components expected w.toRetained w.packet l with
  | .ok actual => decide (actual.val = w.result)
  | .error _ => false

def layoutOf (p : Packet) := (header p.graph p.call).bind (·.layout p.call)

def Wrapper.confirmed (expected : CertifiedRun.Identity) (w : Wrapper) : Bool :=
  (layoutOf w.packet).any (w.confirms expected)

def Wrapper.validate (expected : CertifiedRun.Identity) (l : Layout) (w : Wrapper) :=
  Scheduled.validate expected w.toRetained w.packet l w.result

-- No equality on a projection suffices. Individual validation checks the
-- digest syntax. A second, different well-formed digest must also fail.
structure Paired (expected : CertifiedRun.Identity) (l : Layout)
    (first second : Wrapper) : Prop where
  same : second = first
  confirmed : first.confirms expected l = true

variable {expected : CertifiedRun.Identity} {l : Layout} {first second : Wrapper}

theorem Paired.checked (h : Paired expected l first second)
    (plain : Ordinary second.packet.graph second.packet.call) :
    Checked expected second.toRetained second.packet l second.result := by
  obtain ⟨rfl,pass⟩ := h
  unfold Wrapper.confirms at pass
  split at pass
  · next actual _ =>
      have eq : actual.val = second.result := of_decide_eq_true pass
      exact ⟨eq ▸ actual.property,plain⟩
  · contradiction

theorem Paired.source (h : Paired expected l first second)
    (plain : Ordinary second.packet.graph second.packet.call) :
    second.schema = "vrai.rust-search/3" ∧ second.capture = first.capture ∧
    second.issuer = contract ∧ second.packet = first.packet ∧ second.result = first.result ∧
    ∃ xs ss, rowsAt second.packet xs second.result ∧
      sourceRows second.packet.program xs = some ss ∧
      Certifies second.issuer second.packet.graph second.packet.call l second.result ss := by
  have valid := h.checked plain
  have id := valid.toComponents.identity
  exact ⟨id.1,congrArg (·.capture) h.same,id.2.1,congrArg Wrapper.packet h.same,
    congrArg Wrapper.result h.same,valid.source⟩

#print axioms Paired.source
end B1.V1.Scheduled
