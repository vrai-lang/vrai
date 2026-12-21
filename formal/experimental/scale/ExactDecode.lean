import RustSearchPacket
import Unique

/- Derive the executable term from the one shared decoder by a proved rewrite.
   No surface parser, wire checks, settings or error cases are copied here. -/
namespace F0029.RustSearch.Scale
open SpockIR

private def key (x : Val) := (encodeVal x).compress

private theorem unique (xs : List Val) : decide xs.Nodup = Unique.check key xs :=
  (Unique.check_eq key xs).symm

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
def specialized : { f : Lean.Json → Except String Packet // f = decode } := by
  unfold decode
  simp only [unique]
  exact ⟨_, rfl⟩

theorem exact_decode (raw : Lean.Json) : specialized.val raw = decode raw :=
  congrFun specialized.property raw

-- Different nominal identities compare equal under the ordinary IR ordering.
#guard Unique.check (fun _ => "") [Val.atom 3 0, Val.atom 4 0]
#guard !Unique.check (fun _ => "") [Val.atom 3 0, Val.atom 4 0, Val.atom 3 0]
#print axioms exact_decode
end F0029.RustSearch.Scale
