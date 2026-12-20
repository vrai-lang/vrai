import SpecializationReduction

namespace Independence.Cases
open Independence.Source

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option cbv.warning false
attribute [local cbv_opaque] Std.HashMap.insertIfNew
attribute [local cbv_eval] Independence.lookupNew fnNat fnInt fnBool fnSeq fnSet
  branchRule pathRule boolRule blockRule

theorem setsTable (log : Log) : table Family.sets.batch Family.sets.profiles log := by
  cbv <;> simp only [eq_self,and_self]

end Independence.Cases
