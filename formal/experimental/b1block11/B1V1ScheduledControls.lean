import B1V1Samples

namespace B1.V1.Scheduled.Sample

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 100

theorem reordered :
    (scope front.graph (call front)).isSome = false ∧
    test front 1 = some (false,1,true) ∧ test front 0 = some (false,0,false) :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem retained : test die 0 = some (true,1,true) ∧
    test conflict 0 = some (true,0,false) ∧ test both 0 = some (true,0,true) ∧
    test stuck 0 = some (true,0,false) :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end B1.V1.Scheduled.Sample
