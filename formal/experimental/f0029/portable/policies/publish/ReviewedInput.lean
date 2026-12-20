import PortableInput

namespace Portable

def policy : Policy where
  entry := "publish.spock"
  model := "workers"
  carrier := "Worker"
  stem := "w"
  anchor := 2
  invariant := "State::recorded"
  spanLo := 668
  spanHi := 775
  generated := []
  deadlock := true
  familyRoot := "checkedPublish"
  additionalRoots := [`originalRequest]
  sourceHash := "02a05c013f4586af22f0a21f0ced8958cb4248bb5687340c4cf3f911bc79553d"
  exportHash := "bb6f9cd265024feb9a906ef482ddc5e999f5b5edec54f1ed47cc7248671e270b"
  templatesHash := "99f1bb2779a4efe106d31ab433b62e2ffd80635a552d42d77ee206fad7315bf1"
  checker := "ProductionEndpoints"
  aliases := [("InductionSelect", "DriverSelect"), ("ParametricBase", "RecordBase"),
              ("ParametricStep", "RecordStep")]
  checkerHash := "d6e761c97e7e9190488a526f1a68806403f8887b8fc79597eff00e461f2a731c"

#eval prepare policy

end Portable
