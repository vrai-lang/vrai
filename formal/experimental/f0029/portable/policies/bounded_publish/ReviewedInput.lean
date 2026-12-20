import PortableInput

namespace Portable

def policy : Policy where
  entry := "bounded_publish.spock"
  model := "workers"
  carrier := "Worker"
  stem := "w"
  anchor := 2
  invariant := "State::recorded"
  spanLo := 566
  spanHi := 669
  generated := ["(declared types)"]
  deadlock := true
  familyRoot := "checkedBounded"
  additionalRoots := [`checkedStamp, `stampAnchor]
  sourceHash := "111c1937b8db87d75d499bd4c5562fc16a38370560569ebc10b73b7f54117935"
  exportHash := "fde4f055b4136032679dd4c2cb481c3e30755098b1e58753d53bc0dbcf9d464b"
  templatesHash := "af30bcffc394ace9a9c90f9305f3fe385d3634303e5ab1a11b9fc4897b3b0c29"
  checker := "BoundedEndpoints"
  aliases := [("InductionSelect", "DriverSelect"), ("ParametricBase", "RecordBase"),
              ("ParametricStep", "RecordStep")]
  checkerHash := "c8d06cb15292282e084eea3c6b23818e30f9adf70dba15c67d64a1015d561d42"

#eval prepare policy

end Portable
