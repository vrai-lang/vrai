import PortableInput

namespace Portable

def policy : Policy where
  entry := "tcommit.spock"
  model := "three_rms"
  carrier := "RM"
  stem := "r"
  anchor := 3
  invariant := "State::consistent"
  spanLo := 1347
  spanHi := 1483
  generated := []
  deadlock := false
  familyRoot := "checkedCommit"
  additionalRoots := [`originalRequest, `commitPolicy, `checkedManagers]
  sourceHash := "24f339d4ea4cc69cc73d68e69d51a799c8ef520e22af381c583bfae10e08f831"
  exportHash := "4535f85361fa4eee94dc7d26f432b7d2608626a2764984847cefa5065c62e71b"
  templatesHash := "26c22a84a50a1bc73f04f7e6276626ae9003883c94f84107f90ef4fc0f55f402"
  checker := "TcommitEndpoints"
  aliases := [("InductionSelect", "DriverSelect")]
  checkerHash := "1eb9b7d4719d102045295e8874cb97a4f58e884d7b39aca606329abbc9ee7812"

#eval prepare policy

end Portable
