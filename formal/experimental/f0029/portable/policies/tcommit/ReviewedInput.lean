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
  templatesHash := "7dd5a2ea24324046fe7a9a4271262c00e5f1c7720aa4201af4d554d4999ec972"
  checker := "TcommitEndpoints"
  aliases := [("InductionSelect", "DriverSelect")]
  checkerHash := "1eb9b7d4719d102045295e8874cb97a4f58e884d7b39aca606329abbc9ee7812"

#eval prepare policy

end Portable
