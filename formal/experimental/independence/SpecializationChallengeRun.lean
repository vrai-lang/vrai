import SpecializationChallengeCorrupt

open Independence.Discovery.Challenge

#eval show IO Unit from do
  let some test := (← IO.currentDir).fileName | throw (IO.userError "missing control name")
  if test == "budgets" then budgets else corrupt test
