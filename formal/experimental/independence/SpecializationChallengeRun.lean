import SpecializationChallenge

open Independence.Discovery.Challenge

#eval show IO Unit from do
  match ← IO.FS.readFile "case.txt" with
  | "budgets" => budgets
  | other => throw (IO.userError s!"unknown challenge {other}")
