import B1Ordinary
open B1Feas Surface Surface.Check

#eval do
  let .ok s := checkModel die "die_hard" false | throw (IO.userError "ordinary Die Hard")
  let .ok t := checkModel chain "probe" false | throw (IO.userError "ordinary chain")
  let a := "State::next"
  unless s.refs.toList == [(a,["min","min"])] &&
      t.refs.getD "S::next" [] == ["cap"] && t.refs.getD "cap" [] == ["min"] do
    throw (IO.userError "unexpected ordinary reference graph")
  let pop := fun fuel => finish (fun n => s.refs.getD n []) a fuel [] (s.refs.getD a [])
  unless pop 2 == none && pop 3 == some ["min"] do
    throw (IO.userError "lost a duplicate pop or final empty check")
  for (refs : Refs) in ([s.refs.insert "min" [a],s.refs.insert a [a]] : List Refs) do
    unless (finish (fun n => refs.getD n []) a checkDepth [] (refs.getD a [])).isNone do
      throw (IO.userError "cycle certificate accepted")
    let .error e := markRecursion.run {s with refs} | throw (IO.userError "cycle accepted")
    unless e.msg.contains "reaches itself" do throw (IO.userError e.msg)
  IO.println s!"ordinary references {s.refs.toList}, {t.refs.toList}, cycles rejected"
