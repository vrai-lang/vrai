import CanonicalInduction
import TupleScatter
import TupleTimer
import Surface.Json

open TupleProof F0.Canonical

-- Diagnose the missing representation only after all strategies declined.
private def layouts (c : Context) : String :=
  let tuple := if (schema c.ctx.frame).isSome then "tuple" else "-"
  let map := if (FiniteMap.schema c.ctx).isSome then "map" else "-"
  let scalar := if (Dispatch.column c.ctx.frame).isSome then "scalar" else "-"
  s!"{tuple}/{map}/{scalar}"

private def exclusions (c : Context) : String :=
  match c.coverage with
  | .full => "-"
  | .projected settings pending =>
    let es := settings.map fun (key,i) => s!"{key}@{i}"
    let rs := pending.map fun (i,s,f) =>
      s!"refines@{i}:{String.intercalate "::" s}:{String.intercalate "::" f}"
    String.intercalate "," (es ++ rs)

#eval show IO Unit from do
  for line in (← IO.FS.lines "graphs") do
    let .ok g := Lean.Json.parse line >>= Surface.decodeGraph | throw (IO.userError "decode")
    for m in g.models do
      let (result,n,excluded,available) := match F0.Canonical.read g m with
        | .error (.gap (.frame e)) => ("gap: " ++ e,0,"-","-")
        | .error _ => ("refused",0,"-","-")
        | .ok c =>
          let strategy := match selectContext c.ctx c.starts with
            | some (.tuple _) => "tuple"
            | some (.finiteMap _) => "map"
            | some (.dispatch _ none) => "dispatch"
            | _ => if (Scatter.proposeLayout c).isSome then "scatter"
              else if (Timer.proposeLayout c).isSome then "timer" else "unsupported"
          (strategy,c.starts.length,exclusions c,if strategy = "unsupported" then layouts c else "-")
      IO.println s!"ROW\t{g.entry}\t{m}\t{result}\t{n}\t{excluded}\t{available}"
