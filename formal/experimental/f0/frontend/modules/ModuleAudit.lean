import ModuleResolve
import Surface.Json
import B0V1Inventory
import Lean.Util.CollectAxioms

open F0.Modules Surface

private def ensure (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

private def refused (label why : String) (g : Graph) : IO Unit := do
  let .error msg := resolve g "selected" | throw (IO.userError s!"accepted {label}")
  ensure (msg == why && (loaded g "selected").isNone) s!"{label}: unexpected {msg}"
  IO.println s!"REFUSED {label}: {msg}"

private def controls (g : Graph) : IO Unit := do
  let [client,base] := g.files | throw (IO.userError "fixture files")
  let [.const c,.use u,.model m] := client.ast.items | throw (IO.userError "fixture client")
  let [binding,.spec p loc,policy] := m.entries | throw (IO.userError "fixture model")
  let [a,x] := p.segments | throw (IO.userError "fixture path")
  let [.const _, .struct _, .impl b, .spec spec] := base.ast.items | throw (IO.userError "fixture base")
  let some w := loaded g m.name.text | throw (IO.userError s!"imported behavior failed")
  let [.record state ["x"] (.cons (.int 7) .nil)] := w.starts | throw (IO.userError "given value")
  ensure (state == "cases/base.spock#State" && w.result.graph.files.length == 1 &&
    w.result.entries == [client.path,client.path,base.path,base.path,client.path] &&
    w.result.files == [base.path,base.path,base.path,client.path,client.path] &&
    b.items.head?.any (·.span == w.ctx.frame.init.span) &&
    w.result.specs.map (·.2.span) == [spec.span]) "imported identity or origin drift"
  IO.println "READY imported spec, constant shadowing, original spans and origins"
  let change := fun (useSite : UseItem) (segs : List Ident) =>
    let model := { m with entries := [binding,.spec { p with segments := segs } loc,policy] }
    { g with files := [{ client with ast := ⟨[.const c,.use useSite,.model model]⟩ },base] }
  let replaceBase := fun items => { g with files := [client,{ base with ast := ⟨items⟩ }] }
  let back := { u with module := { u.module with file := { x with text := "client" } },
                       givens := [], alias := none }
  refused "cycle" "cyclic import" (replaceBase (.use back :: base.ast.items))
  refused "missing file" "unresolved import" { g with files := [client] }
  refused "duplicate" "duplicate declaration" (replaceBase (.const c :: base.ast.items))
  refused "unopened spec" "unresolved name main" (change u [x])
  refused "wrong qualifier" "unresolved name missing" (change u [{ a with text := "missing" }, x])
  refused "missing name" "unresolved name typo" (change u [a, { x with text := "typo" }])
  refused "ambiguous glob" "ambiguous import" (change { u with imports := .glob, alias := none, givens := [] } [x])
  let wrong := { u with givens := [.const c.name (.mk (.path ⟨[x],x.span⟩) x.span) u.span] }
  refused "given scope" "unresolved name main" (change wrong [a,x])
  refused "illegal arguments" "invalid item import" (change { u with imports := .glob, alias := none } [x])
  let typo := { x with text := "unknown" }
  let badEntry := ModelEntry.set { x with text := "next" }
    (.mk (.path ⟨[{ x with text := "State" },typo],loc⟩) loc) loc
  let badSpec := base.ast.items.map fun
    | .spec sp => Item.spec { sp with entries := sp.entries.take 1 ++ [badEntry] }
    | i => i
  refused "missing method" "unresolved member unknown" (replaceBase badSpec)
  let items := base.ast.items.map fun
    | .spec s => Item.spec { s with entries := s.entries ++ s.entries }
    | i => i
  refused "duplicate setting" "duplicate spec setting" (replaceBase items)

private def report (g : Graph) (m : String) : IO String := do
  let resolved := resolve g m
  match resolved with
  | .error msg => return "error " ++ msg
  | .ok r =>
    let [f] := r.graph.files | throw (IO.userError "multi-unit result")
    ensure (f.path == g.entry && r.files.length == f.ast.items.length &&
      r.graph.models == [m] && (encGraph r.original == encGraph g)) "provenance"
    if g.entry == "spock/specs/ewd998.spock" then
      let [.model flat] := f.ast.items.filter fun | .model _ => true | _ => false
        | throw (IO.userError "EWD model")
      let keys := flat.entries.map key
      ensure (flat.base.isNone && ["const:N","fairness","inductive","constraints","deadlock"].all
          (fun k => keys.contains k) && (keys.contains "refines" == (m != "small")) &&
          r.specs.length == 3 && r.files.contains "spock/specs/async_termination_detection.spock")
        "lost EWD declaration or obligation"
      let refs := flat.entries.flatMap fun | .refines rs _ => rs | _ => []
      for ref in refs do
        ensure (ref.spec.segments.map (·.text) == ["spock/specs/async_termination_detection.spock#main"] &&
          ref.map.segments.map (·.text) == ["State","as_td"]) "wrong refinement target"
      let .gap (.frame "model entry") := SourceSem.load r.graph m
        | throw (IO.userError "unexpected EWD loading boundary")
    match SourceSem.load r.graph m with
    | .gap (.frame why) => return "frame " ++ why
    | .gap (.name n) => return "name " ++ n
    | .gap (.construct why _) => return "construct " ++ why
    | .gap .fuel => return "fuel"
    | .stop _ => return "stop"
    | .ready _ starts =>
      ensure (loaded g m).isSome "F0.loaded disagrees"
      return s!"ready {starts.length}"

#eval show IO Unit from do
  let .ok fixture := Lean.Json.parse (← IO.FS.readFile "client.json") >>= decodeGraph
    | throw (IO.userError "fixture")
  controls fixture
  let .ok sel := Lean.Json.parse (← IO.FS.readFile "select.json") >>= decodeGraph
    | throw (IO.userError "selective fixture")
  let some w := loaded sel "selected" | throw (IO.userError "selected alias")
  let [.record "State" ["x"] (.cons (.int 7) .nil)] := w.starts | throw (IO.userError "selective value")
  IO.println "READY selective alias"
  let mut rows := #[]
  let mut ewd := 0
  let mut ready := []
  let mut flat := 0
  for line in (← IO.FS.lines "graphs") do
    let .ok g := Lean.Json.parse line >>= decodeGraph | throw (IO.userError "decode")
    for m in g.models do
      let .gap (.frame why) := SourceSem.load g m | throw (IO.userError "baseline drift")
      ensure (["declaration","one entry unit, no imports"].contains why) "baseline reason"
      let result ← report g m
      if g.entry == "spock/specs/ewd998.spock" then
        ensure (result == "frame model entry") "EWD did not resolve"
        ewd := ewd + 1
      if !result.startsWith "error " then flat := flat + 1
      if result.startsWith "ready " then ready := (g.entry,m) :: ready
      let row := s!"{g.entry}\t{m}\t{why}\t{result}"
      IO.println s!"ROW\t{row}"
      rows := rows.push row
  ensure (rows.size == 86 && ewd == 5 && flat == 49 && ready.length == 3 &&
    ready.contains ("spock/specs/voucher_life_cycle.spock","three_vouchers") &&
    ready.contains ("spock/specs/lock.spock","two_procs") &&
    ready.contains ("spock/specs/increment_abstract.spock","two_threads")) "cohort or named loads"
  IO.FS.writeFile "results.tsv" (String.intercalate "\n" rows.toList ++ "\n")
  IO.println s!"TOTAL {rows.size} resolved {flat} ready {ready.length}"

open Lean F0029.B0.V1.Inventory in
run_cmd do
  let env ← getEnv
  for root in [``F0.Modules.resolve, ``F0.Modules.loaded] do
    let axs ← collectAxioms root
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError "unexpected axiom {axs}"
    let nodes ← constants env root
    let edges ← imports env root
    let mut rows := #[]
    for n in nodes.toList do
      let m ← owner env n
      if legacy n || legacy m then throwError "legacy dependency {n}"
      rows := rows.push (n.toString,m.toString)
    if edges.any (fun (m,_) => legacy m) then throwError "legacy import"
    IO.FS.writeFile (root.toString ++ ".constants") (toJson rows).compress
    IO.FS.writeFile (root.toString ++ ".imports") (toJson (edges.map fun (m,is) =>
      (m.toString,is.map Name.toString))).compress
    logInfo m!"{root}: {axs}, {nodes.size} constants, {edges.size} imports, zero legacy"
