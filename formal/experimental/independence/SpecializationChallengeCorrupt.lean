import SpecializationChallenge

/-! Mutate copies of an accepted execution. Require the specific reconciliation
gap, with the other checks still green. Never change the discovery reader. -/
namespace Independence.Discovery.Challenge
open Surface Check General
open Lean (Json toJson)

private def wide := "Offset<Int>::choose_value"
private def narrow := "Offset<Nat>::choose_value"
private def peer := "Peer<Int>::choose_value"

private def failedReads (i : Inventory) (r : Execution) : List String :=
  (i.work.jobs.filter fun j => !jobOK i r.recording j).map Job.key

/-- Drop just the first repeated occurrence, or redirect it to a real
method. Keep the path table and the caller's ordered list consistent. -/
private def redirect (s : St) (h : Hit) (target : Option String) : IO St := do
  let k := h.visit.enclosing
  let some (first :: rest) := s.refs.get? k | throw (IO.userError "no caller references")
  unless first == wide && rest == [wide,peer] && matchesPath s h.address wide do
    throw (IO.userError "wrong repeated occurrence")
  let resolutions := match target with
    | none => s.resAt.erase h.address
    | some key => s.resAt.insert h.address (.fn key)
  return {s with resAt := resolutions, refs := s.refs.insert k (target.toList ++ rest)}

private def references (g : Graph) (i : Inventory) (r : Execution) : IO Unit := do
  let some hit := i.hits.find? (fun h => h.key i.defs == wide)
    | throw (IO.userError "no repeated request")
  for target in [none, some peer, some narrow] do
    unless target.all r.final.fnDefs.contains do throw (IO.userError "missing redirect target")
    let a ← redirect r.callersDone hit target
    let b ← redirect r.final hit target
    let bad := {r with callersDone := a, final := b}
    unless queuesOK g i bad && (failedReads i bad).isEmpty do
      throw (IO.userError "redirect disturbed allocation or reads")
    let .error .references := reconcile g "Audit" checkDepth bad
      | throw (IO.userError s!"reference corruption missed: {target}")
  -- All original path resolutions and multiplicities remain intact.
  let s := r.callersDone
  let changed := s.refs.insert hit.visit.enclosing [wide,peer,wide]
  let .error .references := reconcile g "Audit" checkDepth
      {r with callersDone := {s with refs := changed}}
    | throw (IO.userError "reference order was ignored")

private def queueGap (g : Graph) (i : Inventory) (r : Execution) (why : String) : IO Unit := do
  unless referencesOK i r && (failedReads i r).isEmpty do
    throw (IO.userError s!"{why}: damaged another recording")
  let .error .queues := reconcile g "Audit" checkDepth r
    | throw (IO.userError s!"{why}: expected queue gap")

private def allocations (g : Graph) (i : Inventory) (r : Execution) : IO Unit := do
  let id := ("Offset",[Ty.int])
  let some (.def_ slot) := r.final.monoTypes.lookup id | throw (IO.userError "no Int slot")
  let some defn := r.final.types[slot]? | throw (IO.userError "missing allocated type")
  let some unit := r.final.typeUnits[slot]? | throw (IO.userError "missing type unit")
  let duplicate := fun (s : St) =>
    let n := s.types.size
    {s with types := s.types.push defn, typeUnits := s.typeUnits.push unit,
            monoTypes := (id,Ty.def_ n) :: s.monoTypes,
            monoOrigin := s.monoOrigin.insert n id, monoDone := n :: s.monoDone}
  -- Test both snapshots separately. Counts alone cannot catch the next two mutations.
  queueGap g i {r with callersDone := duplicate r.callersDone} "duplicate in callers"
  queueGap g i {r with final := duplicate r.final} "duplicate in final recording"
  for wrong in [("Peer",[Ty.int]), ("Offset",[Ty.nat])] do
    let t := {r.final with monoOrigin := r.final.monoOrigin.insert slot wrong}
    queueGap g i {r with final := t} "changed allocation origin"
  let some x :: y :: rest := r.first.polls | throw (IO.userError "missing pending jobs")
  let [(binder,t)] := x.subst | throw (IO.userError "expected one type argument")
  let wrong := {x with subst := [(binder, if t == .nat then .int else .nat)]}
  queueGap g i {r with first := {r.first with polls := some wrong :: y :: rest}} "changed poll argument"
  queueGap g i {r with first := {r.first with polls := y :: some x :: rest}} "reordered jobs"
  queueGap g i {r with first := {r.first with polls := r.first.polls.dropLast}} "lost empty poll"
  queueGap g i {r with second := {r.second with polls := []}} "lost second drain"

private def readGap (g : Graph) (i : Inventory) (r : Execution) (keys : List String) : IO Unit := do
  unless referencesOK i r && queuesOK g i r do throw (IO.userError "damaged caller or queue")
  let failed := failedReads i r
  unless decide (failed.Perm keys) do throw (IO.userError s!"wrong failed methods: {failed}")
  let .error .reads := reconcile g "Audit" checkDepth r
    | throw (IO.userError "expected a recording read gap")

private def shared (g : Graph) (i : Inventory) (r : Execution) : IO Unit := do
  let s := r.final
  let some (f,u) := s.fnDefs.get? narrow | throw (IO.userError "no Nat body")
  let .mk [] e _ := f.body | throw (IO.userError "unexpected body")
  let a := (narrow,u,e.sp.lo,e.sp.hi)
  let b := (wide,u,e.sp.lo,e.sp.hi)
  unless s.monoTy.get? a == some .nat && s.monoTy.get? b == some .int do
    throw (IO.userError "missing distinct conditional stamps")
  let bad := {s with monoTy := (s.monoTy.erase a).erase b,
                     tyAt := s.tyAt.insert (u,e.sp.lo,e.sp.hi) .int}
  readGap g i {r with final := bad} [wide,narrow]

/-- Compare the body itself. An enclosing return check could mask a lost narrowing. -/
private def value (g : Graph) (i : Inventory) (s : St) (key : String)
    (expected reference : Json) : IO Unit := do
  let some h := i.hits.find? (fun h => h.key i.defs == key)
    | throw (IO.userError s!"missing hit {key}")
  let some (v,w) ← IO.ofExcept (results g s i h)
    | throw (IO.userError s!"missing scalar evidence {key}")
  unless v == expected && w == reference do
    throw (IO.userError s!"{key}: body {v.compress}, provider {w.compress}")

private inductive Placement where
  | drop | extra | move | fallback

private def conversion (g : Graph) (i : Inventory) (r : Execution) (change : Placement) : IO Unit := do
  let s := r.final
  let [((k,u,lo,hi),.nat)] := s.monoWant.toList | throw (IO.userError "expected one narrowing")
  unless k == narrow do throw (IO.userError "unexpected narrowing owner")
  let int := toJson (-7 : Int)
  let fault := toJson "fault"
  value g i s narrow fault fault
  value g i s wide int int
  let removed := s.monoWant.erase (k,u,lo,hi)
  let site := (wide,u,lo,hi)
  let (bad,keys,natValue,intValue) := match change with
    | .drop => ({s with monoWant := removed},[narrow],int,int)
    | .extra => ({s with monoWant := s.monoWant.insert site .nat},[wide],fault,fault)
    | .move => ({s with monoWant := removed.insert site .nat},[wide,narrow],int,fault)
    -- Keep the Nat marker. The ordinary fallback is visible to the Int body.
    | .fallback => ({s with wantAt := s.wantAt.insert (u,lo,hi) .nat},[wide,narrow],fault,fault)
  readGap g i {r with final := bad} keys
  value g i bad narrow natValue fault
  value g i bad wide intValue int

def corrupt (test : String) : IO Unit := do
  for label in ["original","reordered"] do
    let g ← graph label
    let (i,r) ← accepted g checkDepth
    match test with
    | "references" => references g i r
    | "allocations" => allocations g i r
    | "shared" => shared g i r
    | "fallback" => conversion g i r .fallback
    | "drop" => conversion g i r .drop
    | "extra" => conversion g i r .extra
    | "move" => conversion g i r .move
    | _ => throw (IO.userError s!"unknown corruption {test}")
    IO.println s!"{label}: rejected {test} corruption"

end Independence.Discovery.Challenge
