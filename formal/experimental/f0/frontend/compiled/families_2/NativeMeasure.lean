import CheckBytes
import BoundedReach
import Surface.Json

/-! Native measurements on the v1 state route. The same run supplies
the tree, encodes it and checks those exact bytes. -/
namespace F0.V11.Compiled.Measure

-- Snapshots at phase boundaries in a single process. The supervisor
-- reports the independent high-water mark for the entire request.
private def rssKiB : IO Nat := do
  if ← System.FilePath.pathExists "/proc/self/status" then
    for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
      if line.startsWith "VmRSS:" then
        let digits := line.toList.filter Char.isDigit
        if let some n := (String.ofList digits).toNat? then return n
  let result ← IO.Process.output { cmd := "ps", args := #["-o", "rss=", "-p", toString (← IO.Process.getPID)] }
  let some n := result.stdout.trimAscii.toString.toNat? | throw (.userError "missing RSS")
  return n

private def limits : ReachLimits :=
  { starts := 10000, fanout := 4096, states := 10000, steps := 1000000,
    bytes := 67108864, fuel := 20000000 }

private def reason : Reason → String
  | .invalid s => "invalid " ++ s
  | .exhausted s => "limit " ++ s
  | .unsupported s => "unsupported " ++ s

private def search (g : Surface.Graph) (m : String) : Except String Tree := do
  let .ok c := readR g m .states | throw "reader"
  if c.steps.setting.isSome then throw "step listing"
  match ← (BoundedReach.explore c limits).mapError reprStr with
  | .closed t _ _ => return t
  | .state .. | .edge .. => throw "unexpected search witness"

def run (file model id : String) : IO Unit := do
  let raw ← IO.FS.readFile s!"graphs/{file}.json"
  let g ← IO.ofExcept (Lean.Json.parse raw >>= Surface.decodeGraph)
  unless g.entry == file && g.lowered.lookup model == some none do throw (.userError "bad graph")
  let inputs ← g.files.mapM fun f => do
    let sha ← IO.FS.readFile s!"inputs/{f.path}.sha"
    let bytes ← IO.FS.readBinFile s!"inputs/{f.path}"
    pure (InputFile.mk f.path bytes sha)
  let req : RequestBytes := ⟨1, id, file, inputs, raw.toUTF8, model, .plain,
    ⟨limits.states, limits.steps, limits.bytes, 30000⟩⟩
  let base ← rssKiB
  let start ← IO.monoNanosNow
  let tree ← IO.ofExcept (search g model)
  let reached ← IO.monoNanosNow
  let searchMem ← rssKiB
  let beginEncoding ← IO.monoNanosNow
  let bytes ← IO.ofExcept ((encodeEvidence (.tree tree)).mapError reason)
  let encoded ← IO.monoNanosNow
  let encodeMem ← rssKiB
  let beginCheck ← IO.monoNanosNow
  let result := checkBytes req g bytes
  let checked ← IO.monoNanosNow
  let checkMem ← rssKiB
  let n := tree.count
  IO.println s!"PROFILE {file} {model} states={n} bytes={bytes.size} initial_KiB={base}"
  IO.println s!"PHASE search us={(reached-start)/1000} rss_KiB={searchMem}"
  IO.println s!"PHASE encode us={(encoded-beginEncoding)/1000} rss_KiB={encodeMem}"
  IO.println s!"PHASE check us={(checked-beginCheck)/1000} rss_KiB={checkMem}"
  match result with
  | .refused why => throw (.userError s!"REFUSED {reason why}")
  | .accepted r =>
    match r.verdict with
    | .violation .. => throw (.userError s!"WRONG {model} expected safe")
    | .safe count =>
      unless count == n && n ≥ 1000 && n ≤ 10000 do throw (.userError "state count")
      IO.println s!"MEASURED {model} RIGHT safe {count}"

end F0.V11.Compiled.Measure

def main : List String → IO Unit
  | [file, m, id] => F0.V11.Compiled.Measure.run file m id
  | _ => throw (.userError "expected entry, model, request digest")
