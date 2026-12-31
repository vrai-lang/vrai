import CheckTemporalHold
import V11TemporalSearch
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.Temporal

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``Evidence, ``maxBytes, ``maxLength, ``maxDepth, ``maxUnits, ``maxDigits,
      ``Cursor, ``Parse, ``octet, ``number, ``many, ``vectorOf, ``value, ``tree, ``table,
      ``way, ``bit, ``row, ``arc, ``emptyCert, ``decode, ``single, ``withinLimit, ``failure,
      ``checkTemporalHold, ``checkTemporalHold_sound] do
    let axs ← Lean.collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

namespace Controls

abbrev Put (α : Type) := ByteArray → α → Except String ByteArray

def digits : Nat → ByteArray → Nat → Except String ByteArray
  | 0, _, _ => .error "integer width"
  | fuel + 1, b, n =>
    if n < 128 then .ok (b.push n.toUInt8)
    else digits fuel (b.push (128 + n % 128).toUInt8) (n / 128)

def nat := digits maxDigits

def vector {α : Type} (one : Put α) (b : ByteArray) (xs : List α) : Except String ByteArray := do
  xs.foldlM one (← nat b xs.length)

def putV : Nat → ByteArray → V → Except String ByteArray
  | 0, _, _ => .error "value depth"
  | fuel + 1, b, v =>
    match v with
    | .bool x => .ok (b.push (if x then 1 else 0))
    | .int (.ofNat n) => nat (b.push 2) n
    | .int (.negSucc n) => nat (b.push 3) n
    | .con k vs => do
      vector (fun out child => putV fuel out child) (← nat (b.push 4) k) vs
    | .list vs => vector (fun out child => putV fuel out child) (b.push 5) vs

def putTree (b : ByteArray) : Tree → Except String ByteArray
  | .leaf => .ok (b.push 0)
  | .node l v r => do
    let b ← putTree (b.push 1) l
    putTree (← putV maxDepth b v) r

def putTable {α : Type} (one : Put α) (b : ByteArray) : Map α → Except String ByteArray
  | .leaf => .ok (b.push 0)
  | .node l v a r => do
    let b ← putTable one (b.push 1) l
    let b ← putV maxDepth b v
    putTable one (← one b a) r

def putWay (b : ByteArray) : Way → Except String ByteArray
  | .loop l => do
    let b ← vector (putV maxDepth) (b.push 0) l.stem
    vector (putV maxDepth) (← putV maxDepth b l.head) l.tail
  | .step n v => do putV maxDepth (← nat (b.push 1) n) v

def putRow : Put (List Bool × Nat) := fun b r => do
  let b ← vector (fun out bit => .ok (out.push (if bit then 1 else 0))) b r.1
  nat b r.2

def putArc : Put Arc := fun b a => do
  let b ← nat b a.src
  vector nat (← nat b a.dst) a.marks

def putEmpty (b : ByteArray) : F0.V11.Empty → Except String ByteArray
  | .done => .ok (b.push 0)
  | .often i => nat (b.push 1) i
  | .strong i t rest => do
    let b ← nat (b.push 2) i
    putEmpty (← nat b t) rest
  | .split n low high => do
    let b ← nat (b.push 3) n
    putEmpty (← putEmpty b low) high

def encode (e : Evidence) : Except String ByteArray := do
  let b ← putTree ByteArray.empty e.states
  let b ← putTable putWay b e.cert.ways
  let b ← putTable (vector putRow) b e.cert.nodes
  let b ← vector putArc b e.cert.arcs
  putEmpty b e.cert.empty

def propose (g : Surface.Graph) (m : String) : IO ByteArray := do
  let .ok c := readT g m | throw (IO.userError "readT failed")
  let [j] := c.judged | throw (IO.userError "expected one property")
  let [clause] := c.fairness.clauses | throw (IO.userError "expected one fairness clause")
  unless !clause.strong do throw (IO.userError "expected weak fairness")
  let .closed vs := Search.exploreR c.refined 64 | throw (IO.userError "exploration failed")
  unless decide (vs = [.con 0 [.int 0], .con 0 [.int 1]]) do throw (IO.userError "expected states 0 and 1")
  let .holds p := Search.judge c vs (Search.waysOf c vs) j | throw (IO.userError "no hold proof")
  IO.println s!"source states=[0,1] weak action={clause.act} occurrence={j.at_.position},{j.at_.index}"
  IO.ofExcept (encode ⟨build vs, p⟩)

def describe : Except String Occurrence → String
  | .ok k => s!"holds({k.position},{k.index})"
  | .error why => "refused " ++ why

def expect (g : Surface.Graph) (m name : String) (bytes : ByteArray) (want : Except String Occurrence) :
    IO Unit := do
  let got := checkTemporalHold g m bytes
  let detail := s!"{name} expected={describe want} observed={describe got}"
  let same := match got, want with
    | .ok k, .ok i => decide (k = i)
    | .error a, .error b => a == b
    | _, _ => false
  unless same do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail}"

def roundTrip (bytes : ByteArray) : IO Evidence := do
  let e ← IO.ofExcept (decode bytes)
  let again ← IO.ofExcept (encode e)
  unless again.data == bytes.data do throw (IO.userError "round trip changed evidence")
  return e

def controls : IO Unit := do
  let start ← IO.monoMsNow
  let text ← IO.FS.readFile "linear.json"
  let g ← IO.ofExcept (Lean.Json.parse text >>= Surface.decodeGraph)
  let m := "arrives_ok"
  unless g.entry == "linear.spock" && g.files.map (·.path) == ["linear.spock"] &&
      g.lowered.lookup m == some none do throw (IO.userError "unexpected graph")
  let loaded ← IO.monoMsNow
  let bytes ← propose g m
  let made ← IO.monoMsNow
  let e ← roundTrip bytes
  let decoded ← IO.monoMsNow
  let p := e.cert
  let ways := p.ways.toList
  let loops := ways.filterMap fun pair => match pair.2 with
    | .loop l => some l.states.length
    | .step .. => none
  let nodes := (p.nodes.toList.map fun pair => pair.2.length).sum
  IO.println s!"DECODED bytes={bytes.size} tree={e.states.count} ways={ways.length} loops={loops} nodes={nodes} arcs={p.arcs.length}"
  IO.println s!"ms graph={loaded - start} search_encode={made - loaded} decode_reencode={decoded - made}"
  expect g m "linear.spock::arrives_ok" bytes (.ok ⟨3, 0⟩)
  let checked ← IO.monoMsNow
  let a :: rest := p.arcs | throw (IO.userError "expected nonempty arcs")
  let _ :: more := ways | throw (IO.userError "expected a continuation")
  let mutate := fun (name : String) (q : Proof) (why : String) => do
    let b ← IO.ofExcept (encode { e with cert := q })
    expect g m name b (.error why)
  mutate "missing way" { p with ways := treeOf more } "continuations"
  mutate "changed marks" { p with arcs := { a with marks := 0 :: a.marks } :: rest } "arcs"
  mutate "false done" { p with empty := .done } "emptiness"
  mutate "no product" { p with nodes := .leaf } "initial product"
  let withoutStart ← IO.ofExcept (encode { e with states := .leaf })
  expect g m "empty cover" withoutStart (.error "initial coverage")
  let cut ← IO.ofExcept (encode { e with states := build [.con 0 [.int 0]] })
  expect g m "lost successor" cut (.error "clean")
  expect g m "truncated" (bytes.extract 0 (bytes.size - 1)) (.error "truncated")
  expect g m "trailing" (bytes.push 0) (.error "trailing")
  let oversized ← IO.ofExcept (nat (ByteArray.mk #[0, 0, 0]) (maxLength + 1))
  expect g m "oversized arcs" oversized (.error "length")
  expect g m "oversized bytes" (ByteArray.mk (Array.replicate (maxBytes + 1) 0)) (.error "bytes")
  expect g m "tree nesting" (ByteArray.mk (Array.replicate maxDepth 1)) (.error "tree depth")
  let packed : List Arc := List.replicate maxLength ⟨0, 0, [0]⟩
  mutate "combined lists" { p with arcs := packed } "allocation"
  let nest := (List.range maxDepth).foldl (fun t _ => F0.V11.Empty.strong 0 1 t) .done
  mutate "empty nesting" { p with empty := nest } "empty depth"
  -- Exercise the recursive variants even when the real product has one component.
  let branch := F0.V11.Empty.split 2 (.strong 0 1 .done) (.often 3)
  let b ← IO.ofExcept (encode { e with cert := { p with empty := branch } })
  let _ ← roundTrip b
  expect g m "invalid nested proof" b (.error "emptiness")
  IO.println s!"ms check={checked - decoded} negatives={(← IO.monoMsNow) - checked}"

end Controls
end F0.V11.Compiled.Temporal

def main : IO Unit := F0.V11.Compiled.Temporal.Controls.controls
