import SymHint

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

/-- Apply the edits of a concrete step, leaving untouched fields symbolic.
An edited collection is concrete, including its new length. -/
partial def edits (p : Sv) (a b : V) : Sv :=
  if a.same b then p else
  match p, a, b with
  | .con t ps, .con u xs, .con v ys =>
    if t == u && u == v && ps.length == xs.length && xs.length == ys.length then
      .con t ((ps.zip (xs.zip ys)).map fun (q, x, y) => edits q x y)
    else .val b
  | .list ps, .list xs, .list ys =>
    -- Fixed-key maps can keep the other keys' collections symbolic.
    if ps.length == xs.length && xs.length == ys.length then
      .list ((ps.zip (xs.zip ys)).map fun (q, x, y) => edits q x y)
    else .val b
  | _, _, _ => .val b

/-- With n ordered slots there are n+1 lengths. The two searches should be
able to inspect all lengths with n splits, without skipping a possible fault. -/
def lengths (cube : Cube) (s : Sv) : Bool := Id.run do
  let .pick .. := s | return true
  let n := (lengthCells s).length
  if n == 0 then return true
  let nodes := 2 * n + 1
  let read := fun c => (sElements c (.ok s)).bind fun xs => Sx.ok xs.length
  let ev := fun c => (read c).bind fun _ => .ok true
  unless (lacking ev cube (nodes + 1) cube).2 > 0 do return false
  let fails := fun k c => (read c).bind fun m => if m == k then .fault else .ok (bool true)
  if (faulty (fails (n + 1)) nodes cube).1 then return false
  return (List.range (n + 1)).all fun k => (faulty (fails k) nodes cube).1

def checkSteps (dump file model : String) (preserveFirst : Bool := false) : IO Bool := do
  let json ← IO.Process.run { cmd := dump, args := #[s!"spock/specs/{file}.spock"] }
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  let c ← stubOf g model
  let some init := Loads.initOf g model | throw (.userError "no init")
  let (_, start) ← firstStart c init false
  let .ok (ws, none) := c.base.look start | throw (.userError "failed to take a step")
  let (env, t) ← IO.ofExcept (Make.stateType g model)
  let o : Options := { seq := 8, ints := 8 }
  let (p, sk) ← IO.ofExcept ((skeleton env o.cap o.span o.seq o.ints t start "s").run {})
  let cube : Cube := ⟨sk.doms.toList, sk.facts.toList⟩
  let propose : Sv → Option (List Sv) := fun s => do
    let .ok σ := fitting cube p s (Array.replicate sk.doms.size none) | none
    (seating cube cube.doms σ).mapM id
  -- Check a whole unchanged state using the source hypotheses, including
  -- any constraints. This does not assume the model has a stuttering step.
  let h : Hint := { shape := p, cube, q := c.base.prog, preds := native c.base.invariants }
  let n := (limits c).length
  let ls := (List.range n).map Why.hyp
  let ps := (List.range h.preds.length).map fun i => Why.hyp (n + i)
  let unchanged := match propose p with
    | some cells => land c h [] (source c h) p (.keep ls cells ps)
    | none => false
  let mut checked := 0
  for w in ws do
    let s := edits p start w
    if preserveFirst then
      let some f := c.base.invariants.head? | throw (.userError "expected an invariant")
      unless Why.check (tables c.base.prog h) [] (source c h) .model f true s (.hyp n) do
        throw (.userError s!"{file}::{model} lost the first invariant across an unrelated update")
    let some cells := propose s | continue
    if cube.seats cells cube && cube.fits cells p s then checked := checked + 1
  IO.println s!"{file}::{model} unchanged {unchanged}, updates without splits {checked}/{ws.length}"
  let prefixChecks := p.subterms.all (lengths cube)
  unless prefixChecks do IO.println s!"{file}::{model} failed the prefix search"
  return unchanged && !ws.isEmpty && checked == ws.length && prefixChecks

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  let mut passed := true
  -- At the first election, type_ok only reads unchanged fields, including
  -- through reqs_made and acks_recv. Keep their sequence payloads symbolic.
  for model in ["small", "mc"] do
    let ok ← checkSteps dump "multi_paxos" model true
    passed := passed && ok
  for (file, model) in [("fast_paxos", "four_replicas"),
      ("ewd998_chan", "three"), ("huang", "five"), ("stale_shrink", "patient"),
      ("stale_shrink", "patient_waits_twice"), ("history_read_index", "flat"),
      ("lamport_mutex", "three_procs"), ("dijkstra_mutex", "four"),
      ("checkpoint_coordination", "three"), ("disruptor_mpmc", "mpmc"),
      ("disruptor_mpmc", "mpmc_liveliness"), ("simplified_paxos", "four_replicas"),
      ("yo_yo_pruning", "all_graphs"), ("ewd687a", "mc")] do
    let ok ← checkSteps dump file model
    passed := passed && ok
  unless passed do throw (.userError "a symbolic update required a split or did not check")
  let c : Cube := ⟨List.replicate 4 (.fin [.bool false, .bool true]), []⟩
  let p := Sv.pick [.cell 0, .cell 1] [.cell 2, .cell 3]
  -- No prefix fact links these bits. The second slot alone is possible.
  let gap := fun c => (sElements c (.ok p)).bind fun xs =>
    if xs matches [.cell 3] then .fault else .ok (bool true)
  unless (faulty gap 7 c).1 do throw (.userError "lost an independent membership choice")
  unless c.equal p p do throw (.userError "the same symbolic sequence was undecided")
  for q in [Sv.pick [.cell 1, .cell 0] [.cell 2, .cell 3], .pick [.cell 0, .cell 1] [.cell 3, .cell 2],
      .pick [.cell 0] [.cell 2], .pick [.cell 0, .cell 1] [.cell 2]] do
    if c.equal p q then throw (.userError "a changed selector, payload or length compared equal")
  let empty : Cube := ⟨[.fin [.bool false]], []⟩
  unless empty.equal (.pick [.cell 0] [.val (.int 1)]) (.pick [.cell 0] [.val (.int 2)]) do
    throw (.userError "an absent payload decided inequality")
