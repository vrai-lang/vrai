import B1V1KernelTests

namespace B1.V1.Scheduled.Sample
open F0029.RustSearch
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 90

def modifyPacket (f : Packet → Packet) (x : Fixture) : Fixture :=
  {x with packet := f x.packet}

def keep (f : Retained → Retained) (x : Fixture) : Fixture :=
  {x with retained := f x.retained}

def location (f : Layout → Layout) (x : Fixture) : Fixture :=
  {x with layout := f x.layout}

def exchange (l : Layout) : Layout :=
  match l.sites with
  | [a,b,c] => {l with sites := [c,b,a]}
  | _ => l

-- Copy only the first written use over the third, keeping both ordinals.
-- This is a graph mutation for a binding test, never an observed input.
def copySpan (r : Run) : Run :=
  let copy : Surface.ModelEntry → Surface.ModelEntry
    | .set k (.mk (.seq [a,b,_]) s) p => .set k (.mk (.seq [a,b,a]) s) p
    | e => e
  let edit : Surface.Item → Surface.Item
    | .model m => .model {m with entries := m.entries.map copy}
    | i => i
  {r with graph := {r.graph with files := r.graph.files.map fun f =>
    {f with ast := ⟨f.ast.items.map edit⟩}}}

def sameSpans (r : Run) : Bool :=
  match admit r.graph (call r) with
  | none => false
  | some a => match a.layout.sites with
    | [i,_,k] => i.written.index == 0 && k.written.index == 2 &&
      decide ({i with physical := k.physical, written := {i.written with index := 2}} = k)
    | _ => false

theorem repeated :
    sameSpans front = false ∧ sameSpans (copySpan front) = true ∧
    reason (result front (location exchange)) = "source layout" ∧
    reason (result (copySpan front) (location exchange)) = "source layout" :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

def nested (p : Packet) : Packet :=
  let acts := p.program.actions.modify p.program.model.next fun a =>
    {a with body := .bind 0 0 [] a.body}
  {p with program := {p.program with actions := acts}}

def policy (d : Scope.DeadlockId) := location fun l =>
  {l with binding := {l.binding with deadlock := d}}

theorem independentOrder :
    reason (result die (modifyPacket nested)) = "nested action continuation (#608)" :=
  by decide +kernel

theorem provenance :
    reason (result die (policy (.explicit 3 true 0 1))) = "source layout" ∧
    reason (result front (policy .absent)) = "source layout" :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem indices :
    reason (trial die {jug with slot := 0}) = "wrong report" ∧
    reason (trial front {meter with occurrence := 0}) = "wrong report" :=
  ⟨by decide +kernel,by decide +kernel⟩

def requests (f : Request → Request) := modifyPacket fun p =>
  {p with requests := p.requests.modify 0 f}

def observed (f : Observation → Observation) := modifyPacket fun p =>
  {p with observed := f p.observed}

def rejects (r : Run) (why : String) (edits : List (String × (Fixture → Fixture))) : IO Unit := do
  for (key,edit) in edits do
    let got := reason (result r edit)
    unless got == why do throw (IO.userError s!"{key} expected {why}, got {got}")
  IO.println s!"{edits.length} mutations refused at {why}"

#eval do
  rejects die "strict observation" [
    ("wrong version",keep fun e => {e with schema := "vrai.rust-search/1"}),
    ("wrong issuer",keep fun e => {e with issuer := "vrai.b0-source/1"}),
    ("retained run",fun x => {x with expected := {x.expected with run := marker 'a'}}),
    ("observed run",observed fun o => {o with id := {o.id with run := marker 'b'}}),
    ("crossed origin",observed fun o => {o with origin := some {o.id with sources := marker 'c'}}),
    ("absent origin",observed fun o => {o with origin := none}),
    ("mandatory",observed fun o => {o with mandatory := ["initialization","type_checks"]}),
    ("cached",observed fun o => {o with cached := true}),
    ("unchecked",observed fun o => {o with unchecked := ["any"]}),
    ("engine exit",observed fun o => {o with exit := 11}),
    ("capture",keep fun e => {e with capture := ""}),
    ("settings",keep fun e => {e with settings := {vm with workers := 2}}),
    ("strict flag",modifyPacket fun p => {p with options := p.options.drop 1}),
    ("files",keep fun e => {e with files := []}),
    ("distinct",modifyPacket fun p => {p with distinct := 0}),
    ("listing",keep fun e => {e with inventory := []})]
  rejects front "source layout" [
    ("use path",location fun l => {l with sites := l.sites.modify 1 fun r =>
      {r with path := {r.path with lo := 0}}}),
    ("occurrence",location fun l => {l with sites := l.sites.modify 2 fun r =>
      {r with written := {r.written with index := 0}}})]
  rejects front "scalar inventory" [
    ("model",keep fun e => {e with modelSite := {e.modelSite with file := 1}}),
    ("wrong ordinal",requests fun q => {q with occurrence := 2}),
    ("wrong position",requests fun q => {q with position := 2}),
    ("declaration",requests fun q => {q with lo := 0}),
    ("action order",modifyPacket fun p => {p with sites := {p.sites with actions := p.sites.actions.reverse}}),
    ("unused method",modifyPacket fun p => {p with sites := {p.sites with
      fns := p.sites.fns.modify 1 fun s => {s with hi := 0}}}),
    ("crossed predicate",modifyPacket fun p => {p with program := {p.program with
      model := {p.program.model with invariants := [0,2,2]}}}),
    ("IR policy",modifyPacket fun p => {p with program := {p.program with
      model := {p.program.model with deadlock := false}}})]
  rejects die "scalar inventory" [
    ("range literal",modifyPacket fun p => {p with program := {p.program with
      consts := p.program.consts.modify 1 fun k => {k with value := some (.mk (.int 4) k.ty)}}})]
  rejects die "comparison or four-way replay" [
    ("missing middle row",modifyPacket fun p => {p with answer := .invariant jug.name (die.rows.eraseIdx 3)})]
  rejects front "wrong request or physical slot" [
    ("answer",modifyPacket fun p => {p with answer := .invariant "Meter::stable" front.rows})]
  for t in [{meter with name := "Meter::stable"},{meter with traceStates := 2}] do
    unless reason (trial front t) == "wrong report" do throw (IO.userError "crossed summary")

end B1.V1.Scheduled.Sample
