import RustSearch

/- Executable diagnostics on two retained private inputs. No claims, proof
   dispatch or search. In particular, exercise production lowering even if
   the installed scope classifier stops before it. -/
namespace F0029.RustSearch.ReadBack
open Pipeline Pipeline.Surface

set_option Elab.async false
set_option maxRecDepth 32768

structure Sample where
  packet : Packet
  ir : SpockIR.Ctx
  translation : Tr.TFull

def production (p : Packet) (model handler : String) : Except String Sample := do
  unless decide (Observed p) && p.id.model == model && p.id.entry == "write_read.spock" do
    throw "unexpected invocation"
  let _ ← (_root_.Surface.Check.checkModel p.graph model false).mapError (·.msg)
  let st ← Front.run p.graph model
  unless st.effects == [("Log", handler, ["new", "append", "last"])] do
    throw s!"unexpected recorded bindings {repr st.effects}"
  let t ← Tr.accept p.graph model
  let ir ← (SpockIR.Ctx.load p.program).mapError (·.msg)
  unless Lowering.checkLowering ir t.model.M do
    let parts ← Lowering.provedParts p.program t.meaning
    let failed := (parts.filter (!·.ok)).map fun x => (x.name, x.diff)
    throw s!"F0020 refused {repr failed}"
  unless t.model.M.plain && !t.assumptionsOnly && t.ignored.isEmpty && t.propErrs.isEmpty do
    throw "unexpected production obligations"
  CertifiedRun.align st p.program p.sites "invariants" p.program.model.invariants
  let [q] := p.requests | throw "expected a single invariant request"
  let [claim] ← CertifiedRun.claims st t | throw "expected one translated claim"
  let [id] := p.program.model.invariants | throw "expected one IR invariant"
  let some decl := p.sites.fns[id]? | throw "missing declaration"
  let some file := p.graph.files[decl.file]? | throw "missing file"
  unless q == ⟨"State::read_back",0,0,file.path,decl.lo,decl.hi⟩ &&
      claim.key == q.name && claim.slot == 0 && (← CertifiedRun.generated st).isEmpty &&
      t.model.M.invs == [claim.pred] do
    throw "request, declaration, offset or predicate differs"
  match model, p.answer with
  | "tail", .closure xs =>
    unless xs.length == 13 do throw "unexpected cover size"
    CertifiedRun.cover ir xs
  | "zero", .invariant key xs =>
    unless key == q.name && xs.length == 2 && replayB ir q.occurrence xs &&
        Witness.replayNamedInvC t.model.M (traceOf p xs) claim.slot do
      throw "wrong diagnosis or failed IR/translated replay"
  | _, _ => throw "unexpected result kind"
  return ⟨p,ir,t⟩

def read (model handler : String) : IO Sample := do
  let bytes ← IO.FS.readFile (model ++ "/rust-run.json")
  let p ← IO.ofExcept (Lean.Json.parse bytes >>= decode)
  let sample ← IO.ofExcept (production p model handler)
  IO.println s!"{model}: check, record Log={handler}, Tr.accept, F0020, State::read_back[0] passed"
  match p.answer with
  | .closure xs => IO.println s!"IR cover {xs.length}"
  | .invariant _ xs => IO.println s!"IR and production replay {xs.length}"
  return sample

/-- Inspect the branch taken by Tr.disciplineOf. Its successful return on
    an unsupported carrier cannot stand in for a handle-discipline proof. -/
def carrier (st : _root_.Surface.Check.St) : Except String Unit := do
  let bs ← Tr.boundOf st
  let fx := Tr.fxSt st bs none
  let b ← Tr.behaviorOf fx
  let some c := fx.stateTy | throw "missing state type"
  let cx : Tr.Cx := { st := fx, unit := b.init.2.1, fn := "type_ok" }
  let _ ← Tr.carrierOf cx bs c
  return ()

/-- Snapshot the independent refusals at the installed baseline. Revisit
    these expectations when admitting the keyed fragment. -/
def gaps (p : Packet) : Except String String := do
  let g := p.graph
  let m := p.id.model
  let .error "scope admission" := prepare p | throw "first refusal changed"
  let .refused (.declaration "Log" sp) := _root_.Scope.classifyInput limits g p.call
    | throw "classifier changed"
  let st ← Front.run g m
  let .error "the field logs holds a handler per key" := carrier st
    | throw "handle-discipline coverage changed"
  let [q] ← CertifiedRun.claims st (← Tr.accept g m) | throw "expected a single request"
  if (Frame.selectInput g m).isSome || (Machine.produce g m).isSome then
    throw "F0029 admission changed"
  let .gap (.frame "declaration") := SourceSem.load g m | throw "source admission changed"
  let xs := match p.answer with
    | .closure rows | .invariant _ rows => rows
  if xs.any (fun x => (sourceState p.program x).isSome) then
    throw "source row coverage changed"
  return s!"{m}: written [{q.lo},{q.hi}), first refusal Log [{sp.lo},{sp.hi}); keyed carrier, frame, source declaration and source rows unsupported"

def cross (a b : Sample) : Except String Unit := do
  if Lowering.checkLowering a.ir b.translation.model.M then
    throw "accepted the other handler's translation"
  let parts ← Lowering.provedParts a.packet.program b.translation.meaning
  unless (parts.filter (!·.ok)).map (·.name) == ["next"] do
    throw "expected a transition mismatch alone"

def controls (tail zero : Sample) : Except String Unit := do
  cross tail zero
  cross zero tail
  -- The nested nominal tags are observable before projection. Checking
  -- projected initial states alone would miss a handler substitution.
  let .ok [x] := tail.ir.initStates | throw "Tail initialization"
  let .ok [y] := zero.ir.initStates | throw "Zero initialization"
  unless decide (x ≠ y) && decide (Lowering.bk tail.packet.program x =
      Lowering.bk zero.packet.program y) do
    throw "expected different tagged starts with equal projections"
  let .invariant _ xs := zero.packet.answer | throw "expected Zero replay"
  if replayB zero.ir 1 xs || replayB zero.ir 0 xs.reverse ||
      Witness.replayNamedInvC zero.translation.model.M (traceOf zero.packet xs) 1 then
    throw "accepted wrong slot or reversed witness"

def run : IO Unit := do
  let tail ← read "tail" "Tail"
  let zero ← read "zero" "Zero"
  for sample in [tail,zero] do
    IO.println (← IO.ofExcept (gaps sample.packet))
  IO.ofExcept (controls tail zero)
  IO.println "Different tagged starts project equally. Both crossed next actions, wrong slots and reversed trace rejected."

#eval run
end F0029.RustSearch.ReadBack
