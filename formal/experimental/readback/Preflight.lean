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

def run : IO Unit := do
  let _ ← read "tail" "Tail"
  let _ ← read "zero" "Zero"

#eval run
end F0029.RustSearch.ReadBack
