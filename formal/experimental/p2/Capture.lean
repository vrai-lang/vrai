import Terminal
import B1V1Wrapper
import B1OrdinaryTactic

/- Non-issuing closure reader. The Rust parent checks the /1 or /3 recording packet
   against its independent lowering and both child events before quotation.
   Keep the invocation sites the generic semantic IR decoder erases. -/
namespace B1.V1.Receiver.Terminal.Capture
open F0029 F0029.RustSearch Scheduled
open Lean (Json toJson fromJson?)

structure Call where
  target : Nat
  call : CertifiedRun.Site
  receiver : CertifiedRun.Site
  deriving Lean.FromJson, Lean.ToExpr, DecidableEq

structure Input where
  raw : String
  expected : CertifiedRun.Identity
  packet : Packet
  kept : Retained
  calls : List Call
  deriving Lean.ToExpr

def read (expected : CertifiedRun.Identity) (text : String) : Except String Input := do
  let raw ← Json.parse text
  let w : Wire ← fromJson? raw
  let shape := match w.schema with
    | "vrai.rust-search/1" => toJson w == raw
    | "vrai.rust-search/3" => (toJson w).setObjVal! "contract" (.str "vrai.recording/1") == raw
    | _ => false
  unless shape && w.settings == settings &&
      w.kind == "ok" && w.exit == 0 && w.rows.isEmpty && w.name.isEmpty && w.origin == .null do
    throw "expected a strict closure capture"
  let graph ← Surface.decodeGraph w.graph
  let prog ← SpockIR.decodeProgram w.program
  let files ← w.program.getObjValAs? (List String) "files"
  let model ← (← w.program.getObjVal? "model").getObjValAs? CertifiedRun.Site "span"
  let calls ← w.program.getObjValAs? (List Call) "terminal_calls"
  let sites := CertifiedRun.Sites.mk (← CertifiedRun.declarations w.program "actions")
    (← CertifiedRun.declarations w.program "fns")
  let reqs ← w.requests.mapM (request w.requested)
  let names := reqs.map Request.name
  let listings ← w.graph.getObjValAs? (List Json) "inventory"
  unless listings == [Json.mkObj [("model",.str w.requested.model),("invariant",toJson names),
      ("step_property",.arr #[]),("temporal",.arr #[]),("refinement",.arr #[]),
      ("fairness",toJson (0 : Nat))]] do throw "unexpected inventory"
  let kept : Retained := ⟨w.schema,"",w.capture,vm,files,model,[⟨w.requested.model,names,[],[],[],0⟩]⟩
  let obs : Observation := ⟨w.observed,none,w.mandatory,w.cached,w.unchecked,w.exit⟩
  let xs ← CertifiedRun.readRows prog raw "cover"
  return ⟨text,expected,⟨w.requested,obs,w.options,graph,prog,sites,reqs,w.distinct,.closure xs⟩,
    kept,calls⟩

def bound (i : Input) (h : Header) (r : Reading) : Bool :=
  let p := i.packet
  let id := p.id
  let obs := p.observed
  decide (id = i.expected ∧ id = obs.id ∧ AnswerStatus p) &&
  [id.bindings,id.graph,id.sources,id.settings,id.tools,id.run,i.kept.capture].all digest &&
  RustSearch.strict id.model p.options && !obs.cached && obs.unchecked.isEmpty &&
  obs.mandatory == ["initialization","type_checks","deadlock"] &&
  p.graph.root == "." && p.graph.entry == id.entry && p.graph.models.count id.model == 1 &&
  p.graph.lowered.lookup id.model == some none && i.kept.files == p.graph.files.map (·.path) &&
  inventory i.kept p h r.layout &&
  decide (i.calls = r.calls.map fun a => ⟨a.helper.target,position a.call,position a.receiver⟩) &&
  CertifiedRun.continuationFree p.program

def load : IO Input := do
  let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile "expected.json"))
  let id : CertifiedRun.Identity ← IO.ofExcept (fromJson? raw)
  unless toJson id == raw do throw (IO.userError "incorrect parent identity shape")
  IO.ofExcept (read id (← IO.FS.readFile "rust-run.json"))

elab "p2Capture%" : term => do return Lean.toExpr (← load)

end B1.V1.Receiver.Terminal.Capture
