import CertifiedRun.Transport
import CertifiedRun.Order

/- The private interface frozen at codex/m8-driver b015b197f. B3 checks
   custody, duplicate JSON keys, the independent lowering, argv and hashes
   against its retained observation. The verifier receives just one input. -/
namespace F0029.RustSearch
open Lean (Json toJson fromJson?)

deriving instance Lean.ToJson for CertifiedRun.Identity

structure Wire where
  schema : String
  requested : CertifiedRun.Identity
  observed : CertifiedRun.Identity
  options : List (String × String)
  graph : Json
  program : Json
  settings : Json
  requests : List Json
  mandatory : List String
  capture : String
  cached : Bool
  unchecked : List String
  distinct : Nat
  exit : Nat
  kind : String
  cover : List Json
  rows : List Json
  name : String
  origin : Json
  deriving Lean.FromJson, Lean.ToJson

structure Request where
  name : String
  occurrence : Nat
  position : Nat
  file : String
  lo : Nat
  hi : Nat
  deriving DecidableEq

/-- The declaration span belongs to the executed IR. The source
    occurrence's expression span is read separately from the graph. -/
def Request.json (id : CertifiedRun.Identity) (q : Request) : Json :=
  let binding := Json.mkObj [("model",.str id.model),("bindings",Json.mkObj [])]
  let model := Json.mkObj [("entry",.str id.entry),("binding",binding)]
  let site := Json.mkObj [("file",.str q.file),("lo",toJson q.lo),("hi",toJson q.hi)]
  let setting := Json.mkObj [("site",site),("position",toJson q.position)]
  let key := Json.mkObj [("model",model),("kind",.str "invariant"),("name",.str q.name),
    ("specialization",.arr #[]),("occurrence",toJson q.occurrence),
    ("origin",Json.mkObj [("setting",setting)])]
  Json.mkObj [("key",key),("resolution",.str "resolved")]

def request (id : CertifiedRun.Identity) (raw : Json) : Except String Request := do
  let key ← raw.getObjVal? "key"
  let setting ← (← key.getObjVal? "origin").getObjVal? "setting"
  let site ← setting.getObjVal? "site"
  let q : Request := ⟨← key.getObjValAs? _ "name",← key.getObjValAs? _ "occurrence",
    ← setting.getObjValAs? _ "position",← site.getObjValAs? _ "file",
    ← site.getObjValAs? _ "lo",← site.getObjValAs? _ "hi"⟩
  unless q.json id == raw && !q.file.isEmpty && !q.name.isEmpty &&
      [q.lo,q.hi,q.position,q.occurrence].all (· ≤ 4294967295) do
    throw "malformed or unsupported request"
  return q

inductive Answer where
  | closure (cover : List SpockIR.Val)
  | invariant (name : String) (rows : List SpockIR.Val)
  | deadlock (rows : List SpockIR.Val)

structure Observation where
  id : CertifiedRun.Identity
  origin : Option CertifiedRun.Identity
  mandatory : List String
  cached : Bool
  unchecked : List String
  exit : Nat

structure Packet where
  id : CertifiedRun.Identity
  observed : Observation
  options : List (String × String)
  graph : _root_.Surface.Graph
  program : SpockIR.Program
  sites : CertifiedRun.Sites
  requests : List Request
  distinct : Nat
  answer : Answer

def settings : Json := Json.mkObj [
  ("backend",.str "Vm"),("workers",toJson (1 : Nat)),("gpu",.bool false),
  ("progress",.bool false),("cache",.bool false),("max_distinct",.null),
  ("expected_distinct",.null),("max_memory_bytes",.null),("coi",.bool false),("por",.bool false)]

def digest (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c => "0123456789abcdef".toList.contains c

def strict (model : String) (opts : List (String × String)) : Bool :=
  let values := fun key => (opts.filter (·.1 == key)).map Prod.snd
  values "experimental-certified-run" == [""] &&
  values "experimental-require-certification" == [""] && values "model" == [model] &&
  (values "root").length ≤ 1 && opts.all fun (k,v) =>
    ["experimental-certified-run","experimental-require-certification","model"].contains k ||
      (k == "root" && !v.isEmpty)

/-- Exact Rust Mandatory order. Derive this from the executed IR again
    in the kernel, independently of the transport decoder. -/
def requiredChecks (enabled : Bool) : List String :=
  if enabled then ["initialization","type_checks","deadlock"] else ["initialization","type_checks"]

/-- Custody of the byte stream belongs to B3. Retain the engine's own
    identity, witness origin and mandatory inventory in the theorem. -/
def Observed (p : Packet) : Prop :=
  p.id = p.observed.id ∧ p.id.entry = p.graph.entry ∧ p.id.model = p.program.model.name ∧
  strict p.id.model p.options = true ∧ p.observed.mandatory = requiredChecks p.program.model.deadlock ∧
  p.observed.cached = false ∧ p.observed.unchecked = [] ∧
  match p.answer with
  | .closure _ => p.observed.origin = none ∧ p.observed.exit = 0
  | .deadlock xs => p.program.model.deadlock = true ∧ p.observed.origin = some p.id ∧ p.observed.exit = 11 ∧ xs ≠ []
  | .invariant .. => p.program.model.deadlock = false ∧ p.observed.origin = some p.id ∧ p.observed.exit = 12

instance (p : Packet) : Decidable (Observed p) := by
  unfold Observed
  split <;> infer_instance

def decodePayload (raw : Json) : Except String Packet := do
  let w : Wire ← fromJson? raw
  let id := w.requested
  let schema := if w.kind == "deadlock" then "vrai.rust-search/2" else "vrai.rust-search/1"
  unless w.schema == schema && toJson w == raw do throw "invalid wire record"
  unless !id.entry.isEmpty && !id.model.isEmpty && id == w.observed &&
      [id.bindings,id.graph,id.sources,id.settings,id.tools,id.run,
      w.capture].all digest do throw "bad observation identity"
  unless strict id.model w.options && w.settings == settings && !w.cached &&
      w.unchecked.isEmpty && w.distinct > 0 do throw "unsupported search or incomplete observation"
  let requests ← w.requests.mapM (request id)
  let graph ← _root_.Surface.decodeGraph w.graph
  let files : List String ← w.program.getObjValAs? _ "files"
  let program ← SpockIR.decodeProgram w.program
  unless !w.requests.isEmpty && w.mandatory == requiredChecks program.model.deadlock do
    throw "missing requests or mandatory checks"
  unless graph.root == "." && graph.entry == id.entry && graph.models.count id.model == 1 &&
      graph.lowered.lookup id.model == some none && program.model.name == id.model &&
      files == graph.files.map (·.path) do throw "wrong model, entry or IR layout"
  let listings : List Json ← w.graph.getObjValAs? _ "inventory"
  let selected ← listings.filterM fun j => do return (← j.getObjValAs? String "model") == id.model
  unless selected == [Json.mkObj [("model",.str id.model),
      ("invariant",toJson (requests.map Request.name)),("step_property",.arr #[]),
      ("temporal",.arr #[]),("refinement",.arr #[]),("fairness",toJson (0 : Nat))]] do
    throw "exported requests differ"
  let sites := CertifiedRun.Sites.mk (← CertifiedRun.declarations w.program "actions")
    (← CertifiedRun.declarations w.program "fns")
  let answer ← match w.kind, w.exit with
    | "ok", 0 => do
      unless w.rows.isEmpty && w.name.isEmpty && w.origin == .null do throw "mixed result"
      let xs ← CertifiedRun.readRows program raw "cover"
      unless xs.length == w.distinct && decide xs.Nodup do throw "invalid cover count or duplicates"
      pure (Answer.closure xs)
    | "deadlock", 11 => do
      unless program.model.deadlock && w.cover.isEmpty && !w.rows.isEmpty &&
          w.name.isEmpty && w.origin == toJson id do throw "invalid mandatory deadlock trace"
      pure (Answer.deadlock (← CertifiedRun.readRows program raw "rows"))
    | "invariant", 12 => do
      if program.model.deadlock then throw "unsupported enabled invariant replay"
      unless w.cover.isEmpty && !w.rows.isEmpty && !w.name.isEmpty && w.origin == toJson id do
        throw "missing or foreign trace"
      pure (Answer.invariant w.name (← CertifiedRun.readRows program raw "rows"))
    | _, _ => throw "unsupported outcome or wrong engine exit"
  let observed : Observation :=
    ⟨w.observed,← fromJson? w.origin,w.mandatory,w.cached,w.unchecked,w.exit⟩
  return ⟨id,observed,w.options,graph,program,sites,requests,w.distinct,answer⟩

end F0029.RustSearch
