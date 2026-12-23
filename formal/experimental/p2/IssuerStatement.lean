import RustSearchQuotation
import CertifiedRun.Order
import SemVerdict

/- Draft #577 statement. Only the pinned, deadlock-enabled, two-arm
   terminal handshake is in scope. No admission or verifier premise. -/
namespace F0029.RustSearch.Handshake.V1

def contract := "vrai.handshake-source/1"

elab "handshakeGraph%" : term => do
  F0029.quoteGraph (← IO.FS.readFile "graph.json")

def reference : Surface.Graph := handshakeGraph%

abbrev Site := Nat × CertifiedRun.Site × CertifiedRun.Site

structure Subject where
  wire : String
  parent : CertifiedRun.Identity
  packet : Packet
  sites : List Site
  deriving Lean.ToExpr

def Subject.proposal (s : Subject) : Packet × Result := (s.packet, .closure s.packet.distinct)

structure Certifies (tag : String) (initial current : Subject) (q : Packet)
    (result : Result) : Prop where
  version : tag = contract
  unchanged : current = initial
  packet : q = initial.packet
  identity : q.id = initial.parent ∧ q.observed.id = q.id
  source : q.graph = reference ∧ q.id.model = "mc"
  requests : q.requests.map Request.name = ["State::inv"]
  checks : q.observed.mandatory = ["initialization", "type_checks", "deadlock"]
  strict : q.observed.exit = 0 ∧ q.observed.cached = false ∧ q.observed.unchecked = []
  deadlock : q.program.model.deadlock = true
  calls : initial.sites =
    [(1, ⟨0,926,946⟩, ⟨0,926,930⟩), (2, ⟨0,948,968⟩, ⟨0,948,952⟩)]
  order : CertifiedRun.continuationFree q.program = true
  arms : q.program.actions[q.program.model.next]?.isSome = true ∧
    q.program.actions[q.program.model.next]?.map (·.body) =
      (initial.sites.mapM fun site => q.program.actions[site.1]?.map (·.body)).map SpockIR.Step.any
  cover : ∃ xs, q.answer = .closure xs ∧ xs.length = 4
  count : q.distinct = 4 ∧ result = .closure q.distinct
  safe : SourceSem.Safe q.graph q.id.model
  closed : ∃ ctx starts rows, SourceSem.load q.graph q.id.model = .ready ctx starts ∧
    SourceSem.Closure ctx starts rows ∧ rows.length = 4 ∧
    ∀ v, SourceSem.Reachable ctx starts v → v ∈ rows

end F0029.RustSearch.Handshake.V1
