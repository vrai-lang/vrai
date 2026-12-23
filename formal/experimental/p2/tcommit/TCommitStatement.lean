import RustSearchQuotation
import SemVerdict

/- Unsigned #577 draft. The endpoint mentions source semantics and executed
   values, never the derivation, its validators or an acceptance premise. -/
namespace F0029.RustSearch.TCommit.V1

def contract := "vrai.tcommit-source/1"

elab "tcommitGraph%" : term => do F0029.quoteGraph (← IO.FS.readFile "graph.json")

def reference : Surface.Graph := tcommitGraph%

abbrev Edge := Nat × Nat × SpockIR.Val × SpockIR.Val
abbrev Row := SpockIR.Val × List Edge

structure Subject where
  wire : String
  parent : CertifiedRun.Identity
  tag : String
  packet : Packet
  rows : List Row
  deriving Lean.ToExpr

def Subject.proposal (s : Subject) : Packet × Result := (s.packet, .closure s.packet.distinct)

def outputs (r : Row) := r.2.map (·.2.2.2)

/-- Both decision arms for each key, in the original branch order. -/
def pairs : List Edge → Prop
  | [(1,0,k,_),(1,1,l,_),(1,0,m,_),(1,1,n,_),(1,0,u,_),(1,1,v,_)] =>
    k = l ∧ m = n ∧ u = v ∧ k = .atom 0 0 ∧ m = .atom 0 1 ∧ u = .atom 0 2
  | _ => False

structure Certifies (tag : String) (initial current : Subject) (q : Packet)
    (result : Result) : Prop where
  version : tag = contract ∧ initial.tag = tag
  unchanged : current = initial
  packet : q = initial.packet
  identity : q.id = initial.parent ∧ q.observed.id = q.id
  source : q.graph = reference ∧ q.id.entry = "tcommit.spock" ∧ q.id.model = "three_rms" ∧
    q.id.graph = "49bdc2f8876f9ad784aefeae79dec51afaf32e825cf4b2f372488c120ec14bff"
  requests : q.requests = [⟨"State::consistent",0,0,"tcommit.spock",1347,1483⟩]
  checks : q.observed.mandatory = ["initialization","type_checks"]
  finished : q.observed.exit = 0 ∧ q.observed.cached = false ∧ q.observed.unchecked = []
  deadlock : q.program.model.deadlock = false
  free : CertifiedRun.continuationFree q.program = true
  cover : q.answer = .closure (initial.rows.map Prod.fst)
  count : initial.rows.length = 34 ∧ q.distinct = 34 ∧ result = .closure 34 ∧
    (initial.rows.map (fun r => r.2.length)).sum = 93
  simultaneous : ∃ r ∈ initial.rows, pairs r.2
  executed : ∃ c, SpockIR.Ctx.load q.program = .ok c ∧
    initial.rows.map (fun r => c.successors r.1) =
      initial.rows.map (fun r => .ok (outputs r))
  ordered : ∃ ctx starts ss, SourceSem.load q.graph q.id.model = .ready ctx starts ∧
    ctx.frame.deadlock.enabled = false ∧
    sourceRows q.program (initial.rows.map Prod.fst) = some ss ∧
    ss.Nodup ∧ ss.length = 34 ∧ SourceSem.Closure ctx starts ss ∧
    ss.map (SourceSem.step ctx) =
      initial.rows.map (fun r => SourceSem.Run.done
        ((sourceRows q.program (outputs r)).getD []) false) ∧
    initial.rows.all (fun r => (sourceRows q.program (outputs r)).isSome) = true
  safe : SourceSem.Safe q.graph q.id.model

end F0029.RustSearch.TCommit.V1
