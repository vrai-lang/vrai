import RustSearchReading
import FamilyReaders

/- Match the independent engine classifier to the selected family. Keep the
   order, both selectors and the generated prefix. Packet declaration sites
   are checked by RustSearch.alignOne, distinct from the expression spans. -/
namespace F0029.Bridge
open RustSearch Machine
set_option Elab.async false

abbrev Options := List (String × String)

def invocation (name : String) : Options :=
  [("experimental-certified-run",""),("experimental-require-certification",""),("model",name)]

def occurrences (h : Frame.Input) : List _root_.Scope.OccId :=
  let entry := h.domains.length + h.given.length + 2 + h.assumptions.entries.length
  h.invs.zipIdx.map fun (r,i) =>
    ⟨.invariants,entry,i,[r.owner.text,r.member.text],r.span.lo,r.span.hi⟩

def requests (h : Frame.Input) : List (String × Nat × Nat) :=
  h.invs.zipIdx.map fun (r,i) => (r.owner.text ++ "::" ++ r.member.text,i,i)

def slots (h : Frame.Input) (generated : Bool) : List _root_.Scope.Slot :=
  (if generated then [.generated] else []) ++ h.invs.zipIdx.map fun (_,i) => .request i

structure Selected {g name} (c : Checked g name) (options : Options)
    (b : _root_.Scope.Binding) : Prop where
  admitted : _root_.Scope.Bound limits g ⟨name,options⟩ b
  mode : b.mode = .engineLinked
  model : b.model = name
  settings : b.options = options
  checkedOptions : strict name options = true
  declared : b.invariants = occurrences c.source.frame.header
  generated : (!b.generated.isEmpty) = c.source.plan.generated.isSome
  physical : b.slots = slots c.source.frame.header c.source.plan.generated.isSome
  assumptions : b.assumptions = [] ∧ c.source.frame.header.assumptions = .absent
  policy : b.deadlock.enabled = c.source.frame.header.deadlock
  disabled : b.deadlock.enabled = false

structure Matches (p : Packet) (g : _root_.Surface.Graph) (name : String)
    (options : Options) (h : Frame.Input) : Prop where
  graph : p.graph = g
  entry : p.id.entry = g.entry
  model : p.id.model = name
  settings : p.options = options
  ordered : p.requests.map (fun q => (q.name,q.occurrence,q.position)) = requests h

theorem binding {p r s g name opts b} {c : Checked g name}
    (a : Selected c opts b) (m : Matches p g name opts c.source.frame.header)
    (receipt : ReceiptFor p r s) : s.binding = b := by
  obtain ⟨v,h,_,_⟩ := receipt.checked
  have ok := v.bound
  unfold Packet.call at ok
  rw [m.graph,m.model,m.settings] at ok
  exact h.trans (Option.some.inj (ok.symm.trans a.admitted))

#print axioms binding
run_cmd Induction.audit ``binding
end F0029.Bridge
