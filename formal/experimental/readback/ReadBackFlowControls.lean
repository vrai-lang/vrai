import ReadBackIRControls

namespace F0029.RustSearch.ReadBack.Tests
open SpockIR

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

inductive Change where
  | drop
  | cross
  | leak

/-- Keep the original graph, handler selection and answer. Damage only
    the IR update. The leaked handle goes to an ordinary integer field. -/
def edit (how : Change) (s : Step) : Step :=
  match s with
  | .ite c a b => .ite c (edit how a) b
  | .let_ k v a => .let_ k v (edit how a)
  | .bind k op args a => .bind k op args (edit how a)
  | .yield (.mk (.update base updates) t) =>
    .yield (.mk (.update base (updates.flatMap fun u => match u with
      | ([.field i,.index (.mk _ kt)],v) => match how with
        | .drop => []
        | .cross => [([.field i,.index (.mk (.atom 0 1) kt)],v)]
        | .leak => [u,([.field 0],v)]
      | _ => [u])) t)
  | x => x

def damaged (how : Change) : Packet :=
  let pr := tail.program
  {tail with program := {pr with actions := pr.actions.map fun a =>
    if a.name == "State::write_read" then {a with body := edit how a.body} else a}}

theorem committed_once : linked (damaged .drop) = false ∧
    linked (damaged .cross) = false ∧ linked (damaged .leak) = false := by decide +kernel

end F0029.RustSearch.ReadBack.Tests
