import ReadBackSource
import ReadBackPackets

namespace F0029.RustSearch.ReadBack.Tests
open _root_.Surface

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def change (g : Graph) (f : Item → Item) : Graph :=
  {g with files := g.files.map fun file => {file with ast := ⟨file.ast.items.map f⟩}}

def ambiguous : Graph := change tail.graph fun
  | .model m => .model {m with entries := m.entries.flatMap fun
    | e@(.type i as (.mk (.path ⟨[h],p⟩ []) s) span) =>
      [e,.type i as (.mk (.path ⟨[{h with text := "Zero"}],p⟩ []) s) span]
    | e => [e]}
  | it => it

/-- Drop the updated cell from the result, or write the handle back at a
    fixed atom rather than the key from which the handle was taken. -/
def mutate (drop : Bool) : Graph := change tail.graph fun
  | .impl i => .impl {i with items := i.items.map fun f =>
    if f.name.text != "write_read" then f else
    match f.body with
    | .mk ss (.mk (.struct p ts fields base) s) b =>
      let fields := fields.filterMap fun
        | (n,some (.mk (.method r op [.mk none (.mk _ k),v]) t)) =>
          if drop then none else
          let atom := Expr.mk (.path ⟨[⟨"a",k⟩],k⟩) k
          some (n,some (.mk (.method r op [.mk none atom,v]) t))
        | x => some x
      {f with body := .mk ss (.mk (.struct p ts fields base) s) b}
    | _ => f}
  | it => it

def disciplineError (g : Graph) : Option String :=
  match SourceSem.readFrame g "tail" with
  | .gap (.frame msg) => some msg
  | _ => none

def admits (p : Packet) := (source p.graph p.id.model).isSome

theorem positive : admits tail ∧ admits zero := by decide +kernel
theorem conflict : route ambiguous "tail" = none ∧
    (source ambiguous "tail").isSome = false := by decide +kernel

def refusedFor (drop : Bool) (why : String) : Prop :=
  route (mutate drop) "tail" = some (.keyed "Log" "Tail") ∧
  disciplineError (mutate drop) = some ("handle discipline: " ++ why) ∧
  (source (mutate drop) "tail").isSome = false

theorem dropped : refusedFor true "instance not put back exactly once" := by
  unfold refusedFor
  decide +kernel

theorem crossedKey : refusedFor false "instance put in the wrong place" := by
  unfold refusedFor
  decide +kernel

end F0029.RustSearch.ReadBack.Tests
