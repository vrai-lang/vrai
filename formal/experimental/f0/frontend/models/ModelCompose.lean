import F0Input

namespace F0.Models
open Surface SourceSem

inductive Key where
  | atoms (name : String)
  | binding (name : String)
  | setting (name : String)
  | spec
  | refines
  | handler (path : List String)
  deriving DecidableEq

def key : ModelEntry → Key
  | .atoms n .. => .atoms n.text
  | .const n .. => .binding n.text
  | .set k .. => .setting k.text
  | .spec .. => .spec
  | .refines .. => .refines
  | .type p .. => .handler (p.segments.map (·.text))

inductive Origin where
  | declaration (item : Nat)
  | model (name : String) (item entry : Nat)
  deriving DecidableEq

structure Slot where
  origin : Origin
  entry : ModelEntry

-- A replacement keeps its inherited position and takes the writer's location.
def put (slots : List Slot) (x : Slot) : List Slot :=
  if slots.any (fun y => key y.entry == key x.entry) then
    slots.map fun y => if key y.entry = key x.entry then x else y
  else slots ++ [x]

theorem writer_wins (slots : List Slot) (x : Slot) :
    x ∈ put slots x := by
  unfold put
  split
  · rename_i h
    obtain ⟨y, hy, he⟩ := List.any_eq_true.mp h
    exact List.mem_map.mpr ⟨y, hy, ite_eq_left (eq_of_beq he)⟩
  · simp

inductive Policy where
  | rust
  | overridableDefaults
  deriving DecidableEq

inductive Error where
  | unit | duplicateModel | duplicateConst | unknownModel | cycle | duplicateEntry
  | unknownConst | fixedConst | missingConst | invalid
  deriving DecidableEq, Repr

private def chain (ms : List (ModelItem × Nat)) :
    Nat → String → Except Error (List (ModelItem × Nat))
  | 0, _ => .error .cycle
  | n+1, name => do
    let some m := ms.find? (·.1.name.text == name) | throw .unknownModel
    match m.1.base with
    | none => return [m]
    | some b => return (← chain ms n b.text) ++ [m]

private def merge (acc : List Slot) (m : ModelItem × Nat) : Except Error (List Slot) := do
  let own := m.1.entries.map key
  unless own.Nodup do throw .duplicateEntry
  -- Rust resolve_model also clears these inherited settings on a new spec.
  let keep := if Key.spec ∈ own then acc.filter fun s =>
      !(["init", "next", "fairness"].any fun k =>
        key s.entry == .setting k && !own.contains (.setting k))
    else acc
  return m.1.entries.zipIdx.foldl (fun xs (e, i) =>
    put xs ⟨.model m.1.name.text m.2 i, e⟩) keep

/-- Structural composition only. Retain the original item and entry positions
    even when model declarations are removed from the single-selection graph. -/
structure Composition where
  source : Graph
  file : SourceFile
  selected : ModelItem
  lineage : List (ModelItem × Nat)
  slots : List Slot
  policy : Policy

def compose (g : Graph) (name : String) (policy := Policy.rust) :
    Except Error Composition := do
  let [f] := g.files | throw .unit
  let items := f.ast.items.zipIdx
  let ms := items.filterMap fun | (.model m, i) => some (m, i) | _ => none
  let cs := items.filterMap fun | (.const c, i) => some (c, i) | _ => none
  unless (ms.map (·.1.name.text)).Nodup do throw .duplicateModel
  unless (cs.map (·.1.name.text)).Nodup do throw .duplicateConst
  let some (target, _) := ms.find? (·.1.name.text == name) | throw .unknownModel
  let path ← chain ms (ms.length + 1) name
  let mut slots ← path.foldlM merge []
  for s in slots do
    if let .const n .. := s.entry then
      let some (c, _) := cs.find? (·.1.name.text == n.text) | throw .unknownConst
      if c.value.isSome && policy == .rust then throw .fixedConst
  for (c, i) in cs do
    unless slots.any (fun s => key s.entry == .binding c.name.text) do
      let some v := c.value | throw .missingConst
      slots := slots ++ [⟨.declaration i, .const c.name v c.span⟩]
  return ⟨g, f, target, path, slots, policy⟩

private def render (c : Composition) (xs : List Slot) : Graph :=
  let name := c.selected.name.text
  let items := c.file.ast.items.filterMap fun
    | .const d => some (.const { d with value := none })
    | .model m => if m.name.text == name then
        some (.model { m with base := none, entries := xs.map (·.entry) }) else none
    | i => some i
  { c.source with models := [name], lowered := [], files := [{ c.file with ast := ⟨items⟩ }] }

def Composition.flatten (c : Composition) := render c c.slots

-- These requests require separate consumers. Never erase constraints, spec,
-- refines, handlers or unrecognized settings to obtain a load.
def deferred : ModelEntry → Bool
  | .set k .. => ["expect", "inductive", "symmetry", "properties", "step_properties",
      "fairness", "rankings"].contains k.text
  | _ => false

def Composition.pending (c : Composition) := c.slots.filter (deferred ·.entry)
def Composition.positions (c : Composition) := c.slots.filter (!deferred ·.entry)
def Composition.frameGraph (c : Composition) := render c c.positions

/-- Initialization of the frame projection only. The complete effective requests
    remain in composition.flatten, including explicitly written empty lists. -/
structure Resolved where
  composition : Composition
  ctx : Ctx
  starts : List Val
  ready : load composition.frameGraph composition.selected.name.text = .ready ctx starts

def resolve (g : Graph) (name : String) (policy := Policy.rust) :
    Except Error Resolved := do
  let c ← compose g name policy
  let some p := F0.loaded c.frameGraph c.selected.name.text | throw .invalid
  return ⟨c, p.val.1, p.val.2, p.property⟩

end F0.Models
