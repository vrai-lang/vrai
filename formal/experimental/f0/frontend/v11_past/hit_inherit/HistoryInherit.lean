import ModelCompose
import HistoryCase

/-!
# Local history goals after model inheritance (F0027)

The selection keeps the original graph and model as indices. Its composition
retains the ancestry and each winning writer's item and entry indices. Use
the complete flattening, including settings unsupported by the reader.
-/

namespace F0.V11.HistoryInherit
open Surface HistoryGoalReader

inductive Error where
  | composition (why : Models.Error)
  | history (why : Refusal)

structure Selection (g : Graph) (name : String) where
  composition : Models.Composition
  reader : Reader composition.flatten name
  composed : Models.compose g name .rust = .ok composition
  selected : HistoryGoalReader.read composition.flatten name = .ok reader

def read (g : Graph) (name : String) : Except Error (Selection g name) :=
  match hc : Models.compose g name .rust with
  | .error why => .error (.composition why)
  | .ok c =>
    match hr : HistoryGoalReader.read c.flatten name with
    | .error why => .error (.history why)
    | .ok r => .ok ⟨c, r, hc, hr⟩

variable {g : Graph} {name : String}

/-- Positions in the selected model index the complete ordered slots,
including any replacements. The writer's position is a separate index. -/
theorem entries (c : Models.Composition) (s : Source c.flatten name) :
    s.model.entries = c.slots.map (·.entry) := by
  have member : s.model ∈ Handle.modelsOf name s.file.ast.items := by
    rw [s.selected]
    exact List.mem_singleton_self _
  unfold Handle.modelsOf at member
  obtain ⟨item, present, chosen⟩ := List.mem_filterMap.mp member
  have model : item = .model s.model := by
    cases item with
    | model m =>
      change (if m.name.text == name then some m else none) = some s.model at chosen
      split at chosen
      · exact congrArg Item.model (Option.some.inj chosen)
      · contradiction
    | _ => cases chosen
  have file := (List.cons.inj s.sole).1
  rw [model, ← file] at present
  obtain ⟨original, _, rendered⟩ := List.mem_filterMap.mp present
  cases original with
  | model m =>
    change (if m.name.text == c.selected.name.text then
      some (Item.model { m with base := none, entries := c.slots.map (·.entry) })
      else none) = some (Item.model s.model) at rendered
    split at rendered
    · exact congrArg ModelItem.entries (Item.model.inj (Option.some.inj rendered)).symm
    · contradiction
  | _ => cases rendered

/-- The environment sees the same entries after handler bindings are
accounted for. In particular a constant is checked in the environment
that links both the actions and the ordered predicate roots. -/
theorem read_sound (s : Selection g name) :
    Models.compose g name .rust = .ok s.composition ∧
    HistoryGoalReader.read s.composition.flatten name = .ok s.reader ∧
    s.reader.source.model.entries = s.composition.slots.map (·.entry) ∧
    s.reader.source.normal.entries =
      (s.composition.slots.map (·.entry)).filter (!Handle.isBinding ·) ∧
    environment s.reader.source.image.ast.items s.reader.source.normal.entries =
      .ok (s.reader.source.givens, s.reader.source.env) ∧
    constBounds s.reader.defs s.reader.source.givens s.reader.source.env.consts = .ok () ∧
    inputs s.reader.source = .ok s.reader.args ∧
    linkModel s.reader.source.env (roots s.reader.args s.reader.stages) = .ok s.reader.linked ∧
    Handle.committed s.reader.linked (operations s.reader.source) = true ∧
    start s.reader.args s.reader.program.prog = .ok s.reader.program.starts ∧
    HistoryCase.BoundRows s.reader := by
  have ordered := entries s.composition s.reader.source
  refine ⟨s.composed, s.selected, ordered, ?_, s.reader.source.validated,
    s.reader.constantsOk, s.reader.obligations, s.reader.linkage, s.reader.commitOk,
    s.reader.initial, HistoryCase.rows_sound s.reader⟩
  obtain ⟨f, m, w, norm⟩ := Handle.normalizes_iff.mp s.reader.source.normalized
  have file := (List.cons.inj (norm.selected.file.symm.trans s.reader.source.sole)).1
  subst f
  have same := (List.cons.inj (norm.selected.model.symm.trans s.reader.source.selected)).1
  rw [← ordered, ← same]
  exact (Handle.settings norm).2.1

end F0.V11.HistoryInherit
