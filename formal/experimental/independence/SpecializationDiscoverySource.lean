import Frame
import SpecializationGeneralDomains
import SpecializationProvider
import Pipeline.Surface.Front

/-! The boundary with the model request inventory is the original graph and
selected model. Retain the entire resolved model. No caller supplies a list of
requests, pre-resolved units or a successful run of the recording checker. -/
namespace Independence.Discovery
open Surface Check

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

/-- Exclude syntax that can rewrite the entry file or synthesize methods.
The actual production readers below still handle uses and model inheritance. -/
def ordinary (f : File) : Bool :=
  f.items.all fun
    | .trait _ | .interface _ => false
    | .impl i => i.bounds.isEmpty
    | _ => true

def untouched (f : File) (name : String) : Bool :=
  (match Pure.desugar f (fresh := true) with | .ok none => true | _ => false) &&
  (Effects.bindings f (some name)).isEmpty

structure Source where
  written : ModelItem
  units : Array SrcUnit
  model : ResolvedModel

def Source.start (src : Source) : St :=
  {units := src.units, model := src.model, record := true}

def read (g : Graph) (name : String) : Option Source := do
  let f ← g.files.head?
  guard (f.path == g.entry && ordinary f.ast && untouched f.ast name &&
    (Effects.models f.ast).any (·.name.text == name))
  let [written] := F0029.Frame.named f.ast.items name | none
  let m ← (resolveModel f.ast name).toOption
  let us ← (mkUnits f.ast g).toOption
  return ⟨written,us,m⟩

theorem read_origin {g name src} (ok : read g name = some src) :
    ∃ f, g.files.head? = some f ∧ f.path = g.entry ∧ ordinary f.ast = true ∧ untouched f.ast name = true ∧
      (Effects.models f.ast).any (·.name.text == name) = true ∧
      F0029.Frame.named f.ast.items name = [src.written] ∧
      resolveModel f.ast name = .ok src.model ∧ mkUnits f.ast g = .ok src.units := by
  obtain ⟨f,file,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,test,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i written named
  obtain ⟨m,sel,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨us,units,eq⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj eq
  simp only [guard, failure, pure] at test
  split at test <;> try contradiction
  rename_i good
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  refine ⟨f,file,good.1.1.1,good.1.1.2,good.1.2,good.2,named,?_,?_⟩
  · cases e : resolveModel f.ast name <;> simp [e,Except.toOption] at sel
    rw [sel]
  · cases e : mkUnits f.ast g <;> simp [e,Except.toOption] at units
    rw [units]

private theorem noTraits {f : File} (ok : ordinary f = true) :
    Effects.lift f = none ∧ (∀ name, Effects.resolve f (some name) = .ok f) ∧
    (∀ name, Effects.resolvePlain f name [] = .ok (f,[])) := by
  simp only [ordinary,List.all_eq_true] at ok
  have lift : Effects.lift f = none := by
    unfold Effects.lift
    simp only
    rw [List.filterMap_eq_nil_iff.mpr (by
      intro i hi
      specialize ok i hi
      cases i <;> first | rfl | contradiction)]
    rfl
  refine ⟨lift,fun name => ?_,fun name => ?_⟩
  · unfold Effects.resolve
    simp only [lift,Option.getD,Effects.renameBound,List.filterMap_map]
    rw [List.filterMap_eq_nil_iff.mpr (by
      intro i hi
      specialize ok i hi
      cases i <;> first | rfl | contradiction)]
    rfl
  · unfold Effects.resolvePlain
    simp only
    rw [List.filterMap_eq_nil_iff.mpr (by
      intro i hi
      specialize ok i hi
      cases i <;> first | rfl | contradiction)]
    rfl

def Source.finish (src : Source) : Except Diag (ModelInfo × St) := do
  let (info,st) ← (Check.run false).run src.start
  return (info,{st with effects := []})

/-- Equality of continuations includes failing checker runs. -/
theorem reader {g name src} (ok : read g name = some src) :
    checkModelInfo g name true false = src.finish := by
  obtain ⟨f,file,_,ord,test,selected,_,model,units⟩ := read_origin ok
  obtain ⟨lift,bound,plain⟩ := noTraits ord
  simp only [untouched,Bool.and_eq_true,List.isEmpty_iff] at test
  have raw : Pure.read f.ast = .ok f.ast := by
    unfold Pure.read
    cases e : Pure.desugar f.ast (fresh := true) with
    | error => simp [e] at test
    | ok a => cases a <;> first | rfl | simp [e] at test
  unfold checkModelInfo
  simp only [file,raw,Except.mapError,Except.bind,Bind.bind]
  rcases name.splitOn "[" with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
    simp only [selected,↓reduceIte,bound,plain,model,units,lift,Option.getD,test.2] <;> rfl

end Independence.Discovery
