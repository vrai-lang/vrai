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

private def unchanged (f : File) : Bool :=
  match Pure.desugar f (fresh := true) with | .ok none => true | _ => false

def untouched (f : File) (name : String) : Bool :=
  unchanged f && (Effects.bindings f (some name)).isEmpty

structure Source where
  written : ModelItem
  units : Array SrcUnit
  model : ResolvedModel

def Source.start (src : Source) : St :=
  {units := src.units, model := src.model, record := true}

private def fromEntry (g : Graph) (name : String) (ast : File) : Option Source := do
  guard (ordinary ast && (Effects.bindings ast (some name)).isEmpty &&
    (Effects.models ast).any (·.name.text == name))
  let [written] := F0029.Frame.named ast.items name | none
  let m ← (resolveModel ast name).toOption
  let us ← (mkUnits ast g).toOption
  return ⟨written,us,m⟩

/-- Only the original, unmodified entry can supply discovery evidence. -/
def read (g : Graph) (name : String) : Option Source := do
  let f ← g.files.head?
  guard (f.path == g.entry && unchanged f.ast)
  fromEntry g name f.ast

/-- Production can remove pure traits before it initializes the checker.
Use that same entry for metering, including when discovery is out of scope. -/
def meteredSource (g : Graph) (name : String) : Option Source := do
  let f ← g.files.head?
  let ast ← (Pure.read f.ast).toOption
  fromEntry g name ast

private theorem fromEntry_origin {g name ast src} (ok : fromEntry g name ast = some src) :
    ordinary ast = true ∧ Effects.bindings ast (some name) = [] ∧
    (Effects.models ast).any (·.name.text == name) = true ∧
    F0029.Frame.named ast.items name = [src.written] ∧
    resolveModel ast name = .ok src.model ∧ mkUnits ast g = .ok src.units := by
  obtain ⟨_,test,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h <;> try contradiction
  rename_i written named
  obtain ⟨m,sel,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨us,units,eq⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj eq
  simp only [guard, failure, pure] at test
  split at test <;> try contradiction
  rename_i good
  simp only [Bool.and_eq_true,List.isEmpty_iff] at good
  refine ⟨good.1.1,good.1.2,good.2,named,?_,?_⟩
  · cases e : resolveModel ast name <;> simp [e,Except.toOption] at sel
    rw [sel]
  · cases e : mkUnits ast g <;> simp [e,Except.toOption] at units
    rw [units]

theorem read_origin {g name src} (ok : read g name = some src) :
    ∃ f, g.files.head? = some f ∧ f.path = g.entry ∧ ordinary f.ast = true ∧ untouched f.ast name = true ∧
      (Effects.models f.ast).any (·.name.text == name) = true ∧
      F0029.Frame.named f.ast.items name = [src.written] ∧
      resolveModel f.ast name = .ok src.model ∧ mkUnits f.ast g = .ok src.units := by
  obtain ⟨f,file,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,test,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ord,bindings,rest⟩ := fromEntry_origin h
  simp only [guard, failure, pure] at test
  split at test <;> try contradiction
  rename_i good
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  exact ⟨f,file,good.1,ord,by simp [untouched,good.2,bindings],rest⟩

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

theorem read_metered {g name src} (ok : read g name = some src) :
    meteredSource g name = some src := by
  obtain ⟨f,file,_,_,test,_⟩ := read_origin ok
  have raw : Pure.read f.ast = .ok f.ast := by
    unfold Pure.read
    cases e : Pure.desugar f.ast (fresh := true) with
    | error => simp [untouched,unchanged,e] at test
    | ok a => cases a <;> first | rfl | simp [untouched,unchanged,e] at test
  obtain ⟨f',file',h⟩ := Option.bind_eq_some_iff.mp ok
  rw [file] at file'
  cases file'
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  simpa only [meteredSource,file,Bind.bind,Option.bind,raw,Except.toOption] using h

theorem metered_reader {g name src} (ok : meteredSource g name = some src) :
    checkModelInfo g name true false = src.finish := by
  obtain ⟨f,file,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ast,raw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ord,bindings,selected,_,model,units⟩ := fromEntry_origin h
  obtain ⟨lift,bound,plain⟩ := noTraits ord
  have parsed : Pure.read f.ast = .ok ast := by
    cases e : Pure.read f.ast <;> simp [e,Except.toOption] at raw
    rw [raw]
  unfold checkModelInfo
  simp only [file,parsed,Except.mapError,Except.bind,Bind.bind]
  rcases name.splitOn "[" with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
    simp only [selected,↓reduceIte,bound,plain,model,units,lift,Option.getD,bindings] <;> rfl

/-- Equality of continuations includes failing checker runs. -/
theorem reader {g name src} (ok : read g name = some src) :
    checkModelInfo g name true false = src.finish :=
  metered_reader (read_metered ok)

end Independence.Discovery
