import InstanceReaders

/- Generalize the direct production prefix in FamilyReaders to imported
units. Retain Check.mkUnits and the exact checker continuation, including
on a graph for which body checking may later fail. -/
namespace F0029.Instance
open _root_.Surface Pipeline.Surface
set_option maxHeartbeats 1600000

inductive Witness (g : Graph) (name : String) where
  | ordinary (checked : Machine.Checked g name)
  | constrained (checked : Machine.Constrained g name)

variable {g : Graph} {name : String}

def Witness.header : Witness g name → Frame.Input
  | .ordinary x => x.source.frame.header
  | .constrained x => x.source.base.frame.header

def Witness.filters : Witness g name → Option Frame.Filters
  | .ordinary _ => none
  | .constrained x => some x.source.input.filters

def Witness.produced : Witness g name → Prop
  | .ordinary x => Machine.produce g name = some x
  | .constrained x => Machine.produceConstrained g name = some x

theorem Witness.origin (w : Witness g name) : w.produced ∧
    ∃ f rest m, g.files = f :: rest ∧ f.path = g.entry ∧
      Frame.named f.ast.items name = [m] ∧ m.base = none ∧
      m.entries = entries w.header w.filters := by
  cases w with
  | ordinary x =>
    obtain ⟨f,rest,m,fs,path,found,base,es⟩ := x.source.frame.exact
    exact ⟨Machine.produce_complete x,f,rest,m,fs,path,found,base,by
      simpa [entries,suffix,header,filters] using es⟩
  | constrained x =>
    obtain ⟨f,m,fs,path,found,base,es,_⟩ :=
      Frame.filtered_exact x.source.origin x.source.base.frame
    exact ⟨Machine.constrained_complete x,f,[],m,fs,path,found,base,es⟩

def start (g : Graph) (f : SourceFile) (m : ModelItem) (us : Array Check.SrcUnit) :=
  { Family.start g f m with units := us }

structure Ready (g : Graph) (name : String) (f : SourceFile) (m : ModelItem)
    (us : Array Check.SrcUnit) : Prop where
  unique : ((Effects.models f.ast).map (·.name.text)).Nodup
  pureFile : Pure.read f.ast = .ok f.ast
  bound : Effects.resolve f.ast (some name) = .ok f.ast
  plain : Effects.resolvePlain f.ast name [] = .ok (f.ast, [])
  slots : (m.entries.map Check.modelKey).Nodup
  units : Check.mkUnits f.ast g = .ok us
  noHandlers : Effects.bindings ((Effects.lift f.ast).getD f.ast) (some name) = []

theorem Ready.checker {f m us} (p : Ready g name f m us)
    (file : g.files.head? = some f)
    (selector : (Effects.models f.ast).any (·.name.text == name) = true)
    (resolved : Check.resolveModel f.ast name = .ok (start g f m us).model) :
    Check.checkModelInfo g name true false = Family.finish (start g f m us) := by
  unfold Check.checkModelInfo
  simp only [file, p.pureFile, Except.mapError, Except.bind, bind]
  rcases name.splitOn "[" with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
    simp only [selector, ↓reduceIte, p.bound, p.plain, resolved, p.units,
      p.noHandlers] <;> rfl

structure Agreement (w : Witness g name) (f : SourceFile) (m : ModelItem)
    (us : Array Check.SrcUnit) : Prop where
  evidence : w.produced
  entry : g.files.head? = some f ∧ f.path = g.entry
  selected : Frame.named f.ast.items name = [m] ∧ m.name.text = name ∧ m.base = none
  units : Check.mkUnits f.ast g = .ok us
  resolution : Check.resolveModel f.ast name = .ok (start g f m us).model
  checker : Check.checkModelInfo g name true false = Family.finish (start g f m us)
  exactEntries : (start g f m us).model.entries = entries w.header w.filters
  reads : ∀ st : Check.St, st.model = (start g f m us).model → Reads st w.header w.filters
  keys : ∀ claimed, Family.matchesKeys g name claimed = true ↔
    w.header.invs.map Frame.Ref.key = claimed

theorem agree (w : Witness g name) {f m us} (file : g.files.head? = some f)
    (selected : (Frame.named f.ast.items name).head? = some m)
    (p : Ready g name f m us) : Agreement w f m us := by
  obtain ⟨ev,f',rest,m',fs,path,named,base,es⟩ := w.origin
  rw [fs,List.head?_cons] at file
  cases Option.some.inj file
  rw [named,List.head?_cons] at selected
  cases Option.some.inj selected
  have found := (Family.named_head f.ast.items name).trans
    (show (Frame.named f.ast.items name).head? = some m by rw [named]; rfl)
  have hit := List.find?_some found
  have selector : (Effects.models f.ast).any (·.name.text == name) = true :=
    List.any_eq_true.mpr ⟨m,List.mem_of_find?_eq_some found,hit⟩
  have resolved : Check.resolveModel f.ast name = .ok (start g f m us).model :=
    Family.resolve p.unique found base p.slots
  refine ⟨ev,⟨by rw [fs]; rfl,path⟩,⟨named,beq_iff_eq.mp hit,base⟩,p.units,resolved,
    p.checker (by rw [fs]; rfl) selector resolved,es,?_,?_⟩
  · intro st model
    exact read (by rw [model]; exact es)
  · have r : Reads (start g f m us) w.header w.filters := read es
    have ordered := r.ordered
    simp only [requests, Tr.setting,Tr.entriesOf,r.expanded,Except.toOption,
      Option.map,Option.getD] at ordered
    have matchKeys : Family.keys g name = some (w.header.invs.map Frame.Ref.key) := by
      unfold Family.keys
      simp only [fs,List.head?_cons,bind,Option.bind,resolved,Except.toOption,
        show (start g f m us).model.entries = entries w.header w.filters from es,
        Option.map,Option.getD,ordered,Family.keys_map]
    simp [Family.matchesKeys,matchKeys]

#print axioms agree
run_cmd Induction.audit ``agree
end F0029.Instance
