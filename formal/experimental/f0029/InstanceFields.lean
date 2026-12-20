import InstanceConstants
import InstanceDefinitions

/- Connect Check.defineTypes to the production checker continuation and
to both representations of the selected evidence checker's state. -/
namespace F0029.Instance
open _root_.Surface _root_.Surface.Check
open Family.Decl (Changes applyEdits)
open Pipeline.Surface.Front (lay layDepth)
set_option maxHeartbeats 1800000
set_option Elab.async false

def Witness.state {g name} : Witness g name → Machine.Shape
  | .ordinary x => x.source.plan.state
  | .constrained x => x.source.base.plan.state

namespace Fields

def ids (b : Names.Book) : Family.Decl.Names :=
  b.entries.filterMap fun | (k,.def_ i) => some (k,i) | _ => none

def entries (ns : Family.Decl.Names) :=
  ns.map fun (k,i) => (k,TypeName.def_ i)

private theorem find (ns : Family.Decl.Names) (key : String) :
    (entries ns).lookup key = (ns.lookup key).map TypeName.def_ := by
  induction ns with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k,i⟩ := p
    simp only [entries,List.map_cons,List.lookup_cons] at *
    cases key == k <;> first | rfl | exact ih

def finish (s : St) : Except Diag (ModelInfo × St) := do
  let (info,st) ← Names.afterDefinitions.run s
  return (info,{st with effects := []})

theorem continueAt {s t : St} (defs : defineTypes.run s = .ok ((),t)) :
    Constants.finish s = finish t := by
  have eq : Names.afterBindings.run s = Names.afterDefinitions.run t := by
    unfold Names.afterBindings
    rw [StateT.run_bind,defs]
    rfl
  unfold Constants.finish finish
  rw [eq]

/-- Recover the evidence shape from the production table before erasing
declaration names. Only the primary domain has an unbranded atom. -/
def describe (s : St) (primary : String) : Nat → Check.Ty → Option Machine.Shape
  | 0, _ => none
  | _+1, .bool => some .bool
  | _+1, .int => some .int
  | _+1, .nat => some .nat
  | n+1, .option t => .sum .bool <$> describe s primary n t
  | n+1, .map k v => do return .map (← describe s primary n k) (← describe s primary n v)
  | n+1, .seq t => Machine.Shape.seq <$> describe s primary n t
  | n+1, .set t => Machine.Shape.set <$> describe s primary n t
  | n+1, .tuple ts => do
    let repr ← Machine.pack .pair (← ts.mapM (describe s primary n))
    if ts.length == 3 then return .named "#triple" repr
    guard (ts.length == 2)
    return repr
  | n+1, .def_ i => do
    let d ← s.types[i]?
    let columns := fun (fs : List Check.Field) =>
      (fs.map Check.Field.ty).mapM (describe s primary n)
    match d.kind with
    | .atoms _ => return if d.name == primary then .atom else .named d.name .atom
    | .struct fs => return .named d.name (← Machine.pack .pair (← columns fs))
    | .variant cs =>
      let args ← cs.mapM fun c => do
        if c.fields.isEmpty then return Machine.Shape.bool
        Machine.pack .pair (← columns c.fields)
      return .named d.name (← Machine.pack .sum args)
    | .abstract => none
  | _, _ => none

def sourceNames (f : SourceFile) (owner : String) : List (List String) :=
  f.ast.items.filterMap fun
    | .struct r => if r.name.text == owner then some (r.fields.map (·.name.text)) else none
    | _ => none

def before (g : Graph) (f : SourceFile) (m : ModelItem) (us : Array SrcUnit)
    (b : Names.Book) (rs : List Constants.Row) := Constants.view (b.view (start g f m us)) rs

variable {g : Graph} {name : String} {w : Witness g name} {f : SourceFile}
  {m : ModelItem} {us : Array SrcUnit} {b : Names.Book} {rs : List Constants.Row}

def primary (w : Witness g name) := (w.header.domains.map (·.name.text)).headD ""

structure Defined (w : Witness g name) (f : SourceFile) (m : ModelItem)
    (us : Array SrcUnit) (b : Names.Book) (rs : List Constants.Row)
    (s : St) (i : Nat) (fs : List Check.Field) : Prop where
  bindings : Constants.Bound w f m us b rs
  success : defineTypes.run (before g f m us b rs) = .ok ((),s)
  frame : Changes (before g f m us b rs) s
  checker : checkModelInfo g name true false = finish s
  scope : Family.Decl.Scope (ids b) s
  owner : s.names.get? w.owner = some (.def_ i)
  origin : s.typeUnits[i]? = some 0
  record : s.types[i]? = some ⟨w.owner,.struct fs⟩
  order : sourceNames f w.owner = [fs.map Check.Field.name]
  nominal : describe s (primary w) 32 (.def_ i) = some (.named w.owner w.state)
  layout : lay s layDepth (.def_ i) = some w.state.core

theorem define (bound : Constants.Bound w f m us b rs)
    (table : b.entries = entries (ids b)) (single : us.size = 1)
    (root : us[0]!.pre = "") {es : List (St → St)}
    (parsed : us[0]!.file.items.mapM (Definitions.edit (ids b)) = some es)
    {i fs} (idx : (ids b).lookup w.owner = some i) (unit : b.origins[i]? = some 0)
    (order : sourceNames f w.owner = [List.map Check.Field.name fs]) :
    let s := applyEdits (before g f m us b rs) es
    s.types[i]? = some ⟨w.owner,.struct fs⟩ →
    describe s (primary w) 32 (.def_ i) = some (.named w.owner w.state) →
    lay s layDepth (.def_ i) = some w.state.core →
    Defined w f m us b rs s i fs := by
  intro s record nominal layout
  have scope : Family.Decl.Scope (ids b) (before g f m us b rs) := by
    refine ⟨⟨rfl,root,rfl,rfl,rfl⟩,?_⟩
    intro x
    exact (bound.types.lookup x).trans ((congrArg (fun t => t.lookup x) table).trans (find _ x))
  obtain ⟨ok,frame⟩ := Definitions.define_types scope single parsed
  have last := frame.scope scope
  refine ⟨bound,ok,frame,bound.checker.trans (continueAt ok),last,?_,?_,record,order,nominal,layout⟩
  · rw [last.names,idx]; rfl
  · change s.typeUnits[i]? = _
    have eq : s.typeUnits = b.origins := congrArg St.typeUnits frame
    rw [eq,unit]

run_cmd Induction.audit ``define
end Fields
end F0029.Instance
