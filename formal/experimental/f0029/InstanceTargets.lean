import InstanceCallTables

/- Connect every requested occurrence to the declaration and signature in
the production state at entry to defineConsts. There is no assumption
about later checking of the bodies or success of the complete model. -/
namespace F0029.Instance.Calls
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Schema Header headers headerKey RecordScope)
open Family.Decl (key)
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {g : Graph} {name : String}

def schema (w : Witness g name) : Schema := ⟨w.owner,[],[]⟩

abbrev Request := String × Check.Callable

def targets (w : Witness g name) (id : Nat) : List Request :=
  [(key w.header.init,.action [] (.def_ id)),(key w.header.next,.action [.def_ id] (.def_ id))] ++
  w.header.assumptions.refs.map (fun p => (p.id.text,.fn [] .bool)) ++
  (w.header.invs ++ refs w.filters).map (fun p => (key p,.fn [.def_ id] .bool))

def Linked (hs : List Header) (st : St) (req : Request) : Prop :=
  st.callables.get? req.1 = some req.2 ∧
    ∃ h ∈ hs, headerKey h = req.1 ∧ locate hs req.1 = some h ∧ st.fnDefs.get? req.1 = some (h.2,0)

theorem link {s ns id hs st qs} (got : Exact s ns id hs st)
    (ok : List.map (fun r : Request => (locate hs r.1).bind (read s ns id)) qs =
      qs.map (fun r => some r.2)) : ∀ q ∈ qs, Linked hs st q := by
  intro q hq
  have eq : (locate hs q.1).bind (read s ns id) = some q.2 :=
    List.map_inj_left.mp ok q hq
  obtain ⟨a,b⟩ := got q.1
  refine ⟨a.trans eq,?_⟩
  obtain ⟨h,found,_⟩ := Option.bind_eq_some_iff.mp eq
  have seen : hs.find? (fun h => headerKey h == q.1) = some h := found
  have foundKey := List.find?_some seen
  exact ⟨h,List.mem_of_find?_eq_some seen,eq_of_beq foundKey,found,by rw [b,found]; rfl⟩

structure Assigned (w : Witness g name) (f : SourceFile) (m : ModelItem)
    (us : Array SrcUnit) (b : Names.Book) (rs : List Constants.Row)
    (st : St) (id : Nat) (fs : List Check.Field) (last : St) : Prop where
  defined : Fields.Defined w f m us b rs st id fs
  built : Built (schema w) (Fields.ids b) id us[0]!.file.items st last
  checker : checkModelInfo g name true false = finish last
  reads : Reads last w.header w.filters
  linked : ∀ q ∈ targets w id, Linked (us[0]!.file.items.flatMap headers) last q

variable {w : Witness g name} {f : SourceFile} {m : ModelItem}
  {us : Array SrcUnit} {b : Names.Book} {rs : List Constants.Row}
  {st last : St} {id : Nat} {fs : List Check.Field}

theorem assign (d : Fields.Defined w f m us b rs st id fs) (one : us.size = 1)
    (other : w.owner ∉ builtinTypes) (items : us[0]!.file.items.all (simple (schema w)) = true)
    (unique : ((us[0]!.file.items.flatMap headers).map headerKey).Nodup)
    (valid : (us[0]!.file.items.flatMap headers).all
      (fun h => (read (schema w) (Fields.ids b) id h).isSome) = true)
    (specsOK : ((specs us[0]!.file.items).map specKey).Nodup)
    (ok : (targets w id).map (fun r => (locate (us[0]!.file.items.flatMap headers) r.1).bind
      (read (schema w) (Fields.ids b) id)) = (targets w id).map (fun r => some r.2)) :
    Assigned w f m us b rs st id fs (result (schema w) (Fields.ids b) id us[0]!.file.items st) := by
  have units : st.units = us := congrArg St.units d.frame
  have r : RecordScope (schema w) id st :=
    ⟨d.scope.toPlainScope,other,d.owner,fs,d.record⟩
  have made := build r (Columns.visible d.scope) (by rw [units,one]) (by rw [d.frame]; rfl)
    (by rw [d.frame]; rfl) (by rw [d.frame]; rfl) (by rw [units,items])
    (by rw [units]; exact unique) (by rw [units,valid]) (by rw [units]; exact specsOK)
  rw [units] at made
  refine ⟨d,made,d.checker.trans (continueAt made.run),?_,link made.exact ok⟩
  apply d.bindings.types.selection.reads
  rw [made.frame,d.frame]
  rfl

def atBodies (s : St) : Except Diag (ModelInfo × St) := do
  let (info,t) ← Family.Decl.bodies.run s
  return (info,{t with effects := []})

theorem Assigned.bodyEntry (a : Assigned w f m us b rs st id fs last) (empty : rs = []) :
    checkModelInfo g name true false = atBodies last := by
  have no : last.constOrder = [] := by
    rw [a.built.frame,a.defined.frame]
    change rs.map Prod.fst = []
    rw [empty]; rfl
  have done : defineConsts.run last = .ok ([],last) := by
    unfold defineConsts
    rw [StateT.run_bind,StateT.run_get,pure_bind]
    dsimp only
    rw [no]
    rfl
  have eq : remaining.run last = Family.Decl.bodies.run last := by
    unfold remaining
    rw [StateT.run_bind,done]
    rfl
  rw [a.checker,finish,atBodies,eq]

run_cmd Induction.audit ``assign
run_cmd Induction.audit ``Assigned.bodyEntry
end F0029.Instance.Calls
