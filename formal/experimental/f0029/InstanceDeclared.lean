import InstanceAllocate
import InstanceSelection

namespace F0029.Instance
open _root_.Surface _root_.Surface.Check
set_option maxHeartbeats 1600000

def Witness.owner {g name} : Witness g name → String
  | .ordinary x => x.source.plan.owner
  | .constrained x => x.source.base.plan.owner

namespace Names

/-- The remaining passes can still reject an input. -/
def afterDefinitions : Check.M ModelInfo := do
  declareCallables
  declareDerived
  declareSpecs
  let errors := (← defineConsts) ++ (← defineCallables)
  if let some d ← firstError errors then throw d
  let info ← inUnit 0 (lowerModel false)
  if let some d ← firstError (← drainPending) then throw d
  markRecursion
  return info

def afterBindings : Check.M ModelInfo := do
  defineTypes
  afterDefinitions

def rest : Check.M ModelInfo := do
  declareConsts false
  checkGivens
  afterBindings

def finish (s : St) : Except Diag (ModelInfo × St) := do
  let (info,st) ← rest.run s
  return (info,{st with effects := []})

theorem continueAt {s t : St} (h : declareTypes.run s = .ok ((),t)) :
    Family.finish s = finish t := by
  have eq : (Check.run false).run s = rest.run t := by
    change (declareTypes >>= fun _ => rest).run s = _
    rw [StateT.run_bind,h]
    rfl
  unfold Family.finish finish
  rw [eq]

def Book.index (b : Book) (x : String) : Option Nat :=
  match b.entries.lookup x with
  | some (.def_ id) => some id
  | _ => none

theorem Book.hit {b : Book} {x i} (ok : b.Exact) (h : b.index x = some i) :
    b.names.get? x = some (.def_ i) := by
  rw [ok x]
  unfold Book.index at h
  split at h <;> try contradiction
  cases h
  assumption

def RootType (s : St) (x : String) (k : DefKind) : Prop :=
  ∃ i, s.names.get? x = some (.def_ i) ∧ s.types[i]? = some ⟨x,k⟩ ∧ s.typeUnits[i]? = some 0

def hasAtoms (b : Book) (d : Frame.Domain) : Prop :=
  ∃ i, b.index d.name.text = some i ∧
    b.types[i]? = some ⟨d.name.text,.atoms (d.labels.map Ident.text)⟩ ∧ b.origins[i]? = some 0

variable {g : Graph} {name : String} {w : Witness g name}
  {f : SourceFile} {m : ModelItem} {us : Array SrcUnit}

structure Declared (w : Witness g name) (f : SourceFile) (m : ModelItem)
    (us : Array SrcUnit) (book : Book) : Prop where
  selection : Agreement w f m us
  success : declareTypes.run (start g f m us) = .ok ((),book.view (start g f m us))
  lookup : book.Exact
  checker : checkModelInfo g name true false = finish (book.view (start g f m us))
  reads : Reads (book.view (start g f m us)) w.header w.filters
  owner : RootType (book.view (start g f m us)) w.owner (.struct [])
  domains : ∀ d ∈ w.header.domains, RootType (book.view (start g f m us)) d.name.text
    (.atoms (d.labels.map Ident.text))

theorem declared (agree : Agreement w f m us) {b : Book}
    (built : build (start g f m us) {} = some b)
    (owner : ∃ i, b.index w.owner = some i ∧ b.types[i]? = some ⟨w.owner,.struct []⟩ ∧
      b.origins[i]? = some 0)
    (domains : ∀ d ∈ w.header.domains, hasAtoms b d) : Declared w f m us b := by
  obtain ⟨ok,hit⟩ := declare (by intro x; simp) built
  obtain ⟨i,found,shape,root⟩ := owner
  refine ⟨agree,ok,hit,agree.checker.trans (continueAt ok),agree.reads _ rfl,
    ⟨i,Book.hit hit found,shape,root⟩,?_⟩
  intro d mem
  obtain ⟨j,h,e,u⟩ := domains d mem
  exact ⟨j,Book.hit hit h,e,u⟩

theorem Declared.rejectOrigin {b : Book} (a : Declared w f m us b)
    {key te u v} (aliasHit : b.entries.lookup key = some (.alias te u)) (changed : u ≠ v) :
    (b.view (start g f m us)).names.get? key ≠ some (.alias te v) := by
  change b.names.get? key ≠ _
  rw [a.lookup key,aliasHit]
  simp [changed]

run_cmd Induction.audit ``declared
run_cmd Induction.audit ``Declared.rejectOrigin
end Names
end F0029.Instance
