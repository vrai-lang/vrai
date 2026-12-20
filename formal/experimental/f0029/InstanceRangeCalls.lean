import InstanceRangeCase
import InstanceTargets

/- Continue declaration checking with the range alias in the production
table. All direct nominal reads must resolve, including those in return
types. The ID list itself is not a complete inventory of that table. -/
namespace F0029.Instance.Case
open _root_.Surface
open Pipeline.Surface.Tr.Fragment (headers RecordScope)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem cannotErase (ns : Family.Decl.Names) : ¬ Family.Decl.Scope ns populated := by
  intro erased
  have hit := erased.names keyType.name.text
  rw [show populated.names = book.names by kernel_rfl,types.lookup] at hit
  have alias : book.entries.lookup keyType.name.text = some (.alias keyType.target.expr 0) :=
    by kernel_rfl
  rw [alias] at hit
  cases e : ns.lookup keyType.name.text <;> simp [e] at hit

def nominal := Fields.ids book
def items := populated.units[0]!.file.items
def declared := Calls.result (Calls.schema witness) nominal ownerId items populated

theorem visible : Columns.Visible nominal populated := by
  refine ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩,?_⟩
  intro key i hit
  have covers : nominal.map (fun k => book.index k.1) = nominal.map (fun k => some k.2) :=
    by kernel_rfl
  have mem : (key,i) ∈ nominal := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    simp [eq]
  rw [show populated.names = book.names by kernel_rfl]
  exact Names.Book.hit types.lookup (List.map_inj_left.mp covers (key,i) mem)

theorem callables :
    Calls.Built (Calls.schema witness) nominal ownerId items populated declared := by
  have recordScope : RecordScope (Calls.schema witness) ownerId populated := by
    refine ⟨visible.toPlainScope,of_decide_eq_true (by kernel_rfl),?_,columns,by kernel_rfl⟩
    exact visible.names _ _ (by kernel_rfl)
  exact Calls.build recordScope visible (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by kernel_rfl) (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)
    (of_decide_eq_true (by kernel_rfl))

theorem requested :
    Check.checkModelInfo subject.1 subject.2 true false = Calls.finish declared ∧
    Reads declared witness.header witness.filters ∧
    (∀ q ∈ Calls.targets witness ownerId, Calls.Linked (items.flatMap headers) declared q) ∧
    declared.aliasTys.get? keyType.name.text = some keyType.target.type := by
  refine ⟨bindings.checker.trans ((Fields.continueAt rangeDefinitions).trans
    (Calls.continueAt callables.run)),selection.reads declared (by kernel_rfl),
    Calls.link callables.exact (by kernel_rfl),?_⟩
  rw [callables.frame]
  exact Ranges.aliasCached (i := ownerId) (fs := columns)

#print axioms cannotErase
run_cmd Induction.audit ``cannotErase
#print axioms requested
run_cmd Induction.audit ``requested
end F0029.Instance.Case
