import InstanceRangeInitTr

namespace F0029.Instance.Case
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

def initialValue := Tm.pair mapTm (Tm.intLit 0)
theorem initialLayout : TypedTLA.Ty.pair mapType .int = shape := by kernel_rfl
def initialAction := Ta.ret (initialValue.cast initialLayout)
def initTarget := (initHead.2,0,key witness.header.init)

def valuesColumn := columns[0]'(of_decide_eq_true (by kernel_rfl))
def lastColumn := columns[1]'(of_decide_eq_true (by kernel_rfl))

theorem initColumns {l : Log} :
    columns.mapM (fun fd => (startCtx (completed l)).lay fd.ty) = .ok [mapType,.int] :=
  two_fields (j := valuesColumn.name) (k := lastColumn.name)
    (u := valuesColumn.ty) (v := lastColumn.ty) (readInit l)
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

theorem initTranslation {l : Log} (reads : InitReads (routedNotes l)) (keep : Keeps l) :
    stepActOf (completed l) shape initTarget (fun _ => none) false = .ok initialAction := by
  have r := readInit l
  unfold initialAction initialValue initTarget
  refine init_return initHead.2 initialLayout rfl ?_
  refine initial_pair (f := valuesColumn) (g := lastColumn) (i := mapping.1)
    (j := scalarExpr.1) (l := mapping.2) (b := scalarExpr.2)
    (fs := columns) (id := ownerId) (name := record.name.text)
    r reads.rootAt (by kernel_rfl) (by kernel_rfl) initColumns
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) ?_ ?_
  · exact destination r (by kernel_rfl) (by kernel_rfl) rfl (mapTr reads keep)
  · refine destination r (by kernel_rfl) (by kernel_rfl) rfl ?_
    exact Ranges.intTerm r reads.scalarAt

/-- The first body actually ran. The remaining bodies have not been
checked here. The translator uses the reference writes on that prefix. -/
theorem checkedInitialAction :
    ∃ l, Visits nominal ownerId atEntry [initHead] (capture atEntry) l ∧
      stepActOf (completed l) shape initTarget (fun _ => none) false = .ok initialAction ∧
      Finite.Run.quoted.init = initialAction.a := by
  obtain ⟨l,v,seen,keep,_⟩ := initChecked
  exact ⟨l,v,initTranslation (initReads seen) keep,by kernel_rfl⟩

#print axioms initTranslation
#print axioms checkedInitialAction
run_cmd Induction.audit ``initTranslation
run_cmd Induction.audit ``checkedInitialAction
end F0029.Instance.Case
