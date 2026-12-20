import InstanceRangeMapTr
import InstanceRangeInit

namespace F0029.Instance.Case
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

def initField (i : Nat) : Option (Ident × SExpr) := do
  let .mk [] (.mk (.struct _ [] given none) _) _ := initHead.2.body | none
  let (x,some e) ← given[i]? | none
  return (x,e)

def mapping := (initField 0).get (by kernel_rfl)
def scalarExpr := (initField 1).get (by kernel_rfl)
def indexName :=
  (match mapping.2 with
  | .mk (.mapOf _ _ [.mk (.mk (.path ⟨[x],_⟩) _) _ _]) _ => some x.text
  | _ => none).get (by kernel_rfl)

def startCtx (s : Check.St) := initCx s (key witness.header.init) initHead.2.name.text
def mapType := TypedTLA.Ty.map .int .int
def mapTm : Tm .empty (fun _ => none) mapType :=
  Tm.mapOf (initHead.2.name.text ++ "." ++ indexName) (Ranges.interval 0 2 true) (Tm.intLit 1)

def routedNotes (l : Log) :=
  (witness.header.init :: witness.header.next :: witness.header.invs).foldl refer (notes l)

def initPositions := initialSpans.get (by kernel_rfl)
def initRoot := match initHead.2.body with | .mk _ e _ => e.sp

/-- Only the sites read while translating this initializer are fixed.
The rest of the log may already contain later method recordings. -/
structure InitReads (a : Notes) : Prop where
  patternAt : a.pat (slot initPositions.1) = some keyType.target.type
  valueAt : a.ty (slot initPositions.2.1) = some .int
  mapAt : a.ty (slot initPositions.2.2) = some (.map keyType.target.type .int)
  scalarAt : a.ty (slot scalarExpr.2.sp) = some .int
  rootAt : a.ty (slot initRoot) = some (.def_ ownerId)

theorem readInit (l : Log) :
    Recorded (startCtx (completed l)) atEntry (routedNotes l) := by
  have plain : Ordinary atEntry := ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,
    by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  refine ⟨rfl,plain.lower l witness.header.init witness.header.next witness.header.invs ownerId,
    ?_,⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
      by kernel_rfl⟩⟩
  change entriesAt (witness.header.invs.foldl recordRef
    (Family.Decl.after ownerId (putLog atEntry l) witness.header.init witness.header.next)) = _
  rw [write_refs]
  change witness.header.invs.foldl refer (entriesAt
    (actions (putLog atEntry l) witness.header.init witness.header.next)) = _
  rw [actions,write_ref,write_ref]
  rfl

theorem initReads {l : Log} (seen : notes l = initNotes) : InitReads (routedNotes l) := by
  rw [routedNotes,seen]
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem mapTr {l : Log} (reads : InitReads (routedNotes l)) (keep : Keeps l) :
    Family.Decl.Term (startCtx (completed l)) 994 mapping.2 mapTm := by
  have r := readInit l
  have ext : Recorded ((startCtx (completed l)).bind indexName) atEntry (routedNotes l) :=
    ⟨r.unit,r.plain,r.book,r.tables⟩
  have pat := reads.patternAt
  rw [show keyType.target.type = .range "0" "1" by kernel_rfl] at pat
  unfold mapTm
  refine Ranges.mapTerm (c := .map keyType.target.type .int)
    r reads.mapAt (by kernel_rfl) pat (rangeDomains keep).1 (by kernel_rfl) ?_
  refine Term.expect rfl ?_
  exact Ranges.intTerm ext reads.valueAt

theorem checkedMap :
    ∃ l, Visits nominal ownerId atEntry [initHead] (capture atEntry) l ∧
      Family.Decl.Term (startCtx (completed l)) 994 mapping.2 mapTm := by
  obtain ⟨l,v,seen,keep,_⟩ := initChecked
  exact ⟨l,v,mapTr (initReads seen) keep⟩

#print axioms readInit
#print axioms checkedMap
run_cmd Induction.audit ``readInit
run_cmd Induction.audit ``initReads
run_cmd Induction.audit ``mapTr
run_cmd Induction.audit ``checkedMap
end F0029.Instance.Case
