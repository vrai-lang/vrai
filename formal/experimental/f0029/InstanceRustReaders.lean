import InstanceRustGraph
import InstanceDerivation

/- Use the same successful recording state for the production translator,
   the ordered request reader and the Rust packet's declaration sites. -/
namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Family.Decl Pipeline.Surface
open Instance.Run (header methods idx initDecl annotations)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 500000

structure TranslationInputs (s : St) : Prop where
  behavior : Tr.behaviorOf s =
    .ok (selectedBehavior header.init header.next initDecl Instance.Run.next)
  state : Tr.stateOf s = .ok (.def_ idx,Instance.Run.checked.source.plan.state.core)
  book : entriesAt s = annotations
  ordinary : Ordinary s

/-- The earlier recorded derivation uses an independently quoted graph.
    Relate the two states by input identity and checker determinism. -/
theorem translationInputs {s : St} (pass : Residual true s) : TranslationInputs s := by
  obtain ⟨u,ok,b,l,a,o⟩ := Instance.Run.annotated
  have prod := pass.accepts
  have same : checkModel Instance.Run.subject.1 Instance.Run.subject.2 true = .ok s := by
    rw [sameInput]
    exact prod
  unfold checkModel at same
  rw [ok] at same
  have eq : u = s := Except.ok.inj same
  subst s
  exact ⟨b,l,a,o⟩

theorem TranslationInputs.lookups {s : St} (inputs : TranslationInputs s) (cx : Tr.Cx)
    (same : cx.st = s) (p : Span) :
    cx.tyAtRec 0 p = annotations.ty (slot p) ∧
    cx.resAtRec 0 p = annotations.res (slot p) ∧
    cx.patTyRec 0 p = annotations.pat (slot p) ∧ cx.wantAtRec 0 p = none := by
  subst s
  exact ordinary_reads (cx := cx) inputs.ordinary inputs.book p

/-- A successful translator lookup alone would allow a fallback. Require
    the written path's resolution and the definition table as well. -/
theorem resolveLinked {s : St} {p : Frame.Ref} (hit : linked s p) :
    CertifiedRun.resolve s p.expr = Tr.refFn s p.expr := by
  obtain ⟨recorded,f,fn⟩ := hit
  unfold site at recorded
  simp only [CertifiedRun.resolve,Tr.refFn,Tr.pathKey,Tr.refPath,Frame.Ref.expr,Bind.bind,
    Except.bind,pure,Except.pure,recorded,fn]

def finalLog (v : Log) := output true (putLog Instance.Run.declared v)

private theorem modelAfterClear {s t : St} {v : Log} {hs h}
    (done : Resolved hs h (putLog s v) t) : (clearEffects t).model = s.model :=
  done.model

theorem readFinal (v : Log) : Family.Reads (finalLog v) Instance.Run.frame := by
  refine Family.readFrame (finalLog v) Instance.Run.frame ⟨header.carrier,header.labels,header.atomSpan⟩
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) ?_
  have eq : (finalLog v).model = Instance.Run.declared.model :=
    modelAfterClear (resolves v)
  exact (congrArg ResolvedModel.entries (eq.trans Instance.Run.tables.model)).trans (by kernel_rfl)

theorem resolvedAfterClear {s : St} {p : Frame.Ref} {d : Tr.ResolvedFn}
    (hit : linked s p) (read : Tr.refFn s p.expr = .ok d) :
    Tr.refFn (clearEffects s) p.expr = .ok d ∧
    CertifiedRun.resolve (clearEffects s) p.expr = .ok d := by
  have same : Tr.refFn (clearEffects s) p.expr = Tr.refFn s p.expr := by
    simp only [Tr.refFn,Tr.pathKey,Tr.refPath,Frame.Ref.expr,Bind.bind,Except.bind,pure,
      Except.pure,clearEffects]
  have kept : linked (clearEffects s) p := hit
  exact ⟨same.trans read,(resolveLinked kept).trans (same.trans read)⟩

theorem resolution (v : Log) {p : Frame.Ref} (mem : p ∈ refs header) :
    ∃ m, source methods p = some m ∧
      Tr.refFn (finalLog v) p.expr = .ok (m.2,0,key p) ∧
      CertifiedRun.resolve (finalLog v) p.expr = .ok (m.2,0,key p) := by
  obtain ⟨link,m,src,fn⟩ := (resolves v).reference p mem
  exact ⟨m,src,resolvedAfterClear link fn⟩

#print axioms translationInputs
#print axioms resolution
run_cmd Induction.audit ``TranslationInputs.lookups
run_cmd Induction.audit ``readFinal
run_cmd Induction.audit ``resolution

/-- Compare by position, including repeated names. The declaration span
    comes from the resolved definition, never from the use site. -/
def requestAt (file : SourceFile) (i : Nat) (d : Tr.ResolvedFn) : Request :=
  ⟨d.2.2,i,i,file.path,(CertifiedRun.site d).lo,(CertifiedRun.site d).hi⟩

def declarationsMatch (rs : List Request) (file : SourceFile)
    (hs : List Tr.Fragment.Header) (ps : List Frame.Ref) : Bool :=
  rs.length == ps.length && ps.zipIdx.all fun (p,i) =>
    match source hs p with
    | none => false
    | some m => decide (rs[i]? = some (requestAt file i (m.2,0,key p)))

theorem packetSites :
    declarationsMatch capture.1.requests Instance.Run.file methods header.invs = true := by
  kernel_rfl

theorem requestRead (v : Log) {p : Frame.Ref} {i : Nat} (pos : header.invs[i]? = some p) :
    (CertifiedRun.refs (finalLog v) "invariants")[i]? = some p.expr ∧
    ∃ d, CertifiedRun.resolve (finalLog v) p.expr = .ok d ∧ d.2.2 = key p ∧
      capture.1.graph.files[(CertifiedRun.site d).file]? = some Instance.Run.file ∧
      capture.1.requests[i]? = some (requestAt Instance.Run.file i d) := by
  have same : Instance.Run.frame.invs = header.invs := by kernel_rfl
  have ref := ((readFinal v).occurrence i).1
  rw [same,pos] at ref
  have mem : p ∈ refs header :=
    .tail _ (.tail _ (List.mem_of_getElem? pos))
  obtain ⟨m,src,_,ok⟩ := resolution v mem
  refine ⟨ref,_,ok,rfl,by kernel_rfl,?_⟩
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp packetSites).2
    (p,i) (List.mk_mem_zipIdx_iff_getElem?.mpr pos)
  simp only [src,decide_eq_true_eq] at test
  exact test

theorem rejectMoved :
    declarationsMatch (capture.1.requests.map fun q => {q with occurrence := q.occurrence + 1})
      Instance.Run.file methods header.invs = false := by
  kernel_rfl

theorem readyForTranslation : ∃ v,
    Residual true (finalLog v) ∧
    Front.run capture.1.graph capture.1.id.model = .ok (finalLog v) ∧
    TranslationInputs (finalLog v) ∧ Family.Reads (finalLog v) Instance.Run.frame := by
  obtain ⟨v,_,_,pass⟩ := recordingResidual
  refine ⟨v,pass,?_,translationInputs pass,readFinal v⟩
  unfold Front.run
  rw [pass.accepts]
  rfl

#print axioms requestRead
#print axioms readyForTranslation
run_cmd Induction.audit ``requestRead
run_cmd Induction.audit ``rejectMoved
run_cmd Induction.audit ``readyForTranslation


end F0029.RustSearch.Kernel
