import RustSearchKernel
import FamilyBehavior

/- Ordered, directly resolved requests in one production unit. The caller
   supplies the actual declarations and translations. The kernel always
   checks align against this packet, including both sorts of source span. -/
namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Family.Decl Pipeline.Surface
open Pipeline.Surface.Tr.Fragment (headerKey)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 800000

def byKey (hs : List Tr.Fragment.Header) (x : String) := hs.find? fun h => headerKey h == x

theorem lookupKey {ns i hs s t} (a : Tables ns i hs s t) (x : String) :
    t.fnDefs.get? x = (byKey hs x).map (fun h => (h.2,0)) ∧
    t.callables.get? x = (byKey hs x).map (fun h => Methods.callable ns i h.2) := by
  unfold byKey
  cases found : hs.find? (fun h => headerKey h == x) with
  | some h =>
    have name := List.find?_some found
    have eq : headerKey h = x := eq_of_beq name
    obtain ⟨c,d⟩ := a.installed h (List.mem_of_find?_eq_some found)
    rw [eq] at c d
    exact ⟨d,c⟩
  | none =>
    have miss : x ∉ hs.map headerKey := by
      intro mem
      obtain ⟨h,hm,rfl⟩ := List.mem_map.mp mem
      have nope := List.find?_eq_none.mp found h hm
      simp at nope
    exact ⟨(a.absent x miss).2,(a.absent x miss).1⟩

/-- A successful translator lookup alone would allow a fallback. Require
    the written path's resolution and the definition table as well. -/
theorem resolveLinked {s : St} {p : Frame.Ref} (hit : linked s p) :
    CertifiedRun.resolve s p.expr = Tr.refFn s p.expr := by
  obtain ⟨recorded,f,fn⟩ := hit
  unfold site at recorded
  simp only [CertifiedRun.resolve,Tr.refFn,Tr.pathKey,Tr.refPath,Frame.Ref.expr,Bind.bind,
    Except.bind,pure,Except.pure,recorded,fn]

theorem resolvedAfterClear {s : St} {p : Frame.Ref} {d : Tr.ResolvedFn}
    (hit : linked s p) (read : Tr.refFn s p.expr = .ok d) :
    Tr.refFn (clearEffects s) p.expr = .ok d ∧
    CertifiedRun.resolve (clearEffects s) p.expr = .ok d := by
  have same : Tr.refFn (clearEffects s) p.expr = Tr.refFn s p.expr := by
    simp only [Tr.refFn,Tr.pathKey,Tr.refPath,Frame.Ref.expr,Bind.bind,Except.bind,pure,
      Except.pure,clearEffects]
  have kept : linked (clearEffects s) p := hit
  exact ⟨same.trans read,(resolveLinked kept).trans (same.trans read)⟩

def claimAt (p : Frame.Ref) (i : Nat) (e : TypedTLA.Expr) : CertifiedRun.Claim :=
  ⟨key p,0,p.pathSpan.lo,p.pathSpan.hi,i,e⟩

def inventoryAt (rs : List Frame.Ref) (es : List TypedTLA.Expr) (i : Nat) :=
  ((rs.zipIdx i).zip es).map fun ((p,j),e) => claimAt p j e

/-- Consume one successful production predicate per reference. Both
    lists end together, even when a name occurs more than once. -/
theorem collect {s : St} {S : TypedTLA.Ty} {rs : List Frame.Ref} {ps}
    (pred : (rs.map Frame.Ref.expr).mapM (Tr.statePred s S) = .ok ps)
    (f : Tr.SExpr × Nat → Except String CertifiedRun.Claim)
    (item : ∀ p ∈ rs, ∀ j a, Tr.statePred s S p.expr = .ok a →
      f (p.expr,j) = .ok (claimAt p j a.e)) (i : Nat) :
    ((rs.map Frame.Ref.expr).zipIdx i).mapM f = .ok (inventoryAt rs (ps.map (·.e)) i) ∧
    ps.length = rs.length := by
  induction rs generalizing i ps with
  | nil =>
    simp only [List.map_nil,List.mapM_nil,pure,Except.pure] at pred
    cases Except.ok.inj pred
    exact ⟨rfl,rfl⟩
  | cons p rs ih =>
    rw [List.map_cons,List.mapM_cons] at pred
    cases one : Tr.statePred s S p.expr with
    | error err => rw [one] at pred; contradiction
    | ok a =>
      rw [one] at pred
      cases rest : (rs.map Frame.Ref.expr).mapM (Tr.statePred s S) with
      | error err => rw [rest] at pred; contradiction
      | ok tail =>
        rw [rest] at pred
        cases Except.ok.inj pred
        obtain ⟨hit,len⟩ := ih rest (fun r hm => item r (.tail _ hm)) (i+1)
        rw [List.map_cons,List.zipIdx_cons,List.mapM_cons,item p (.head _) i a one,hit]
        exact ⟨by simp only [inventoryAt,List.zipIdx_cons,List.map_cons,List.zip_cons_cons,
          Bind.bind,Except.bind,pure,Except.pure],congrArg Nat.succ len⟩

theorem claimsOf {s : St} {t : Tr.TFull} {S : TypedTLA.Ty} {rs : List Frame.Ref} {ps}
    (ty : t.model.S = S)
    (zero : CertifiedRun.generated s = .ok [])
    (written : CertifiedRun.refs s "invariants" = rs.map Frame.Ref.expr)
    (pred : (rs.map Frame.Ref.expr).mapM (Tr.statePred s S) = .ok ps)
    (resolved : ∀ p ∈ rs, ∃ f, CertifiedRun.resolve s p.expr = .ok (f,0,key p)) :
    CertifiedRun.claims s t = .ok (inventoryAt rs (ps.map (·.e)) 0) ∧
    ps.length = rs.length := by
  unfold CertifiedRun.claims
  rw [zero,written,ty]
  simp only [Bind.bind,Except.bind,List.length_nil,Nat.zero_add]
  refine collect pred _ ?_ 0
  intro p mem i a hit
  obtain ⟨_,found⟩ := resolved p mem
  simp only [found,hit,pure,Except.pure]
  rfl

def admitted := (_root_.Scope.admitted limits capture.1.graph capture.1.call).get
  (by decide +kernel)

def produced := (Machine.produce capture.1.graph capture.1.id.model).get
  (by decide +kernel)

/-- Check the untouched inputs and require each corruption to fail at
    its own gate. None of the controls reruns the recording checker. -/
def AlignmentCases (f : List Request → CertifiedRun.Sites → _root_.Scope.Binding → Except String Unit) :
    Prop :=
  let rs := capture.1.requests
  let sites := capture.1.sites
  f rs sites admitted = .ok () ∧
  f (rs.map fun q => {q with occurrence := q.occurrence + 1}) sites admitted =
    .error "declaration mismatch at request 0" ∧
  f rs {sites with actions := #[]} admitted = .error "behavior mismatch" ∧
  f rs {sites with fns := #[]} admitted = .error "declaration mismatch at request 0" ∧
  f rs sites {admitted with slots := admitted.slots.map fun _ => .generated} =
    .error "source occurrence or slot mismatch at request 0" ∧
  f (rs ++ rs) sites admitted = .error "incomplete translated inventory"

/-- Both witnesses are unique. No substitution of a different accepted
    invocation or a different produced core at receipt construction. -/
theorem inventoryOf {s : St} {t : Tr.TFull}
    (checkedHere : align capture.1 s t admitted produced = .ok ())
    (b c) (bound : _root_.Scope.Bound limits capture.1.graph capture.1.call b)
    (ok : Machine.produce capture.1.graph capture.1.id.model = some c) :
    align capture.1 s t b c = .ok () := by
  have hb : b = admitted := _root_.Scope.bound_unique bound (Option.some_get _).symm
  have hc : c = produced := Option.some.inj (ok.symm.trans (Option.some_get _).symm)
  subst b c
  exact checkedHere

#print axioms claimsOf
#print axioms inventoryOf
run_cmd Induction.audit ``claimsOf
run_cmd Induction.audit ``inventoryOf
end F0029.RustSearch.Kernel
