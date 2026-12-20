import SpecializationGeneralGround

/-! Resolve written type arguments in the calling unit, before consulting
monoTypes. A repeat may visit new spans or a different source unit. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

variable {s t : St} {c : Catalog} {q : Call}

/-- Argument processing may affect the ordinary expression log, ordinary
span types and the two shared bound tables. Everything else is framed. -/
def refresh (s t : St) : St :=
  {s with typed := t.typed,tyAt := t.tyAt,boundNames := t.boundNames,boundExprs := t.boundExprs}

def Call.reads (q : Call) (s : St) : Prop :=
  ∀ lo sp hi, q.extra = some (.interval lo sp hi) →
    BoundRead s (lower lo sp) ∧ BoundRead s hi

/-- Exact first-write behavior of the shared tables. Only these two
projections of replay are used, independently of ordinary span writes. -/
def Call.replay (q : Call) (s : St) : St :=
  match q.extra with
  | some (.interval lo sp hi) => write (write {s with cur := q.caller} (lower lo sp)) hi
  | _ => s

def SameBounds (s t : St) : Prop :=
  s.boundNames = t.boundNames ∧ s.boundExprs = t.boundExprs

structure Extends (s t : St) (q : Call) : Prop where
  ordinary : Ordinary t
  tables : Tables t
  keep : ∀ b, BoundRead s b → BoundRead t b
  current : q.reads t
  raw : SameBounds t (q.replay s)

theorem resolve (v : q.Valid c) (hs : Ordinary s) (ht : Tables s)
    (hb : Builtins {s with cur := q.caller}) (d : Nat) :
    ∃ t, ((c.request q).args.mapM (tyAt (d+5))).run {s with cur := q.caller} =
      .ok ((c.spec q).args,{refresh s t with cur := q.caller}) ∧ Extends s (refresh s t) q := by
  have ha := hb.ground q.arg (d+3)
  have plain : Ordinary {s with cur := q.caller} :=
    ⟨hs.record,hs.plain,hs.synthetic,hs.literals⟩
  have idle (h : ∀ lo sp hi, q.extra ≠ some (.interval lo sp hi)) :
      Extends s (refresh s s) q := by
    refine ⟨hs,ht,fun _ e => e,fun lo sp hi e => absurd e (h lo sp hi),?_⟩
    unfold Call.replay
    split
    · exact absurd ‹_› (h _ _ _)
    · exact ⟨rfl,rfl⟩
  cases e : q.extra with
  | none =>
    refine ⟨s,?_,idle (by simp [e])⟩
    simp only [Catalog.request,e,Option.toList,List.map_nil,List.mapM_cons,Catalog.spec,
      Spec.args,Option.map]
    exact Chain.afterRun ha rfl
  | some x =>
    have good := v.2.2.2 x e
    cases x with
    | other a =>
      refine ⟨s,?_,idle (by simp [e])⟩
      simp only [Catalog.request,e,Option.toList,List.map_cons,List.map_nil,
        List.mapM_cons,Catalog.spec,Spec.args,Option.map]
      exact Chain.afterRun ha (Chain.afterRun (Chain.afterRun (hb.ground a (d+3)) rfl) rfl)
    | interval lo sp hi =>
      let l := lower lo sp
      let z := {s with cur := q.caller}
      let t := write (write z l) hi
      obtain ⟨⟨_,nl⟩,⟨fh,nh⟩⟩ := good
      have first := endpoint plain l (by simp [Endpoint.Fits,l,lower]) d
      have second := endpoint (plain.write l) hi fh d
      have range : (tyAt (d+5) (Extra.interval lo sp hi).raw).run z =
          .ok ((Extra.interval lo sp hi).type,t) := by
        rw [tyAt.eq_def]
        simp only [Extra.raw,Bool.not_not]
        exact Chain.afterRun first (Chain.afterRun second rfl)
      have hz : Tables z := ⟨ht.names,ht.entries⟩
      have done := (hz.write l nl).write hi nh
      have last := (plain.write l).write hi
      refine ⟨t,?_,⟨⟨hs.record,hs.plain,hs.synthetic,last.literals⟩,
        ⟨done.names,done.entries⟩,fun _ h => ((show BoundRead z _ from h).keep l).keep hi,?_,?_⟩⟩
      · simp only [Catalog.request,e,Option.toList,List.map_cons,List.map_nil,
          List.mapM_cons,Catalog.spec,Spec.args,Option.map]
        exact Chain.afterRun ha (Chain.afterRun (Chain.afterRun range rfl) rfl)
      · intro x y b eq
        rw [e] at eq
        cases eq
        exact ⟨(hz.current l nl).keep hi,(hz.write l nl).current hi nh⟩
      · rw [Call.replay,e]
        exact ⟨rfl,rfl⟩

end Independence.General
