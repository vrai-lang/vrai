import SpecializationProfile

/-! SI-05. A sufficient local condition for the lowering part of a
certificate. Interleave declaration and body writes in arbitrary order.
Only the subsequence owned by the requested key matters, even at
identical source spans. -/
namespace Independence
open Surface

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
-- A shared simplification set handles the distinct table projections.
set_option linter.unusedSimpArgs false

/-- The part of a checker state owned by one function key. The caller
also needs a clean ordinary conversion table at the body sites. -/
structure Same (k : String) (s t : Check.St) : Prop where
  defn : s.fnDefs.get? k = t.fnDefs.get? k
  sig : s.callables.get? k = t.callables.get? k
  types : ∀ u l h, s.monoTy.get? (k,u,l,h) = t.monoTy.get? (k,u,l,h)
  paths : ∀ u l h, s.monoRes.get? (k,u,l,h) = t.monoRes.get? (k,u,l,h)
  wants : ∀ u l h, s.monoWant.get? (k,u,l,h) = t.monoWant.get? (k,u,l,h)
  ordinary : s.wantAt = t.wantAt

variable {s t r : Check.St} {k j : String}

theorem Same.refl (k s) : Same k s s :=
  ⟨rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl⟩

theorem Same.trans (a : Same k s t) (b : Same k t r) : Same k s r :=
  ⟨a.defn.trans b.defn,a.sig.trans b.sig,fun u l h => (a.types u l h).trans (b.types u l h),
   fun u l h => (a.paths u l h).trans (b.paths u l h),
   fun u l h => (a.wants u l h).trans (b.wants u l h),a.ordinary.trans b.ordinary⟩

theorem Same.symm (a : Same k s t) : Same k t s :=
  ⟨a.defn.symm,a.sig.symm,fun u l h => (a.types u l h).symm,
   fun u l h => (a.paths u l h).symm,fun u l h => (a.wants u l h).symm,a.ordinary.symm⟩

theorem Same.sites (eq : Same k s t) (u f) (d : Sites e) :
    d.recorded (context s k u f) ↔ d.recorded (context t k u f) := by
  induction d <;> simp_all only [Sites.recorded,typed,Independence.wants,context,eq.types,eq.paths,
    eq.wants,eq.ordinary]

theorem Same.present {p : Profile} (eq : Same p.key s t) (a : p.Present s) : p.Present t :=
  ⟨eq.defn.symm.trans a.source,eq.sig.symm.trans a.signature,(eq.sites _ _ _).mp a.writes⟩

/-- Projection of the concrete writes of declareMonoAt, exprInnerAt,
ifExprAt, noteRes and expectedV. No literal retyping in the selector
fragment. The type write calls the production suffix recorder itself. -/
inductive Write where
  | declare (u : Nat) (f : FnItem) (ps : List Check.Ty) (ret : Check.Ty)
  | stamp (u : Nat) (sp : Span) (ty : Check.Ty)
  | resolve (u : Nat) (sp : Span) (name : String)
  | narrow (u : Nat) (sp : Span) (dst : Check.Ty)

def Write.apply (s : Check.St) (j : String) : Write → Check.St
  | .declare u f ps ret =>
    {s with fnDefs := s.fnDefs.insert j (f,u), callables := s.callables.insert j (.fn ps ret)}
  | .stamp u sp ty =>
    let active := {s with cur := u, within := some j, inMono := true}
    let saved := active.recordSuffix sp ty
    {s with monoTy := saved.monoTy, monoClash := saved.monoClash}
  | .resolve u sp name =>
    {s with monoRes := s.monoRes.insertIfNew (j,u,sp.lo,sp.hi) (.local_ name)}
  | .narrow u sp dst =>
    {s with monoWant := s.monoWant.insertIfNew (j,u,sp.lo,sp.hi) dst}

theorem lookupNew {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Std.HashMap α β) (i v a) :
    (m.insertIfNew i v).get? a = if i == a then (m.get? a).orElse (fun _ => some v)
      else m.get? a := by
  by_cases eq : i = a
  · subst i
    simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,
      beq_self_eq_true,true_and,↓reduceIte,Std.HashMap.mem_iff_isSome_getElem?]
    cases m[a]? <;> rfl
  · simp [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,eq]

private theorem stampRead (s : Check.St) (j : String) (u : Nat) (sp : Span) (ty : Check.Ty)
    (q : String × Nat × Nat × Nat) :
    (Write.apply s j (.stamp u sp ty)).monoTy.get? q =
      if (j,u,sp.lo,sp.hi) = q then (s.monoTy.get? q).orElse (fun _ => some ty)
      else s.monoTy.get? q := by
  simp only [Write.apply,Check.St.recordSuffix,Bool.true_or,↓reduceIte]
  split
  · rename_i miss
    simp only [Std.HashMap.get?_insert,beq_iff_eq]
    split
    · subst q; rw [miss]; rfl
    · rfl
  · rename_i old found
    split <;> split <;> first | rfl | subst q; rw [found]; rfl

theorem Write.foreign (w : Write) (ne : j ≠ k) (s : Check.St) :
    Same k (w.apply s j) s := by
  cases w with
  | stamp u sp ty =>
    have tyEq := stampRead s j u sp ty
    exact ⟨rfl,rfl,fun _ _ _ => by rw [tyEq]; simp [ne],fun _ _ _ => rfl,
      fun _ _ _ => rfl,rfl⟩
  | _ =>
    constructor <;> intros <;> simp only [Write.apply,Std.HashMap.get?_insert,lookupNew,beq_iff_eq,Prod.mk.injEq,ne,false_and,↓reduceIte]

theorem Write.own (w : Write) (eq : Same k s t) :
    Same k (w.apply s k) (w.apply t k) := by
  cases w with
  | stamp u sp ty =>
    exact ⟨eq.defn,eq.sig,fun _ _ _ => by rw [stampRead,stampRead,eq.types],
      eq.paths,eq.wants,eq.ordinary⟩
  | _ =>
    constructor <;> intros <;>
      simp only [Write.apply,Std.HashMap.get?_insert,lookupNew,beq_self_eq_true,↓reduceIte,eq.types,eq.paths,eq.wants,
        eq.ordinary,eq.defn,eq.sig]

abbrev History := List (String × Write)

def replay (s : Check.St) (events : History) : Check.St :=
  events.foldl (fun acc e => e.2.apply acc e.1) s

def owned (k : String) (events : History) := events.filter (fun e => e.1 == k)

/-- Projecting away any interleaving of other instances commutes with
recording, including a first-write conflict in an unrelated body. -/
theorem project (k : String) (events : History) (eq : Same k s t) :
    Same k (replay s events) (replay t (owned k events)) := by
  induction events generalizing s t with
  | nil => exact eq
  | cons e es ih =>
    obtain ⟨j,w⟩ := e
    by_cases h : j = k
    · subst j
      simp only [owned,List.filter_cons,beq_self_eq_true,↓reduceIte]
      exact ih (w.own eq)
    · simp only [owned,List.filter_cons,beq_iff_eq,h,↓reduceIte]
      exact ih ((w.foreign h s).trans eq)


/-- A per-key trace contract for the production passes. Allocation can
choose different owner IDs. Declaration and lowering may interleave
arbitrarily, as long as they implement their local writes. -/
structure RecordingProof {α : Type} (b : Batch α) (p : α → Profile)
    (writes : α → History) : Prop where
  cache : ∀ xs : List α, xs.Nodup → ∀ a ∈ xs, b.Cached xs a
  alone : ∀ a, (p a).Present (replay b.initial (writes a))
  trace : ∀ xs : List α, xs.Nodup → ∃ s events, b.check xs = .ok s ∧
    ∀ a ∈ xs, Same (p a).key s (replay b.initial events) ∧
      owned (p a).key events = writes a

theorem RecordingProof.certified {α : Type} {b : Batch α} {p : α → Profile} {writes}
    (proof : RecordingProof b p writes) :
    b.Certified (fun a => (p a).Present) := by
  refine ⟨proof.cache,?_⟩
  intro xs nd a mem
  obtain ⟨s,events,run,tracked⟩ := proof.trace xs nd
  obtain ⟨eq,subseq⟩ := tracked a mem
  have projected := project (p a).key events (.refl _ b.initial)
  rw [subseq] at projected
  exact ⟨s,run,(eq.trans projected).symm.present (proof.alone a)⟩

/-- No assumptions at all about the number, order or contents of the
other signatures and bodies. Repeated writes by a sibling are harmless. -/
theorem siblings {p : Profile} (a : p.Present s) (events : History)
    (foreign : ∀ e ∈ events, e.1 ≠ p.key) (fuel : Nat) :
    translate (replay s events) p.key fuel = translate s p.key fuel := by
  have h := project p.key events (.refl _ s)
  have empty : owned p.key events = [] := by
    simp only [owned,List.filter_eq_nil_iff,beq_iff_eq]
    exact foreign
  rw [empty] at h
  exact Profile.stable (h.symm.present a) a fuel

end Independence
