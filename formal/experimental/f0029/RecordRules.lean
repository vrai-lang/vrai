import ParametricLogic
import InductionProgress

/- A total symbolic table paired with an arbitrary product of other columns.
The representation carries a separately proved domain predicate. Reads
still reflects exactly the supplied checks, including on malformed rows. -/
namespace F0029.Induction.Parametric.Record
open Machine TypedTLA Pipeline Pipeline.SymEval

theorem decided (p : Prop) [Decidable p] :
    Reflect (.ok (.bool (decide p))) p := ⟨_,rfl,by simp⟩

def Checks (rs : List EvalRes) (p : Prop) := rs.all isTrue = true ↔ p

theorem nilChecks : Checks [] True := by simp [Checks]

theorem consChecks {r rs p q} (a : Reflect r p) (b : Checks rs q) :
    Checks (r :: rs) (p ∧ q) := by
  obtain ⟨v,rfl,h⟩ := a
  unfold Checks at b ⊢
  rw [List.all_cons, Bool.and_eq_true, isTrue_iff, test_true, h, b]

-- Sufficient conditions for progress. A single chosen actor suffices here,
-- while AllResults still checks every actor and every alternative.
def Offers (r : Outcomes) (p : Prop) := p → can r

namespace Offers
theorem give (v : Val) : Offers ([v],false) True := fun _ => canReturn v

theorem either {a b p q} (l : Offers a p) (r : Offers b q) :
    Offers (together a b) (p ∨ q) :=
  fun h => (canEither a b).mpr (h.imp l r)

theorem guard {r a p q} (test : Reflect r p) (rest : Offers a q) :
    Offers (reqR r a) (p ∧ q) := by
  obtain ⟨v,rfl,h⟩ := test
  exact fun hp => (canGuard v a).mpr ⟨h.mpr hp.1,rest hp.2⟩

theorem pick {n : Nat} (i : Fin n) {g : Val → Outcomes} {p : Prop}
    (h : Offers (g (key i)) p) : Offers (collect g (sortVals (atoms n))) p :=
  fun hp => (canCollect _).mpr ⟨_,mem_sortVals.mpr (atoms_mem.mpr ⟨i,rfl⟩),h hp⟩

/-- Delay the witness choice until the progress proof has the current
    state and guards. Fault freedom still quantifies over every actor. -/
theorem actor {n : Nat} {g : Val → Outcomes} {p : Fin n → Prop}
    (h : ∀ i, Offers (g (key i)) (p i)) :
    Offers (collect g (sortVals (atoms n))) (∃ i, p i) := by
  rintro ⟨i,enabled⟩
  exact pick i (h i) enabled

run_cmd audit ``actor
end Offers

variable {X : Type} {n : Nat} {c : Checked g name}
  {encode : X → Val} {valid inv : (Fin n → Val) → X → Prop}
  {m : Entries} {f : Fin n → Val} {x : X}

def state (encode : X → Val) (m : Entries) (x : X) := Val.pair (.map m) (encode x)

def rep (n : Nat) (encode : X → Val) (valid : (Fin n → Val) → X → Prop) (v : Val) : Prop :=
  ∃ (m : Entries) (f : Fin n → Val) (x : X), v = state encode m x ∧ Table m f ∧ valid f x

def Reads (c : Checked g name) (encode : X → Val) (inv : (Fin n → Val) → X → Prop) :=
  ∀ m f x, Table m f → (observed c (state encode m x) = true ↔ inv f x)

theorem asserted (reads : Reads c encode inv) (t : Table m f) (good : valid f x ∧ inv f x) :
    assertion c (rep n encode valid) (state encode m x) :=
  ⟨⟨m,f,x,rfl,t,good.1⟩,(reads m f x t).mpr good.2⟩

def initialRecord (n : Nat) (a tail : Val) : Outcomes :=
  retR (pairR (match rows (fun _ => .ok a) (canonSet (atoms n)) with
    | some kvs => .ok (.map (sortEntries kvs))
    | none => .err) (.ok tail))

theorem initialRecord_eq (n : Nat) (a tail : Val) :
    initialRecord n a tail = ([.pair (.map (initialMap n a)) tail],false) := by
  have aux (xs : List Val) : rows (fun _ => .ok a) xs = some (xs.map fun k => (k,a)) := by
    induction xs <;> simp_all [rows]
  unfold initialRecord
  rw [aux]
  rfl

theorem start (reads : Reads c encode inv) {a : Val}
    (ready : c.load = .ready) (free : c.source.assumptions = [])
    (init : c.source.initial = initialRecord n a (encode x))
    (good : valid (fun _ => a) x ∧ inv (fun _ => a) x) :
    Initialization c (rep n encode valid) := by
  have h := asserted reads (initialTable n a) good
  rw [initialRecord_eq] at init
  constructor
  · have ok := h.2
    unfold state at ok
    simp [startsOK,init,ready,free,ok]
  · intro v hv
    simp only [Source.starts,init,List.mem_singleton] at hv
    exact hv.symm ▸ h.1

theorem advance (reads : Reads c encode inv)
    (ok : ∀ m f x, Table m f → valid f x ∧ inv f x →
      AllResults (assertion c (rep n encode valid)) (c.source.successors (state encode m x)))
    (live : ∀ m f x, Table m f → valid f x ∧ inv f x → can (c.source.successors (state encode m x))) :
    Preservation c (rep n encode valid) ∧ Safety c (rep n encode valid) := by
  constructor
  · rintro _ ⟨⟨m,f,x,rfl,t,wf⟩,h⟩
    exact (ok m f x t ⟨wf,(reads m f x t).mp h⟩).2
  · rintro _ ⟨⟨m,f,x,rfl,t,wf⟩,h⟩
    have prior := And.intro wf ((reads m f x t).mp h)
    exact ⟨(ok m f x t prior).1,observations c h,fun _ => live m f x t prior⟩

run_cmd audit ``start
run_cmd audit ``advance
end F0029.Induction.Parametric.Record
