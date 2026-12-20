import SpecializationTranslation
import Surface.Check.Model

/-! SI-05. Run the real declaration passes and pending queue. A certificate
only has to cover prefixes without repeats, regardless of the length of
the request stream. No bound on the number of different arguments. -/
namespace Independence
open Surface Pipeline.Surface.Tr

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

structure Request where
  unit : Nat
  owner : String
  args : List TypeExpr
  span : Span

def Request.enqueue (q : Request) : Check.M Unit := do
  let .def_ id ← Check.inUnit q.unit (Check.instGeneric q.owner q.args q.span)
    | Check.err q.span "expected a struct instance"
  Check.ensureMono id

/-- A cached allocation with completed signatures does no further work.
The assigned ID is local to this run. -/
theorem Request.cached {q : Request} {s : Check.St} {i : Nat}
    (found : (Check.inUnit q.unit (Check.instGeneric q.owner q.args q.span)).run s =
      .ok (.def_ i,s)) (done : i ∈ s.monoDone) :
    q.enqueue.run s = .ok ((),s) := by
  rw [enqueue,StateT.run_bind,found]
  change (Check.ensureMonoAt (99999+1) i).run s = _
  have hit : s.monoDone.contains i = true := by simpa using done
  rw [Check.ensureMonoAt]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,hit,↓reduceIte]
  rfl

variable {α : Type}

structure Batch (α : Type) where
  initial : Check.St
  request : α → Request

namespace Batch

def declarations : Check.M Unit := do
  Check.declareTypes
  Check.declareCallables

def step (b : Batch α) (s : Check.St) (a : α) : Except Check.Diag Check.St :=
  ((b.request a).enqueue.run s).map Prod.snd

def queue (b : Batch α) (xs : List α) : Except Check.Diag Check.St := do
  let (_,s) ← declarations.run b.initial
  xs.foldlM b.step s

def finish (s : Check.St) : Except Check.Diag Check.St := do
  let (errors,t) ← Check.drainPending.run s
  match errors with
  | [] => return t
  | d :: _ => throw d

def check (b : Batch α) (xs : List α) : Except Check.Diag Check.St :=
  (b.queue xs).bind finish

variable {b : Batch α} {xs : List α}

theorem snoc (b : Batch α) (xs : List α) (a : α) :
    b.queue (xs ++ [a]) = (b.queue xs).bind (fun s => b.step s a) := by
  unfold queue
  cases declarations.run b.initial with
  | error => rfl
  | ok pair =>
    obtain ⟨_,s⟩ := pair
    simp only [List.foldlM_append,Bind.bind,Except.bind]
    cases xs.foldlM b.step s <;> simp [List.foldlM_cons]

def Cached (b : Batch α) (xs : List α) (a : α) : Prop :=
  let q := b.request a
  ∃ s i, b.queue xs = .ok s ∧
    (Check.inUnit q.unit (Check.instGeneric q.owner q.args q.span)).run s = .ok (.def_ i,s) ∧
    i ∈ s.monoDone

theorem Cached.hit {a : α} (h : b.Cached xs a) :
    (b.queue xs).bind (fun s => b.step s a) = b.queue xs := by
  obtain ⟨s,i,run,hit,done⟩ := h
  rw [run]
  change ((b.request a).enqueue.run s).map Prod.snd = _
  rw [Request.cached hit done]
  rfl

/-- Independent obligations at allocation and lowering. Neither
mentions the result of translation. -/
structure Certified (b : Batch α) (ok : α → Check.St → Prop) : Prop where
  cache : ∀ xs : List α, xs.Nodup → ∀ a ∈ xs, b.Cached xs a
  lower : ∀ xs : List α, xs.Nodup → ∀ a ∈ xs, ∃ s, b.check xs = .ok s ∧ ok a s

/-- Erase repeated requests while preserving the *entire* queued state,
including discovery order and any failure. -/
theorem Certified.distinct {ok} (cert : b.Certified ok) (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ (∀ a, a ∈ ys ↔ a ∈ xs) ∧ b.queue xs = b.queue ys := by
  classical
  obtain ⟨zs,rfl⟩ : ∃ zs : List α, zs.reverse = xs := ⟨xs.reverse,by simp⟩
  induction zs with
  | nil => exact ⟨[],.nil,fun _ => Iff.rfl,rfl⟩
  | cons a xs ih =>
    rw [List.reverse_cons]
    obtain ⟨ys,nd,same,queueEq⟩ := ih
    rw [snoc,queueEq]
    by_cases mem : a ∈ ys
    · refine ⟨ys,nd,?_,(cert.cache ys nd a mem).hit⟩
      intro z
      simp only [List.mem_append,List.mem_singleton,← same]
      exact (or_iff_left_of_imp fun e => e.symm ▸ mem).symm
    · exact ⟨ys ++ [a], by simp [List.nodup_append,nd]; exact fun z hz eq => mem (eq ▸ hz),
        fun z => by simp only [List.mem_append,same], (snoc b ys a).symm⟩

theorem Certified.member {ok} (cert : b.Certified ok) {a : α} (ha : a ∈ xs) :
    ∃ s, b.check xs = .ok s ∧ ok a s := by
  obtain ⟨ys,nd,same,q⟩ := cert.distinct xs
  unfold check
  rw [q]
  exact cert.lower ys nd a ((same a).mpr ha)

end Batch
end Independence
