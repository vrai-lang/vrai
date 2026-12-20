import SpecializationGeneralWork

/-! The actual checkDepth loop. Exhaustion includes the boundary case
where the last job ran but no poll remains to observe an empty queue. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

abbrev Progress := List Diag × Bool

def poll (_ : Nat) (acc : Progress) : Check.M (ForInStep Progress) := do
  match (← get).pending with
  | [] => return .done (acc.1,true)
  | mb :: rest =>
    modify fun s => {s with pending := rest}
    if let some e ← Independence.Body.lower mb then
      modify fun s => {s with within := none,inMono := false,synthetic := false}
      return .yield (acc.1 ++ [e],acc.2)
    return .yield (acc.1,acc.2)

def limit : Diag := {span := default,msg := "check: a loop ran past checkDepth rounds"}

def finishPoll (acc : Progress) : Check.M (List Diag) := do
  unless acc.2 do throw limit
  return acc.1

def rounds (i n : Nat) : Check.M (List Diag) :=
  forIn (List.range' i n) ([],false) poll >>= finishPoll

theorem production : drainPending = rounds 0 checkDepth := by
  change (forIn [0:checkDepth] ([],false) poll >>= finishPoll) = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

variable {js : List Job} {s t z : St}

theorem Work.rounds (h : Work js s z) (i n : Nat) :
    (General.rounds i n).run s =
      if js.length + 1 ≤ n then .ok ([],z) else .error limit := by
  induction h generalizing i n with
  | @nil s empty =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [General.rounds,List.range'_succ,List.forIn_cons]
      simp only [List.length_nil,Nat.zero_add,Nat.succ_le_succ_iff,Nat.zero_le,↓reduceIte]
      have step : (poll i ([],false)).run s = .ok (.done ([],true),s) := by
        unfold poll
        refine Chain.afterRun (v := s) (z := s) rfl ?_
        rw [empty]
        rfl
      exact Chain.afterRun (Chain.afterRun step rfl) rfl
  | @cons j js s t z head run rest ih =>
    cases n with
    | zero =>
      simp only [List.length_cons,show ¬js.length + 1 + 1 ≤ 0 by omega,↓reduceIte]
      rfl
    | succ n =>
      have step : (poll i ([],false)).run s = .ok (.yield ([],false),t) := by
        unfold poll
        refine Chain.afterRun (v := s) (z := s) rfl ?_
        rw [head]
        exact Chain.afterRun (v := ()) (z := {s with pending := js.map Job.pending})
          rfl (Chain.afterRun run rfl)
      rw [General.rounds,List.range'_succ,List.forIn_cons,bind_assoc,List.length_cons]
      simp only [Nat.succ_le_succ_iff]
      exact Chain.afterRun step (ih (i+1) n)

theorem Work.finish (h : Work js s z) :
    Batch.finish s =
      if js.length + 1 ≤ checkDepth then .ok z else .error limit := by
  rw [Batch.finish,production,h.rounds]
  split <;> rfl

variable {c : Catalog} {a : Call → Prop} {xs : List Call}

def Catalog.Fits (c : Catalog) (xs : List Call) := c.rounds xs ≤ checkDepth

theorem Selectors.check (w : Selectors c a) (valid : All a xs) (room : c.Fits xs) :
    ∃ z, c.batch.check xs = .ok z ∧
      ∀ q ∈ xs, q.reads z ∧ ∀ f ∈ (c.spec q).owner.methods, Recorded (c.spec q) f z := by
  obtain ⟨s,z,queue,h,ready⟩ := w.work xs valid
  refine ⟨z,?_,ready⟩
  rw [Batch.check,queue]
  change Batch.finish s = _
  have n : (c.plan xs).jobs.length + 1 ≤ checkDepth := room
  simp only [h.finish,n,↓reduceIte]

theorem Selectors.exhausted (w : Selectors c a) (valid : All a xs) :
    c.batch.check xs = .error limit ↔ ¬c.Fits xs := by
  obtain ⟨s,z,queue,h,_⟩ := w.work xs valid
  rw [Batch.check,queue]
  change Batch.finish s = _ ↔ _
  simp only [h.finish,Catalog.Fits,Catalog.rounds]
  split <;> simp_all

end Independence.General
