import BranchCheck

/-! A single full holds answer for the entire source listing. The proposal
supplies a cover and one certificate per occurrence, never a formula. -/
namespace F0.V11.Compiled.BranchMany
open Surface (Graph)

set_option maxHeartbeats 2400000

structure Evidence where
  tree : Tree
  marks : List (Occurrence × Marks)

structure Result where
  steps : Option Listing
  requests : List (Occurrence × Standing)
  asked : List (Occurrence × AskedT)
  keys : List Occurrence

inductive Refusal where
  | reader | constraints | emptySteps | noStarts | noProperties | mixed
  | omitted | limit | starts | closure | step | refinement
  | missing | extra | order | predicate | marks | notAllStarts
  deriving DecidableEq, Repr

def duties (c : BranchContext) : Result :=
  let old := c.older.older
  ⟨old.refined.steps.setting, old.refined.standings, old.standings, c.judged.map (·.at_)⟩

private def eligible (c : BranchContext) (r : Result) : Option Refusal :=
  if c.base.starts.isEmpty then some .noStarts
  else if r.steps.any (·.names.isEmpty) then some .emptySteps
  else if r.asked.isEmpty then some .noProperties
  else none

private def diagnose (c : BranchContext) (k : Occurrence) (t : Tree) (x : Marks) : Refusal :=
  match c.at_ k with
  | none => .order
  | some j => match branchError c j t x .holds with
    | .predicate => .predicate
    | .marks => .marks
    | _ => .notAllStarts

/-- A held answer consumes one certificate at the exact source position. -/
def replay (c : BranchContext) (t : Tree) :
    List Occurrence → List (Occurrence × Marks) → Option Refusal
  | [], [] => none
  | [], _ :: _ => some .extra
  | _ :: _, [] => some .missing
  | k :: ks, (l, x) :: xs =>
    if k = l then
      if provesW c k t x then replay c t ks xs
      else some (diagnose c k t x)
    else some .order

theorem replay_sound {g m} {c : BranchContext} {t : Tree} {ks xs}
    (bound : BoundW g m c.base.scope c) (base : SafeW g m c.base.scope [] [] [])
    (reached : ∀ v, Reached c.base v → t.Mem v)
    (ok : replay c t ks xs = none) :
    SafeW g m c.base.scope [] [] ks ∧ xs.map Prod.fst = ks := by
  induction ks generalizing xs with
  | nil =>
    cases xs
    · exact ⟨base, rfl⟩
    · contradiction
  | cons k ks ih =>
    rcases xs with _ | ⟨⟨l, x⟩, xs⟩
    · contradiction
    simp only [replay] at ok
    split at ok <;> try contradiction
    rename_i same
    split at ok <;> try contradiction
    rename_i tested
    obtain ⟨tail, order⟩ := ih ok
    exact ⟨holdsW_in bound tail reached tested, by simp only [List.map_cons, order, same]⟩

/-- The limit counts the proposal's tree and certificate nodes. Raw successors
are checked at every state, including transitions back into the cover. -/
private def checkRead (g : Graph) (m : String) (c : BranchContext) (limit : Nat) (e : Evidence) :
    Except Refusal Result :=
  let r := duties c
  let base := c.older.older.refined
  let t := e.tree
  if base.steps.context.constraints.isEmpty = false then .error .constraints else
  match eligible c r with
  | some why => .error why
  | none =>
    if r.keys ≠ r.asked.map Prod.fst then .error .mixed
    else if BranchStatementV11.describes g m .Full [] r.steps r.requests r.asked [] r.keys
        c.base.scope (.holds [] [] r.keys) = false then .error .omitted
    else if t.count + (e.marks.map (markSize ·.2)).sum > limit then .error .limit
    else if c.base.starts.all t.has = false then .error .starts
    else if clean c.base t t = false then .error .closure
    else if t.every base.steps.heldAt = false then .error .step
    else if (opensAll base && t.every (goodR base t)) = false then .error .refinement
    else match replay c t r.keys e.marks with
      | some why => .error why
      | none => .ok r

/-- Re-read every duty from the same graph. Only a full holds result can succeed. -/
def check (g : Graph) (m : String) (limit : Nat) (e : Evidence) : Except Refusal Result :=
  match readW g m with
  | .error _ => .error .reader
  | .ok c => checkRead g m c limit e

theorem check_sound {g m limit e r} (ok : check g m limit e = .ok r) :
    BranchStatementV11.Claim g m .Full [] r.steps r.requests [] r.asked [] r.keys (.holds [] [] r.keys) ∧
    e.marks.map Prod.fst = r.keys ∧ r.keys = r.asked.map Prod.fst := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i c read
  have bound : BoundW g m c.base.scope c := ⟨read, rfl⟩
  unfold checkRead at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i free
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i same
  split at ok <;> try contradiction
  rename_i desc
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i starts
  split at ok <;> try contradiction
  rename_i body
  split at ok <;> try contradiction
  rename_i edges
  split at ok <;> try contradiction
  rename_i refs
  split at ok <;> try contradiction
  rename_i replayed
  cases ok
  simp only [Bool.not_eq_false] at free desc starts body edges refs
  have bp := boundP_of_boundW bound
  have bt := boundT_of_boundP bp
  have br := boundR_of_boundT bt
  have bs := boundS_of_boundR br
  have state : c.older.older.refined.steps.context.Safe := by
    unfold Context.Safe
    rw [List.isEmpty_iff.mp free]
    exact closed_safe starts body
  have steps := safeS bs ⟨_, boundC_of_boundS bs, state⟩ (inside starts body) edges
  obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp refs
  have base := safeR br steps (inside starts body) first rest
  have empty := (safeW_nil bound).mpr ((safeP_nil bp).mpr ((safeT_nil bt).mpr base))
  obtain ⟨all, order⟩ := replay_sound bound empty (reached_mem starts body) replayed
  have h := BranchStatementV11.claim desc all
  rw [(BranchStatementV11.recover_full h).2] at h
  exact ⟨h, order, Classical.byContradiction same⟩

end F0.V11.Compiled.BranchMany
