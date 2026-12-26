import V11PastSym

/-!
# Applying history induction to the source

Use the ordinary symbolic safety certificate to cover the reachable states. Replay
`init` and paired `next` symbolically with different goals, checking stutters
separately even when there is no enabled branch of `next`.
-/

namespace F0.V11.PastInduct
open Sym Loads

structure Proof where
  guard : Guard
  start : Cert (Case Unit)
  stay : Case Unit
  step : Cert (Case Unit)

def passes : Sx Bool → Bool
  | .ok b => b
  | _ => false

theorem passed {r} (ok : passes r = true) : r = .ok true := by
  cases r <;> simp_all [passes]

def opening (T : Tables) (j : JudgedP) (g : Guard) (f : Past Nat) (x : Ctx) (s : Sv) :=
  Case.check T (fun y (_ : Unit) => passes (beginAt j g f s y.cube)) deep x

def moving (j : JudgedP) (g : Guard) (f : Past Nat) (a b : Sv) (x : Ctx) (_ : Unit) : Bool :=
  passes (transition j g f a b x.cube)

def checkBits (c : Context) (h : Hint) (i : Nat) (j : JudgedP) (f : Past Nat) (p : Proof) : Bool :=
  let T := tables c.base.prog h
  check T (opening T j p.guard f) noHoles deep nothing [] budget [] (.call i []) p.start &&
    Case.check T (fun x (_ : Unit) => passes (stutter j p.guard f h.shape x.cube)) deep (source c h) p.stay &&
    check T (pairGoal T (moving j p.guard f)) noHoles deep (source c h) [] (budget + 1)
      [h.shape] (paired c.base.next) p.step

theorem opening_sound {T j g f} : GoalSound T (opening T j g f) fun v =>
    inv j g f v (f.first (j.reads · v)) := by
  intro x s t ρ valid ok
  exact case_sound (fun _ _ v k => begin_sound v.sat (passed k)) valid ok

theorem allowed {c : Context} (free : c.constraints = []) {v from_} : c.lets from_ v = .ok true := by
  obtain ⟨_, ks⟩ := c
  cases free
  cases from_ <;> rfl

theorem covered {c : Context} {h : Hint} {v} (free : c.constraints = [])
    (inside : h.Inv (tables c.base.prog h) v) :
    ∃ ρ, h.shape.inst ρ = v ∧ (source c h).Valid (tables c.base.prog h) ρ := by
  obtain ⟨⟨_, sat, rfl⟩, preds⟩ := inside
  obtain ⟨ρ, sat, same⟩ := room_sat sat
  exact ⟨ρ, same, source_valid sat (allowed free) (same.symm ▸ preds)⟩

theorem checkBits_sound {c : Context} {h : Hint} {i} {j : JudgedP} {f p raw} {ctx : PastContext}
    (base : ctx.base = (startAt c raw).base) (ran : initial c.base.prog i = .done raw false)
    (free : c.constraints = []) (inside : ∀ v, (startAt c raw).Within v → h.Inv (tables c.base.prog h) v)
    (form : j.form = .always f) (ok : checkBits c h i j f p = true) : ctx.Holds j := by
  simp only [checkBits, Bool.and_eq_true] at ok
  obtain ⟨⟨start, stay⟩, step⟩ := ok
  have valid : ∀ v, Reached ctx.base v →
      ∃ ρ, h.shape.inst ρ = v ∧ (source c h).Valid (tables c.base.prog h) ρ := by
    rw [base]
    intro v reached
    refine covered free (inside v ?_)
    induction reached with
    | start m => exact .start m (allowed (c := startAt c raw) free)
    | step _ m ih => exact .step ih m (allowed (c := startAt c raw) free)
  have still : ∀ v, Reached ctx.base v → j.Answers v ∧ Keeps j f (inv j p.guard f) v v := by
    intro v reached
    obtain ⟨ρ, rfl, valid⟩ := valid v reached
    unfold JudgedP.Answers
    rw [form, Timed.atoms]
    exact case_sound (fun _ _ y k => stutter_sound y.sat (passed k)) valid stay
  refine holds form (inv j p.guard f) ?_ ?_ (fun v r => (still v r).2) (fun v r => (still v r).1)
    (fun _ _ m => (Bool.and_eq_true _ _ |>.mp m.2).1)
  · intro v mem
    rw [base] at mem
    obtain ⟨ws, run, each⟩ := check_sound opening_sound (by intros; contradiction)
      (nothing_valid (ρ := fun _ => .bool false)) start
    cases ran.symm.trans run
    exact each v (mem_compact.mp mem)
  · intro v reached w mem
    obtain ⟨ρ, rfl, valid⟩ := valid v reached
    rw [base] at mem
    change w ∈ c.base.edges (h.shape.inst ρ) at mem
    unfold Program.edges at mem
    split at mem
    · rename_i ws fail looked
      obtain ⟨b, got⟩ := look_ran looked
      have sound := pairGoal_sound (T := tables c.base.prog h) (f := moving j p.guard f)
        (P := Keeps j f (inv j p.guard f)) (fun v k => transition_sound v.sat (passed k))
      obtain ⟨us, run, each⟩ := check_sound sound (by intros; contradiction) valid step
      have pairs := (paired_run got).symm.trans run
      injection pairs with e
      subst us
      obtain ⟨_, _, _, e, goal⟩ := each _ (List.mem_map_of_mem (mem_dedup.mp mem))
      cases e
      exact goal
    · cases mem

def verify (c : Context) (h : Hint) (i : Nat) (j : JudgedP) (p : Proof) : Bool :=
  match j.form with
  | .always f => checkBits c h i j f p
  | .within .. => false

/-- An empty setting still has a position in the source. Keep it in the
step context, and require that its list of obligations really is empty. -/
def noSteps (g : Surface.Graph) (m : String) : Bool :=
  match prepare g m with
  | .ok (plan, []) => match listing plan m with
    | .ok none | .ok (some ⟨_, []⟩) => true
    | _ => false
  | _ => false

theorem read_empty {g m c} (steps : noSteps g m = true) (read : readC g m = .ok c) :
    ∃ l, readS g m = .ok ⟨c, c.base, l, []⟩ := by
  unfold noSteps at steps
  split at steps <;> try contradiction
  rename_i plan prepared
  split at steps <;> try contradiction
  · exact ⟨none, readS_free ⟨_, _, prepared, by assumption⟩ read⟩
  · rename_i i set
    have loaded : loadWith plan m [] = .ok (c.base, []) := by
      unfold readC at read
      dsimp only at read
      split at read <;> try contradiction
      rw [prepared] at read
      simp only [List.map_nil] at read
      split at read <;> try contradiction
      rename_i q is loaded
      cases loadWith_nil loaded
      cases read
      exact loaded
    exact ⟨some ⟨i, []⟩, readS_of read prepared set loaded rfl⟩

/-- All past requests, at their original occurrences. Older temporal requests are
not discharged here. The program and the requests come from the same source. -/
theorem safeP {g m i} {c : Context} (h : Hint) {frames cert pick subs t js proofs}
    (around : AroundC g m c i) (free : c.constraints = [])
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true)
    (steps : noSteps g m = true) (refs : RefineFree g m) (read : timely g m = .ok js)
    (all : zipAll (verify c h i) js proofs = true) :
    SafeP g m c.base.scope [] (js.map (·.at_)) := by
  obtain ⟨raw, ran, _, bound, safe, inside⟩ := Sym.covers h around rfl starts body
  have someAnswers : ∃ f as, answers g m = .ok (f, as) := by
    unfold timely at read
    split at read <;> first | contradiction | exact ⟨_, _, by assumption⟩
  obtain ⟨f, as, asks⟩ := someAnswers
  obtain ⟨setting, rs⟩ := read_empty steps bound.1
  let s : StepContext := ⟨startAt c raw, (startAt c raw).base, setting, []⟩
  have safeSteps : SafeS g m c.base.scope :=
    ⟨s, ⟨rs, rfl⟩, (StepContext.safe_nil (s := s) rfl).mpr safe⟩
  let older : TemporalContext := ⟨⟨s, [], []⟩, f, as.map (·.brief), as.filterMap (·.judged)⟩
  have b : BoundT g m c.base.scope older :=
    ⟨by unfold readT; rw [readR_free refs rs .finite]; simp only [asks]; try rfl, rfl⟩
  have old := (safeT_nil b).mpr ((safeR_free refs).mpr safeSteps)
  refine ⟨⟨older, js⟩, ⟨by simp only [readP, b.1, read], rfl⟩, old, ?_⟩
  intro k mem
  obtain ⟨j, m, rfl⟩ := List.mem_map.mp mem
  obtain ⟨p, ok⟩ := zipAll_mem all j m
  refine ⟨j, m, rfl, ?_⟩
  unfold verify at ok
  split at ok
  · exact checkBits_sound rfl ran free inside (by assumption) ok
  · cases ok

end F0.V11.PastInduct
