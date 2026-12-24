import V11ConstrainCert

/-!
# Failing closed

A refused model has no verdict of either kind, whatever the scope or trace. Neither has a model
none of whose initial states is both admitted and judged. The controls apply these theorems to
broken sources. They speak of `SafeC`, which `safeC_of_safe` gives for every plain verdict.
-/

namespace F0.V11
open Surface (Graph)
open SourceSem (Failure Gap Res)
open F0.Canonical (Coverage)

/-- The source is refused, for the reason a control expects. -/
def refusedFor (g : Graph) (m : String) (why : String) : Bool :=
  match readC g m with
  | .error (.gap (.construct w _)) | .error (.gap (.frame w)) | .error (.gap (.name w))
  | .error (.admission w) => w == why
  | _ => false

def Silent (g : Graph) (m : String) : Prop :=
  ∀ scope, ¬ SafeC g m scope ∧ ∀ tr f, ¬ ViolationC g m scope tr f

theorem Silent.plain {g m} (h : Silent g m) (scope) :
    ¬ Safe g m scope ∧ ∀ tr f, ¬ Violation g m scope tr f :=
  ⟨fun s => (h scope).1 (safeC_of_safe s), fun tr f v => (h scope).2 tr f (violationC_of_violation v)⟩

/-- For the refusals whose text the kernel cannot evaluate: `Integrated` prints them by `repr`. -/
theorem silent_of_unread {g m} (h : (readC g m).toOption.isNone = true) : Silent g m := by
  have none : ∀ c, readC g m ≠ .ok c := by
    intro c e
    rw [e] at h
    cases h
  exact fun _ => ⟨fun ⟨c, b, _⟩ => none c b.1, fun _ _ ⟨c, b, _⟩ => none c b.1⟩

theorem silent_of_refused {g m why} (h : refusedFor g m why = true) : Silent g m := by
  apply silent_of_unread
  unfold refusedFor at h
  split at h <;> first | (rename_i e; rw [e]; rfl) | cases h

/-- There are initial states, and each is a gap or is not admitted. -/
def stuck (c : Context) : Bool :=
  !c.base.starts.isEmpty && c.base.starts.all fun v =>
    !admitted c none v || match c.base.look v with | .gap _ => true | _ => false

theorem path_start {p : Program} : ∀ {tr}, p.path tr → ∃ v ∈ tr, v ∈ p.starts
  | [], h => h.elim
  | [v], h => ⟨v, by simp, h⟩
  | _ :: _ :: _, h =>
    let ⟨v, m, s⟩ := path_start h.1
    ⟨v, List.mem_cons_of_mem _ m, s⟩

/-- A model that loads, but has no admitted initial state to judge, has no verdict either. -/
theorem silent_of_stuck {g m c} (bound : readC g m = .ok c) (h : stuck c = true) :
    Silent g m := by
  simp only [stuck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  have no : ∀ v ∈ c.base.starts, c.lets none v = .ok true →
      ∀ f, c.base.diagnostic v ≠ .ok f := by
    intro v m ok f e
    rcases h.2 v m with k | k
    · rw [admitted_iff.mpr ok] at k; cases k
    · unfold Program.diagnostic at e
      split at e
      · rename_i e'; rw [e'] at k; cases k
      · cases e
      · cases e
  refine fun scope => ⟨?_, ?_⟩
  · intro safe
    obtain ⟨d, b, s⟩ := safe
    cases Except.ok.inj (b.1.symm.trans bound)
    by_cases k : c.constraints = []
    · cases e : c.base.starts with
      | nil => simp [e] at h
      | cons v vs =>
        have m : v ∈ c.base.starts := by simp [e]
        have plain : c.base.Safe := by
          obtain ⟨p, ks⟩ := c
          cases k
          exact s
        exact no v m (by simp [Context.lets, Context.filters, k, Program.admits, Program.meets]) _ (plain v (.start m))
    · obtain ⟨⟨v, m, ok⟩, _, clean⟩ := (Context.filtered k).mp s
      exact no v m ok _ (clean v (.start m ok)).1
  · rintro tr f ⟨d, b, s, ok⟩
    cases Except.ok.inj (b.1.symm.trans bound)
    cases tr with
    | nil => exact s
    | cons w rest =>
      obtain ⟨v, m, start⟩ := path_start s.1
      have admit := Context.lets_none.trans (Context.passes_admits ok v m)
      rcases List.mem_cons.mp m with rfl | m
      · exact no _ start admit _ s.2.2
      · exact no v start admit _ (s.2.1 v m)

/-- The scope is part of the claim: the same model under another scope is not `BoundC`. -/
theorem wrong_scope {g m c scope} (bound : readC g m = .ok c) (h : c.base.scope ≠ scope) :
    (¬ SafeC g m scope) ∧ ∀ tr f, ¬ ViolationC g m scope tr f := by
  have no : ∀ d, ¬ BoundC g m scope d := by
    rintro d ⟨r, e⟩
    cases Except.ok.inj (r.symm.trans bound)
    exact h e
  exact ⟨fun ⟨d, b, _⟩ => no d b, fun _ _ ⟨d, b, _⟩ => no d b⟩

end F0.V11
