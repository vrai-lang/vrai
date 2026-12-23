import V11Agree

/-!
# Failing closed

A refused model has no verdict of either kind, whatever the scope or trace. Neither has a model
whose initial states all meet a gap. The controls apply these theorems to broken sources.
-/

namespace F0.V11
open Surface (Graph)
open SourceSem (Failure Gap Res)
open F0.Canonical (Coverage)

/-- The source is refused, for the reason a control expects. -/
def refusedFor (g : Graph) (m : String) (why : String) : Bool :=
  match read g m with
  | .error (.gap (.construct w _)) | .error (.gap (.frame w)) | .error (.gap (.name w))
  | .error (.admission w) => w == why
  | _ => false

def Silent (g : Graph) (m : String) : Prop :=
  ∀ scope, ¬ Safe g m scope ∧ ∀ tr f, ¬ Violation g m scope tr f

theorem silent_of_refused {g m why} (h : refusedFor g m why = true) : Silent g m := by
  have none : ∀ p, read g m ≠ .ok p := by
    intro p e
    unfold refusedFor at h
    rw [e] at h
    cases h
  exact fun _ => ⟨fun ⟨p, b, _⟩ => none p b.1, fun _ _ ⟨p, b, _⟩ => none p b.1⟩

/-- There are initial states, and none can be judged. -/
def stuck (p : Program) : Bool :=
  !p.starts.isEmpty && p.starts.all fun v => match p.look v with | .gap _ => true | _ => false

theorem path_start {p : Program} : ∀ {tr}, p.path tr → ∃ v ∈ tr, v ∈ p.starts
  | [], h => h.elim
  | [v], h => ⟨v, by simp, h⟩
  | _ :: _ :: _, h =>
    let ⟨v, m, s⟩ := path_start h.1
    ⟨v, List.mem_cons_of_mem _ m, s⟩

/-- A model that loads but whose initial states meet a gap has no verdict either. -/
theorem silent_of_stuck {g m p} (bound : read g m = .ok p) (h : stuck p = true) :
    Silent g m := by
  simp only [stuck, Bool.and_eq_true, List.all_eq_true] at h
  have no : ∀ v ∈ p.starts, ∀ f, p.diagnostic v ≠ .ok f := by
    intro v m f e
    have k := h.2 v m
    unfold Program.diagnostic at e
    split at e
    · rename_i e'; rw [e'] at k; cases k
    · cases e
    · cases e
  refine fun scope => ⟨?_, ?_⟩
  · rintro ⟨q, b, s⟩
    cases Except.ok.inj (b.1.symm.trans bound)
    cases e : p.starts with
    | nil => simp [e] at h
    | cons v vs =>
      have m : v ∈ p.starts := by simp [e]
      exact no v m _ (s v (.start m))
  · rintro tr f ⟨q, b, s⟩
    cases Except.ok.inj (b.1.symm.trans bound)
    cases tr with
    | nil => exact s
    | cons w rest =>
      obtain ⟨v, m, start⟩ := path_start s.1
      rcases List.mem_cons.mp m with rfl | m
      · exact no _ start _ s.2.2
      · exact no v start _ (s.2.1 v m)

/-- The scope is part of the claim: the same model under another scope is not `Bound`. -/
theorem wrong_scope {g m p scope} (bound : read g m = .ok p) (h : p.scope ≠ scope) :
    (¬ Safe g m scope) ∧ ∀ tr f, ¬ Violation g m scope tr f := by
  have no : ∀ q, ¬ Bound g m scope q := by
    rintro q ⟨r, e⟩
    cases Except.ok.inj (r.symm.trans bound)
    exact h e
  exact ⟨fun ⟨q, b, _⟩ => no q b, fun _ _ ⟨q, b, _⟩ => no q b⟩

end F0.V11
