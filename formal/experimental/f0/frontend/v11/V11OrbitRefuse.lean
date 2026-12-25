import V11OrbitCert
import V11Refuse

/-!
# Models without a symmetric verdict

A model that `readO` refuses has no `SafeO` and no `ViolationO`. A model that loads, but whose
unreduced graph a renaming changes, is not `SafeO` either: `uneven` finds that in one reachable state,
by the ordinary evaluator. The controls apply these theorems to broken sources. So a control does not
only show that the checker has no answer; it shows that there was none to give.
-/

namespace F0.V11
open Surface (Graph)
open SourceSem (Failure Gap)
open F0.Canonical (Coverage)

/-- `readO` refuses the source, for the reason that a control expects. -/
def refusedO (g : Graph) (m : String) (why : String) : Bool :=
  match readO g m with
  | .error (.gap (.construct w _)) | .error (.gap (.frame w)) | .error (.gap (.name w))
  | .error (.admission w) => w == why
  | _ => false

def SilentO (g : Graph) (m : String) : Prop :=
  ∀ scope, (∀ n, ¬ SafeO g m scope n) ∧ ∀ tr f, ¬ ViolationO g m scope tr f

/-- For the refusals whose text the kernel cannot evaluate. -/
theorem silentO_of_unread {g m} (h : (readO g m).toOption.isNone = true) : SilentO g m := by
  have none : ∀ o, readO g m ≠ .ok o := by
    intro o e
    rw [e] at h
    cases h
  exact fun _ => ⟨fun _ ⟨o, b, _⟩ => none o b.1, fun _ _ ⟨o, b, _⟩ => none o b.1⟩

theorem silentO_of_refused {g m why} (h : refusedO g m why = true) : SilentO g m := by
  apply silentO_of_unread
  unfold refusedO at h
  split at h <;> first | (rename_i e; rw [e]; rfl) | cases h

/-- A path of raw steps from a start, last state first. States on it may fail. -/
def walked (p : Program) : List V → Bool
  | [] => false
  | [v] => mem v p.starts
  | w :: v :: rest => walked p (v :: rest) && mem w (p.edges v)

theorem walked_path {p : Program} : ∀ {tr}, walked p tr = true → p.path tr
  | [], h => by cases h
  | [_], h => mem_iff.mp h
  | _ :: _ :: _, h => by
    simp only [walked, Bool.and_eq_true] at h
    exact ⟨walked_path h.1, mem_iff.mp h.2⟩

/-- Does the ordinary evaluator treat the last state of the path and its renaming differently? -/
def uneven (n : Nat) (p : Program) (s : Shape) (tr : List V) (σ : List Nat) : Bool :=
  match tr with
  | [] => false
  | v :: _ => walked p tr && (bijective n σ &&
      !(decide (p.diagnostic (s.ren (act σ) v) = p.diagnostic v) &&
        (V.list (toSet (p.edges (s.ren (act σ) v)))).same
          (.list (toSet ((p.edges v).map (s.ren (act σ)))))))

theorem not_symmetric {n p s tr σ} (h : uneven n p s tr σ = true) : ¬ Symmetric p n s := by
  intro sym
  unfold uneven at h
  split at h
  · cases h
  · rename_i v rest
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
    obtain ⟨walk, perm, differ⟩ := h
    have r := path_reached (walked_path walk)
    have q := bijective_perm perm
    rcases differ with d | d
    · exact absurd (sym.failure σ q v r) (of_decide_eq_false d)
    · have : toSet (p.edges (s.ren (act σ) v)) = toSet ((p.edges v).map (s.ren (act σ))) :=
        toSet_eq_iff.mpr fun w => (sym.steps σ q v r w).trans List.mem_map.symm
      rw [this, same_iff.mpr rfl] at d
      cases d

/-- No scope and no count make an uneven model safe. -/
theorem unsafeO_of_uneven {g m o tr σ} (bound : readO g m = .ok o)
    (h : uneven o.size o.context.base o.shape tr σ = true) (scope n) : ¬ SafeO g m scope n := by
  rintro ⟨q, b, s⟩
  cases Except.ok.inj (b.1.symm.trans bound)
  exact not_symmetric h s.symmetric

end F0.V11
