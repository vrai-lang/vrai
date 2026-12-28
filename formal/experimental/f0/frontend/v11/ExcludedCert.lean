import ExcludedStatementV11
import V11Replay

namespace ExcludedStatementV11
open F0.V11

def firstFailure (slots : List SourceSem.Pred) (i : Nat) : Bool :=
  (slots.take i).all (· == .verdict .holds) && decide (slots[i]? = some (.verdict .fails))

/-- Never call look at w. The final raw edge is read at v. -/
def accepts (c : Context) (i : Nat) : List V → Bool
  | w :: v :: rest =>
    !c.constraints.isEmpty && legal c.base (v :: rest) && c.passes (v :: rest) &&
    mem w (c.base.edges v) && (c.lets (some v) w == .ok false) &&
    decide (i < c.base.invariants.length) &&
    firstFailure (c.base.slots w) (slot c.base i)
  | _ => false

theorem sound {c i tr} (ok : accepts c i tr = true) : Witness c i tr := by
  match tr with
  | [] | [_] => cases ok
  | w :: v :: rest =>
    simp only [accepts, firstFailure, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨limited, clean⟩, pass⟩, edge⟩, out⟩, index⟩, prior, failed⟩ := ok
    obtain ⟨path, good⟩ := legal_sound clean
    exact ⟨(by intro h; rw [h] at limited; cases limited), path, good, pass, mem_iff.mp edge,
      eq_of_beq out, index, prior, failed⟩

theorem proved {g m ks c i tr}
    (described : SourceStatementV11.describes g m .Full ks .full = true)
    (read : readC g m = .ok c) (full : c.base.scope = .full)
    (ok : accepts c i tr = true) : Claim g m ks i tr :=
  ⟨described, ⟨c, ⟨read, full⟩, sound ok⟩, contradicts ⟨read, full⟩ (sound ok)⟩

end ExcludedStatementV11
