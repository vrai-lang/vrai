import Fair
import ProgressBind

/-!
# With a broken parity the second eventuality is false

A control. `controls.py` changes one step of `coffee_can`: of two white beans it now takes out one and puts none in.
Each step still takes a bean out, and the states are as safe as before. But two white beans may end as a white one, and
then `termination_hypothesis` is false of a fair behavior. No certificate passes the check of the step properties, which
is where `CoffeeCan.lean` has the parity from, and there is no `Full` claim.
-/

set_option Elab.async false
set_option maxRecDepth 65536
open F0.V11 F0.V11.Sym F0.V11.Loads F0.V11.Progress SourceStatementV11

def two : V := .con 0 [.int 0, .int 2]
def one : V := .con 0 [.int 0, .int 1]

/-- The hint with the table of the step properties. `Proof` leaves them out here. -/
def hinted : Hint := { hint with steps := properties.table.prog }

theorem two_starts : startsAt context.base.prog place [.at 0, .at 2] two = true := kernel_rfl%
theorem taken : mem one (context.base.edges two) = true := kernel_rfl%

/-- The step takes a bean out, since the first property holds, and it breaks the parity, which is the second. -/
theorem breaks : (StepContext.mk context properties.table (some properties.setting) properties.properties).judge ⟨two, one⟩ =
    .ok (some (.stepPropertyFalse 1)) := kernel_rfl%
theorem parity_is_second : properties.setting.names = ["monotonic_decrease", "loop_invariant"] := rfl

theorem rests : (fairness.clauses.all fun k => match fairness.changes k one with | .ok [] => true | _ => false) = true :=
  kernel_rfl%
/-- The clause is the one of the source, and it is enabled at the start. So the fairness is not what is wrong. -/
theorem moves : (match fairness.clauses with
    | [k] => match fairness.changes k two with | .ok (_ :: _) => !k.strong | _ => false
    | _ => false) = true := kernel_rfl%

theorem even : eventualities[1].truth 4 two = .ok true := kernel_rfl%
theorem not_black : eventualities[1].truth 7 two = .ok false := kernel_rfl%
theorem still_not_black : eventualities[1].truth 7 one = .ok false := kernel_rfl%

/-- Two white beans, and then one forever. -/
def ending : Nat → V
  | 0 => two
  | _ + 1 => one

/-- **No certificate for the steps passes, and the second property does not hold.** -/
theorem odd : (∀ t : EdgeCert, edgeCheck context hinted properties.properties t = false) ∧
    ∃ raw, BoundC graph model scope (startAt context raw) ∧ asks graph model = some (fairness, eventualities) ∧
      (startAt context raw).base.Behaves ending ∧ fairness.Fair ending ∧ ¬ eventualities[1].Sat ending ∧
      ¬ Holds (startAt context raw).base fairness eventualities[1] ∧
      (∀ scope ks ps rs pending asked fs, ¬ ProgressStatementV11.Claim graph model scope ks ps rs pending asked fs) ∧
      ∀ ks ps rs pending asked out, ¬ TemporalStatementV11.Claim graph model .Full ks ps rs pending asked out := by
  obtain ⟨raw, ran, _, bound, _, inside⟩ := covers hint around same_scope starts steps
  have start := start_of two_starts ran
  have step : one ∈ (startAt context raw).base.edges two :=
    (edges_starts (c := context)).symm ▸ mem_iff.mp taken
  have behaves : (startAt context raw).base.Behaves ending := by
    refine ⟨start, fun n => ?_⟩
    cases n with
    | zero => exact .inr step
    | succ n => exact .inl rfl
  have fair : fairness.Fair ending := by
    intro k m
    have off : fairness.Disabled k one := by
      have h := List.all_eq_true.mp rests k m
      unfold Fairness.Disabled
      split at h
      · assumption
      · cases h
    refine .inl ?_
    split
    · exact fun n => ⟨n + 1, Nat.le_succ _, off⟩
    · refine ⟨1, fun m le => ?_⟩
      cases m with
      | zero => omega
      | succ m => exact off
  have fails : ¬ eventualities[1].Sat ending := by
    intro s
    unfold JudgedT.Sat at s
    rw [show eventualities[1].form = .and (.implies (.atom 4) (.eventually (.atom 7)))
      (.implies (.not (.atom 4)) (.eventually (.atom 8))) from rfl] at s
    obtain ⟨m, _, h⟩ := s.1 even
    cases m with
    | zero => cases not_black.symm.trans h
    | succ m => cases still_not_black.symm.trans h
  obtain ⟨never, open_⟩ := withheld bound asked_ok (List.getElem_mem (by decide : 1 < eventualities.length)) behaves
    fair fails
  refine ⟨fun t => ?_, raw, bound, asked_ok, behaves, fair, fails, fun h => fails (h.sat _ behaves fair), never,
    open_ (Nat.le_refl 2)⟩
  cases ok : edgeCheck context hinted properties.properties t
  · rfl
  · have inv := inside two (within_reached rfl (.start start))
    have inv : hinted.Inv (tables context.base.prog hinted) two := ⟨inv.1, by rw [show hinted.preds = [] from rfl]; nofun⟩
    exact absurd (breaks.symm.trans (edge_sound
      (s := ⟨context, properties.table, some properties.setting, properties.properties⟩) rfl ok rfl inv one
      (mem_iff.mp taken))) nofun
