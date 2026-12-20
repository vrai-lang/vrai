import ReadBackOutcomes

namespace F0029.RustSearch.ReadBack.Tests
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

theorem exactPlain :
    (∀ r, Verified (retained% "one_proc") none r ↔ Established (retained% "one_proc") r) ∧
    (∀ r, Verified (retained% "two_procs") none r ↔ Established (retained% "two_procs") r) ∧
    (∀ r, Verified (retained% "three_rms") none r ↔ Established (retained% "three_rms") r) :=
  ⟨fun _ => verified_plain previous.1, fun _ => verified_plain previous.2.1,
    fun _ => verified_plain previous.2.2⟩

theorem noFallback :
    (∀ r, ¬ Verified tailWire.1 none r) ∧ (∀ r, ¬ Verified zeroWire.1 none r) :=
  ⟨(verified_keyed tailVerified).2, (verified_keyed zeroVerified).2⟩

theorem noWrongSlot :
    ¬ Verified zeroWire.1 (some zeroWire.2) (.invariant "State::read_back" 0 1 2) := by
  rintro ⟨s, bad⟩
  have impossible := zeroKeyed.result_eq bad
  contradiction

theorem noCrossedOutcome :
    ¬ Verified zeroWire.1 (some zeroWire.2) (.closure 13) ∧
    ¬ Verified tailWire.1 (some tailWire.2) (.invariant "State::read_back" 0 0 2) := by
  constructor
  · rintro ⟨s, bad⟩
    cases zeroKeyed.result_eq bad
  · rintro ⟨s, bad⟩
    cases tailKeyed.result_eq bad

run_cmd do
  audit [``tailLink, ``zeroLink, ``tailSubstitution, ``tailClosed, ``zeroBroken, ``tailKeyed, ``zeroKeyed,
    ``tailVerified, ``zeroVerified, ``exactPlain, ``noFallback, ``noWrongSlot, ``noCrossedOutcome]
  IO.println "PASS both retained keyed statements and all three plain reductions, no issuance"

end F0029.RustSearch.ReadBack.Tests
