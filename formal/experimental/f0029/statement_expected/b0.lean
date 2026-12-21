/- Reviewed reference statement for the vrai.b0-source/1 product claim,
written apart from the endpoint, and the reading of every issued packet. -/
namespace StatementReference

/-- The signed product claim for the captured packet: the program has no
nested action continuation, and the projection of the checked result is a
source receipt that certifies the result under the B0 source contract,
agrees with the source semantics' slots and deadlock policy, and gives the
source verdict: safe for a closure, unsafe for an invariant failure. -/
def «F0029.RustSearch.Run.sourceReading» : Prop :=
  CertifiedRun.continuationFree F0029.RustSearch.Run.capture.1.program = true ∧
  ∃ s : Scope.Receipt SourceSem.Val,
    F0029.B0.V1.project F0029.RustSearch.Run.capture.1 s.binding
      F0029.RustSearch.Run.capture.2 = some s ∧
    F0029.B0.V1.Certifies "vrai.b0-source/1" F0029.RustSearch.Run.capture.1.graph
      F0029.RustSearch.Run.capture.1.call (F0029.B0.V1.sites F0029.RustSearch.Run.capture.1)
      (F0029.B0.V1.summary F0029.RustSearch.Run.capture.2) s ∧
    SourceSem.Outcome.Agrees F0029.RustSearch.Run.capture.1.graph
      F0029.RustSearch.Run.capture.1.call.model s.binding ∧
    match F0029.B0.V1.summary F0029.RustSearch.Run.capture.2 with
    | .closure _ => SourceSem.Safe F0029.RustSearch.Run.capture.1.graph
        F0029.RustSearch.Run.capture.1.call.model
    | .invariant .. => ¬ SourceSem.Safe F0029.RustSearch.Run.capture.1.graph
        F0029.RustSearch.Run.capture.1.call.model

/-- The binding of a projected receipt is the binding it was projected with. -/
theorem b0ProjectedBinding {p : F0029.RustSearch.Packet} {b : Scope.Binding}
    {r : F0029.RustSearch.Result} {s : Scope.Receipt SourceSem.Val}
    (h : F0029.B0.V1.project p b r = some s) : s.binding = b := by
  unfold F0029.B0.V1.project at h
  split at h <;> simp [Option.bind_eq_some_iff] at h
  all_goals grind

/-- The reading of any packet the issuing theorem's type admits. The issuing
leaf B0V1Audit checks `verified : CheckedPacket contract capture.1 capture.2`
for every request, so this one generic proof connects every issued packet,
not only the retained fixtures, to the reviewed reading. -/
theorem b0Reading {p : F0029.RustSearch.Packet} {r : F0029.RustSearch.Result}
    (h : F0029.B0.V1.CheckedPacket "vrai.b0-source/1" p r) :
    CertifiedRun.continuationFree p.program = true ∧
    ∃ s : Scope.Receipt SourceSem.Val, F0029.B0.V1.project p s.binding r = some s ∧
      F0029.B0.V1.Certifies "vrai.b0-source/1" p.graph p.call (F0029.B0.V1.sites p)
        (F0029.B0.V1.summary r) s ∧
      SourceSem.Outcome.Agrees p.graph p.call.model s.binding ∧
      match F0029.B0.V1.summary r with
      | .closure _ => SourceSem.Safe p.graph p.call.model
      | .invariant .. => ¬ SourceSem.Safe p.graph p.call.model := by
  obtain ⟨_, _, _, _, _, _, _, s, mapped, c⟩ := h.source
  have binding := b0ProjectedBinding mapped
  exact ⟨h.eligible, s, by rw [binding, mapped], c, c.agrees, c.source⟩

/-- The captured packet's reading follows from the issuing theorem alone. -/
theorem b0CapturedReading : «F0029.RustSearch.Run.sourceReading» :=
  b0Reading F0029.RustSearch.Run.verified

end StatementReference
