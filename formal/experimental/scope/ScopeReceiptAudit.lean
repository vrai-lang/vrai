import ScopeReceipt

/-!
# Exact statements and axioms of the receipt binding (#581)

Each `#guard_msgs` pins the full statement and the axiom list of one theorem. A changed
hypothesis, a weakened conclusion or a new axiom changes the message, and the module fails.
-/

/-- info: @Scope.bound_inScope : ∀ {lim : Scope.Limits} {g : Surface.Graph} {call : Scope.Invocation} {b : Scope.Binding},
  Scope.Bound lim g call b → Scope.InScope lim g call -/
#guard_msgs in
#check @Scope.bound_inScope

/-- info: 'Scope.bound_inScope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.bound_inScope

/-- info: @Scope.bound_unique : ∀ {lim : Scope.Limits} {g : Surface.Graph} {call : Scope.Invocation} {b b' : Scope.Binding},
  Scope.Bound lim g call b → Scope.Bound lim g call b' → b = b' -/
#guard_msgs in
#check @Scope.bound_unique

/-- info: 'Scope.bound_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.bound_unique

/-- info: @Scope.bound_inventory : ∀ {lim : Scope.Limits} {g : Surface.Graph} {call : Scope.Invocation} {b : Scope.Binding},
  Scope.Bound lim g call b →
    ∃ inv mode,
      Scope.classifyInput lim g call = Scope.Outcome.inScope inv ∧
        Scope.modeOf call.options = some mode ∧ b = Scope.Binding.ofInventory mode call inv -/
#guard_msgs in
#check @Scope.bound_inventory

/-- info: 'Scope.bound_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.bound_inventory

/-- info: @Scope.bound_call : ∀ {lim : Scope.Limits} {g : Surface.Graph} {call : Scope.Invocation} {b : Scope.Binding},
  Scope.Bound lim g call b → b.model = call.model ∧ b.options = call.options ∧ Scope.modeOf call.options = some b.mode -/
#guard_msgs in
#check @Scope.bound_call

/-- info: 'Scope.bound_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.bound_call

/-- info: @Scope.refused_unbound : ∀ {lim : Scope.Limits} {g : Surface.Graph} {call : Scope.Invocation} {r : Scope.Refusal}
  {b : Scope.Binding}, Scope.SourceFirst lim g call r → ¬Scope.Bound lim g call b -/
#guard_msgs in
#check @Scope.refused_unbound

/-- info: 'Scope.refused_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.refused_unbound

/-- info: @Scope.accepts_sound : ∀ {σ : Type} {lim : Scope.Limits} {g : Surface.Graph} {call : Scope.Invocation}
  {evidence : Scope.Claim σ → Bool} {r : Scope.Receipt σ},
  Scope.Receipt.accepts lim g call evidence r = true →
    Scope.Bound lim g call r.binding ∧
      evidence r.claim = true ∧
        ∀ (f : Scope.Physical) (why : Scope.SourceFailure) (tr : List σ),
          r.claim = Scope.Claim.failure f why tr → r.binding.reads f = some why -/
#guard_msgs in
#check @Scope.accepts_sound

/-- info: 'Scope.accepts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.accepts_sound

/-- info: Scope.reads_iff : ∀ (b : Scope.Binding) (f : Scope.Physical) (why : Scope.SourceFailure),
  b.reads f = some why ↔ Scope.Reads b f why -/
#guard_msgs in
#check @Scope.reads_iff

/-- info: 'Scope.reads_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.reads_iff

/-- info: @Scope.bound_deadlock : ∀ {lim : Scope.Limits} {g : Surface.Graph} {call : Scope.Invocation} {b : Scope.Binding},
  Scope.Bound lim g call b →
    ∃ m, Scope.modelsNamed (Scope.entryItems g) call.model = [m] ∧ Scope.deadlockSetting m.entries = some b.deadlock -/
#guard_msgs in
#check @Scope.bound_deadlock

/-- info: 'Scope.bound_deadlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.bound_deadlock

/-- info: Scope.ordered_eq_mergeSort : ∀ (xs : List Scope.Site), Scope.ordered xs = xs.mergeSort fun a b => decide (a.pos ≤ b.pos) -/
#guard_msgs in
#check @Scope.ordered_eq_mergeSort

/-- info: 'Scope.ordered_eq_mergeSort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.ordered_eq_mergeSort

/-- info: @Scope.mem_ordered : ∀ {x : Scope.Site} {xs : List Scope.Site}, x ∈ Scope.ordered xs ↔ x ∈ xs -/
#guard_msgs in
#check @Scope.mem_ordered

/-- info: 'Scope.mem_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Scope.mem_ordered
