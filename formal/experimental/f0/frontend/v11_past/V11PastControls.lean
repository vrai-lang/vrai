import V11PastTargets

/-!
# Broken certificates for the past and for deadlines

Each control changes one thing in a certificate or a lasso that passes in `V11PastTargets`, and the kernel finds that it
does not pass. Where the property is false, no certificate passes at all.
`controls.py` changes the sources.
-/

namespace F0.V11.PastControls
open PastStatementV11 PastTargets
set_option Elab.async false
set_option maxRecDepth 65536

def stage (k : Nat) : V := .con 0 [.con k []]

def formOf (c : PastContext) (i : Nat) : Past Nat :=
  match c.judged[i]? with
  | some ⟨_, _, .always p⟩ => p
  | _ => .atom 0

def readsOf (c : PastContext) (i : Nat) (n : Nat) (v : V) : Bool :=
  match c.judged[i]? with
  | some j => j.reads n v
  | none => false

/-- A map from entries in the order of the states. `treeOf` is `partial`, so the kernel cannot run it. -/
def chain {α} : List (V × α) → Map α
  | [] => .leaf
  | (v, a) :: rest => .node .leaf v a (chain rest)

/-! ## Two histories at Queued

With the fast track, Queued is reached with a review and without one. -/

/-- The two ways of `unsigned_release` into Queued, and on to Published. -/
def slow : Loop V := ⟨[stage 0, stage 1, stage 2], stage 3, []⟩
def fast : Loop V := ⟨[stage 0, stage 2], stage 3, []⟩

def historyAt (l : Loop V) (n : Nat) : Memo := (formOf unsigned 0).memo (readsOf unsigned 0) l.run n

/-- Both are behaviors, and they meet in Queued with two histories. -/
theorem two_histories : unsigned.older.fairly slow = true ∧ unsigned.older.fairly fast = true ∧
    slow.run 2 = stage 2 ∧ fast.run 1 = stage 2 ∧ (historyAt slow 2).same (historyAt fast 1) = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- The part of `recalls` that follows the starts and the steps, without asking whether the formula is true. -/
def keeps (p : Program) (A : Nat → V → Bool) (f : Past Nat) (hs : Histories) : Bool :=
  (p.starts.all fun v => hs.has v (f.first (A · v))) &&
  hs.toList.all fun (v, ms) => (v :: legal.steps p v).all fun w =>
    ms.all fun m => hs.has w (f.next (A · w) (v.same w) m)

def allTrue (hs : Histories) : Bool := hs.toList.all fun (_, ms) => ms.all (·.now)

/-- Every history that `unsigned_release` has. -/
def apart : Histories := chain [
  (stage 0, [historyAt slow 0]), (stage 1, [historyAt slow 1]),
  (stage 2, [historyAt slow 2, historyAt fast 1]), (stage 3, [historyAt slow 3, historyAt fast 2])]

/-- The same with one history at Queued, the one with the review. -/
def merged : Histories := chain [
  (stage 0, [historyAt slow 0]), (stage 1, [historyAt slow 1]),
  (stage 2, [historyAt slow 2]), (stage 3, [historyAt slow 3])]

/-- **The merged certificate is refused, and only because a history is missing.** The formula is true in each entry that
it has. With both histories every step is followed, and then the formula is false at Published. -/
theorem merged_refused : provesP unsigned ⟨3, 0⟩ (tree% "signed_release_unsigned_release.cert.json") (.past merged) = false ∧
    allTrue merged = true ∧ keeps unsigned.base (readsOf unsigned 0) (formOf unsigned 0) merged = false ∧
    keeps unsigned.base (readsOf unsigned 0) (formOf unsigned 0) apart = true ∧ allTrue apart = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- `Histories.has` with the mistake: any history at the state will do. -/
def hasAny (hs : Histories) (v : V) : Bool := (hs.find v).any (!·.isEmpty)

/-- **A checker that merges histories by their state would prove what is false.** It accepts the merged certificate, and
`unsigned_fails` is a behavior that breaks the property. -/
theorem merging_is_unsound : (unsigned.base.starts.all (hasAny merged)) = true ∧
    (merged.toList.all fun (v, ms) => ms.all (·.now) && (v :: legal.steps unsigned.base v).all (hasAny merged)) = true ∧
    ViolationP release "unsigned_release" unsigned.base.scope ⟨3, 0⟩ unsignedLasso :=
  ⟨kernel_rfl%, kernel_rfl%, unsigned_fails⟩

/-- The certificate of `reviewed_release` is the merged one, and passes there. -/
theorem merged_elsewhere : provesP reviewed ⟨3, 0⟩ reviewedStates (.past merged) = true := kernel_rfl%

def unsignedStates : Tree := tree% "signed_release_unsigned_release.cert.json"

/-- No other certificate passes either. -/
theorem unsigned_never (x : Kept) : provesP unsigned ⟨3, 0⟩ unsignedStates x = false :=
  refusesP unsigned_bound (closedP (all := unsignedStates) unsigned_bound ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)) kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) unsigned_fails

/-! ## `prev_distinct` and a stutter

`touch` of `history_idioms` is a step of `next` that rebuilds an equal state. -/

/-- `held ==> prev_distinct(not_held)`, the last request of `clean_native`. -/
def heldForm : Past Nat := formOf idioms 3
def heldReads : Nat → V → Bool := readsOf idioms 3

def opened : V := idioms.base.starts.headD (.list [])
/-- The state after `toggle`: the first one where the order is held. -/
def onHold : V := ((legal.steps idioms.base opened).find? fun v => match heldForm with
  | .implies (.atom i) _ => heldReads i v
  | _ => false).getD (.list [])

def toggled : Memo := heldForm.next (heldReads · onHold) (opened.same onHold) (heldForm.first (heldReads · opened))

/-- **A stutter keeps the bit.** Read as a change, `touch` would make the held state its own predecessor, and the property
that holds would be false. -/
theorem stutter_keeps : mem onHold (legal.steps idioms.base opened) = true ∧
    mem onHold (legal.steps idioms.base onHold) = true ∧ toggled.now = true ∧
    (heldForm.next (heldReads · onHold) true toggled).now = true ∧
    (heldForm.next (heldReads · onHold) false toggled).now = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def idiomsKept : Kept := kept% "history_idioms_clean_native.cert.json" "11.3"

def change (v : V) (f : List Memo → List Memo) : Kept → Kept
  | .past hs => .past (chain (hs.toList.map fun (w, ms) => (w, if w.same v then f ms else ms)))
  | x => x

/-- The certificate passes, and does not with the history that a stutter read as a change gives. -/
theorem stutter_as_change_refused : provesP idioms ⟨11, 3⟩ idiomsStates (change onHold id idiomsKept) = true ∧
    provesP idioms ⟨11, 3⟩ idiomsStates
      (change onHold (fun ms => heldForm.next (heldReads · onHold) false toggled :: ms) idiomsKept) = false ∧
    provesP idioms ⟨11, 3⟩ idiomsStates
      (change onHold (fun ms => ms.map (heldForm.next (heldReads · onHold) false)) idiomsKept) = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-! ## Any entry that is missing -/

def without (i : Nat) : Kept → Kept
  | .past hs => .past (chain (hs.toList.eraseIdx i))
  | .due d => .due { d with left := chain (d.left.toList.eraseIdx i) }

theorem dropped_state : ((List.range 4).all fun i =>
    !provesP reviewed ⟨3, 0⟩ reviewedStates (without i (kept% "signed_release_reviewed_release.cert.json" "3.0"))) = true :=
  kernel_rfl%

/-- A certificate proves the request that it is for: not another one of the model, nor one that is not there. -/
theorem other_request : provesP idioms ⟨11, 0⟩ idiomsStates idiomsKept = false ∧
    provesP idioms ⟨11, 4⟩ idiomsStates idiomsKept = false ∧ provesP idioms ⟨10, 3⟩ idiomsStates idiomsKept = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-! ## The bound of a deadline -/

def twoKept : Kept := kept% "lease_deadline_two_changes.cert.json" "2.0"

def bound (k : Nat) : Kept → Kept
  | .due d => .due { d with changes := k }
  | x => x

/-- **A certificate for 2 is none for 1**, with its own bound or with that of the source written over it. For the
source that says 2, one that says 1 or 3 is refused too. -/
theorem one_is_not_two : provesP two ⟨2, 0⟩ twoStates twoKept = true ∧
    provesP one ⟨2, 0⟩ twoStates twoKept = false ∧ provesP one ⟨2, 0⟩ twoStates (bound 1 twoKept) = false ∧
    provesP two ⟨2, 0⟩ twoStates (bound 1 twoKept) = false ∧ provesP two ⟨2, 0⟩ twoStates (bound 3 twoKept) = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- No certificate at all passes for 1. -/
theorem one_never (x : Kept) : provesP one ⟨2, 0⟩ twoStates x = false :=
  refusesP one_bound (closedP (all := twoStates) one_bound ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)) kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) one_fails

theorem dropped_change : ((List.range 3).all fun i => !provesP two ⟨2, 0⟩ twoStates (without i twoKept)) = true :=
  kernel_rfl%

/-- A certificate of one kind is none for the other. -/
theorem other_kind : provesP two ⟨2, 0⟩ twoStates idiomsKept = false ∧
    provesP idioms ⟨11, 3⟩ idiomsStates twoKept = false := ⟨kernel_rfl%, kernel_rfl%⟩

/-! ## Lassos that break nothing -/

/-- Requested three times, and then the two changes. -/
def patient : Loop V := ⟨[stage 0, stage 1, stage 1, stage 1, stage 2], stage 3, []⟩

/-- **Stutters cost nothing**: after four steps two changes have passed. So the bound 2 is kept on this behavior, and 1
is not. -/
theorem stutters_are_free : changed patient.run 1 2 = 0 ∧ changed patient.run 1 4 = 2 ∧
    ((List.range 7).all fun n => (List.range 7).all fun i => !brokenP two ⟨2, 0⟩ patient ⟨n, i⟩) = true ∧
    brokenP one ⟨2, 0⟩ patient ⟨1, 4⟩ = true := ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- Requested forever. -/
def waiting : Loop V := ⟨[stage 0], stage 1, []⟩

/-- It is a behavior of the model. It does not go on, so it misses no deadline. -/
theorem waiting_misses_nothing : one.older.fairly waiting = true ∧ goesOn one.base waiting = false ∧
    ((List.range 5).all fun n => (List.range 5).all fun i => !brokenP one ⟨2, 0⟩ waiting ⟨n, i⟩) = true :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

/-- A lasso must show it: enough places, from one where the deadline runs, on steps of the model. -/
theorem lasso_must_show : brokenP one ⟨2, 0⟩ oneLasso ⟨1, 2⟩ = true ∧ brokenP one ⟨2, 0⟩ oneLasso ⟨1, 1⟩ = false ∧
    brokenP one ⟨2, 0⟩ oneLasso ⟨0, 2⟩ = false ∧ brokenP one ⟨2, 0⟩ oneLasso ⟨1, 3⟩ = false ∧
    brokenP one ⟨2, 0⟩ ⟨[stage 0, stage 1], stage 3, []⟩ ⟨1, 1⟩ = false ∧
    brokenP unsigned ⟨3, 0⟩ slow ⟨3, 0⟩ = false ∧ brokenP unsigned ⟨3, 0⟩ fast ⟨2, 0⟩ = true ∧
    brokenP unsigned ⟨3, 0⟩ fast ⟨1, 0⟩ = false ∧ brokenP reviewed ⟨3, 0⟩ fast ⟨2, 0⟩ = false ∧
    brokenP unsigned ⟨3, 0⟩ ⟨[stage 1, stage 0, stage 2], stage 3, []⟩ ⟨3, 0⟩ = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%,
    kernel_rfl%⟩

/-- The lassos of the two small models are the ones that their sources describe. -/
theorem traces : oneLasso.states = [stage 0, stage 1, stage 2, stage 3] ∧
    unsignedLasso.states = [stage 0, stage 2, stage 3] := ⟨kernel_rfl%, kernel_rfl%⟩

/-! ## What stays as it was -/

/-- The older reader judges none of these properties, so no older verdict is about them. -/
theorem older_silent : idioms.older.judged.length = 0 ∧ (∀ scope ks, ⟨11, 0⟩ ∈ ks → ¬ SafeT history "clean_native" scope ks) ∧
    ∀ scope l, ¬ ViolationT history "clean_native" scope ⟨11, 0⟩ l :=
  ⟨kernel_rfl%, unjudged (boundT_of_boundP idioms_bound).1 (by decide +kernel)⟩

def listsExpect (g : Surface.Graph) (m : String) (i : Nat) : Bool :=
  match prepare g m with
  | .ok (p, _) => decide (("expect", i) ∈ StepStatementV11.uncovered p)
  | .error _ => false

theorem lists_expect : listsExpect lease "one_change" 3 = true := kernel_rfl%

/-- **No claim about `one_change` covers its `expect`**, whatever its outcome is. So none is `Full`. -/
theorem expect_stays {scope ks ps rs pending asked ts out}
    (h : Claim lease "one_change" scope ks ps rs pending asked ts out) : ("expect", 3) ∈ scope.omitted := by
  obtain ⟨plan, fs, d, _⟩ := h
  refine expect_retained d ?_
  have := lists_expect
  unfold listsExpect at this
  rw [d.below.prepared] at this
  exact of_decide_eq_true this

/-- No claim says that a refuted request holds. -/
theorem one_never_holds {scope ks ps rs pending asked ts hs ls} (mem : ⟨2, 0⟩ ∈ ls) :
    ¬ Claim lease "one_change" scope ks ps rs pending asked ts (.holds hs ls) :=
  fun h => claim_exclusive h mem one_claim

end F0.V11.PastControls
