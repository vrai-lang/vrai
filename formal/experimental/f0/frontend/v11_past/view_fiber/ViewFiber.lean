import V11Replay

/-!
Finite view certificates for an already supplied program and key function.
The concrete list may overapproximate reachability. Representatives need
only cover the starts and be closed under successor keys. The candidate
lists, including their order, are untrusted.
-/

namespace F0.V11.ViewFiber
open SourceSem (Res Failure)

abbrev Key := V → Res V

def sameValue (a b : Res V) : Bool :=
  match a, b with
  | .ok x, .ok y => x.same y
  | _, _ => false

theorem sameValue_eq {a b : Res V} (h : sameValue a b = true) : a = b := by
  cases a <;> cases b <;> simp [sameValue, same_iff] at h
  exact congrArg Res.ok h

def represented (key : Key) (rs : List V) (k : Res V) : Bool :=
  rs.any fun r => sameValue k (key r)

def includesKeys (key : Key) (rs ws : List V) : Bool :=
  ws.all fun w => represented key rs (key w)

def containsAll (xs ys : List V) : Bool := ys.all fun y => mem y xs

-- A gap in look must fail even on a singleton class with no outgoing edges.
def closedAt (p : Program) (key : Key) (xs : List V) (v : V) : Bool :=
  match key v, p.look v with
  | .ok _, .ok (ws, _) => containsAll xs ws
  | _, _ => false

-- Quantify over ordered pairs. Each direction checks inclusion, so neither
-- duplicate edges nor their enumeration order affect the comparison.
def withinClass (key : Key) (xs : List V) (test : V → V → Bool) : Bool :=
  xs.all fun v => xs.all fun r =>
    if sameValue (key v) (key r) then test v r else true

def agrees (p : Program) (key : Key) (v r : V) : Bool :=
  match p.look v, p.look r with
  | .ok (ws, f), .ok (us, g) => decide (f = g) && includesKeys key us ws
  | _, _ => false

def valid (p : Program) (key : Key) (xs : List V) : Bool :=
  containsAll xs p.starts && xs.all (closedAt p key xs) &&
    withinClass key xs (agrees p key)

def cleanRep (p : Program) (key : Key) (rs : List V) (r : V) : Bool :=
  match p.look r with
  | .ok (us, none) => includesKeys key rs us
  | _ => false

def checkSafe (p : Program) (key : Key) (xs rs : List V) : Bool :=
  valid p key xs && containsAll xs rs && includesKeys key rs p.starts &&
    rs.all (cleanRep p key rs)

variable {p : Program} {key : Key} {xs rs : List V} {v r w : V}

theorem containsAll_mem {ys : List V} (h : containsAll xs ys = true) (m : v ∈ ys) :
    v ∈ xs := by
  unfold containsAll at h
  exact mem_iff.mp (List.all_eq_true.mp h v m)

theorem closedAt_step (h : closedAt p key xs v = true) (e : w ∈ p.edges v) :
    w ∈ xs := by
  unfold closedAt at h
  split at h
  · rename_i look
    simp only [Program.edges, look, mem_dedup] at e
    exact containsAll_mem h e
  · cases h

theorem class_agrees (h : withinClass key xs (agrees p key) = true)
    (hv : v ∈ xs) (hr : r ∈ xs) (k : sameValue (key v) (key r) = true) :
    agrees p key v r = true := by
  unfold withinClass at h
  have pair := List.all_eq_true.mp (List.all_eq_true.mp h v hv) r hr
  rw [ite_eq_left k] at pair
  exact pair

/-- A clean representative transfers its diagnostic and covers the key
of every concrete successor, via an actual successor of the representative. -/
theorem transfer (a : agrees p key v r = true) (c : cleanRep p key rs r = true) :
    p.diagnostic v = .ok none ∧
    ∀ u ∈ p.edges v, represented key rs (key u) = true := by
  unfold agrees at a
  split at a
  · rename_i ws f us g lv lr
    simp only [Bool.and_eq_true, decide_eq_true_eq, includesKeys, List.all_eq_true,
      represented, List.any_eq_true] at a
    unfold cleanRep at c
    rw [lr] at c
    cases g with
    | some _ => cases c
    | none =>
      constructor
      · simp only [Program.diagnostic, lv, a.1]
      · intro u edge
        simp only [Program.edges, lv, mem_dedup] at edge
        obtain ⟨t, ht, eq⟩ := a.2 u edge
        rw [sameValue_eq eq]
        have nextKeys : includesKeys key rs us = true := c
        unfold includesKeys at nextKeys
        exact List.all_eq_true.mp nextKeys t ht
  · cases a

theorem checkSafe_sound (h : checkSafe p key xs rs = true) : p.Safe := by
  simp only [checkSafe, valid, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨starts, closed⟩, pairs⟩, subset⟩, initial⟩, reps⟩ := h
  have atRep : ∀ x ∈ xs, represented key rs (key x) = true →
      p.diagnostic x = .ok none ∧
      ∀ u ∈ p.edges x, represented key rs (key u) = true := by
    intro x hx seen
    unfold represented at seen
    obtain ⟨y, hy, k⟩ := List.any_eq_true.mp seen
    exact transfer (class_agrees pairs hx (containsAll_mem subset hy) k)
      (List.all_eq_true.mp reps y hy)
  unfold includesKeys at initial
  have covered : ∀ x, Reached p x → x ∈ xs ∧ represented key rs (key x) = true := by
    intro x reach
    induction reach with
    | start m => exact ⟨containsAll_mem starts m, List.all_eq_true.mp initial _ m⟩
    | step _ e ih =>
      exact ⟨closedAt_step (List.all_eq_true.mp closed _ ih.1) e,
             (atRep _ ih.1 ih.2).2 _ e⟩
  intro x reach
  have hx := covered x reach
  exact (atRep x hx.1 hx.2).1

-- A refutation needs no global quotient. Demand a concrete lift of the
-- entire forward key trace. Replay consumes last-state-first witnesses.
def aligned (key : Key) : List V → List V → Bool
  | [], [] => true
  | k :: ks, x :: tr => sameValue (key x) (.ok k) && aligned key ks tr
  | _, _ => false

def checkFailure (p : Program) (key : Key) (ks tr : List V) (f : Failure) : Bool :=
  aligned key ks tr && broken p tr.reverse f

theorem aligned_sound : ∀ {ks tr : List V}, aligned key ks tr = true →
    tr.map key = ks.map Res.ok
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: ks, _ :: tr, h => by
    simp only [aligned, Bool.and_eq_true] at h
    simp only [List.map_cons, sameValue_eq h.1, aligned_sound (ks := ks) (tr := tr) h.2]

theorem checkFailure_sound {ks tr : List V} {f : Failure}
    (h : checkFailure p key ks tr f = true) :
    tr.map key = ks.map Res.ok ∧ p.Violation tr.reverse f := by
  simp only [checkFailure, Bool.and_eq_true] at h
  exact ⟨aligned_sound h.1, broken_sound h.2⟩

end F0.V11.ViewFiber
