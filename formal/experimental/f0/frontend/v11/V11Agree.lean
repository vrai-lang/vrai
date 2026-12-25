import V11Replay

/-!
# Agreement with v1.0

`embed` forgets the names in a v1.0 value. `Agrees` says that on everything v1.0 reaches, the
two canonical semantics take the same steps and report the same first failure. The theorems
below carry `Safe` both ways and `Violation` forward, so where `Agrees` is proved v1.1 cannot
contradict v1.0. It is proved per model, by a certificate, and not for all sources.
-/

namespace F0.V11
open SourceSem (Failure Res Val Vals)

mutual
def embed : Val → V
  | .bool b => .bool b
  | .int z => .int z
  | .atom _ i => .con i []
  | .ctor _ i vs => .con i (embedAll vs)
  | .set vs => .list (toSet (embedAll vs))
  | .map ks vs => .list (toSet ((embedAll ks).zipWith pairOf (embedAll vs)))
  | .seq vs => .list (embedAll vs)
  | .record _ _ vs => .con 0 (embedAll vs)
def embedAll : Vals → List V
  | .nil => []
  | .cons v vs => embed v :: embedAll vs
end

def Agree (c : F0.Canonical.Context) (p : Program) : Prop :=
  (∀ u, u ∈ p.starts ↔ ∃ v ∈ c.starts, embed v = u) ∧
  ∀ v, F0.Canonical.Reached c v →
    (∀ u, u ∈ p.edges (embed v) ↔ ∃ w ∈ c.edges v, embed w = u) ∧
    p.diagnostic (embed v) = c.diagnostic v

/-- Both versions load the model with one scope, and agree on all that v1.0 reaches. -/
def Agrees (g : Surface.Graph) (m : String) (scope : F0.Canonical.Coverage) : Prop :=
  ∃ c p, F0.Canonical.Bound g m scope c ∧ Bound g m scope p ∧ Agree c p

theorem Agree.reached {c p} (a : Agree c p) {v} (h : F0.Canonical.Reached c v) :
    Reached p (embed v) := by
  induction h with
  | start h => exact .start ((a.1 _).mpr ⟨_, h, rfl⟩)
  | step r e ih => exact .step ih (((a.2 _ r).1 _).mpr ⟨_, e, rfl⟩)

theorem Agree.covered {c p} (a : Agree c p) {u} (h : Reached p u) :
    ∃ v, F0.Canonical.Reached c v ∧ embed v = u := by
  induction h with
  | start h => obtain ⟨v, hv, e⟩ := (a.1 _).mp h; exact ⟨v, .start hv, e⟩
  | step _ e ih =>
    obtain ⟨v, r, rfl⟩ := ih
    obtain ⟨w, hw, e⟩ := ((a.2 v r).1 _).mp e
    exact ⟨w, .step r hw, e⟩

theorem Agrees.safe_iff {g m scope} (a : Agrees g m scope) :
    F0.Canonical.Safe g m scope ↔ Safe g m scope := by
  obtain ⟨c, p, hc, hp, a⟩ := a
  constructor
  · rintro ⟨d, hd, s⟩
    cases Except.ok.inj (hd.1.symm.trans hc.1)
    refine ⟨p, hp, fun u hu => ?_⟩
    obtain ⟨v, r, rfl⟩ := a.covered hu
    rw [(a.2 v r).2]
    exact s v r
  · rintro ⟨q, hq, s⟩
    cases Except.ok.inj (hq.1.symm.trans hp.1)
    refine ⟨c, hc, fun v r => ?_⟩
    rw [← (a.2 v r).2]
    exact s _ (a.reached r)

theorem Canonical.path_reached {c : F0.Canonical.Context} :
    ∀ {tr v}, c.path tr → v ∈ tr → F0.Canonical.Reached c v
  | [w], v, h, m => by cases List.mem_singleton.mp m; exact .start h
  | w :: x :: rest, v, h, m => by
    have tail := fun {y} (k : y ∈ x :: rest) => Canonical.path_reached h.1 k
    rcases List.mem_cons.mp m with rfl | m
    · exact .step (tail (by simp)) h.2
    · exact tail m

theorem Agree.path {c p} (a : Agree c p) : ∀ {tr}, c.path tr → p.path (tr.map embed)
  | [v], h => (a.1 _).mpr ⟨v, h, rfl⟩
  | w :: v :: rest, h =>
    ⟨a.path h.1, ((a.2 v (Canonical.path_reached h.1 (by simp))).1 _).mpr ⟨w, h.2, rfl⟩⟩

/-- A v1.0 violation is a v1.1 violation, along the same trace and with the same failure. -/
theorem Agrees.violation {g m scope tr f} (a : Agrees g m scope)
    (h : F0.Canonical.Violation g m scope tr f) : Violation g m scope (tr.map embed) f := by
  obtain ⟨c, p, hc, hp, a⟩ := a
  obtain ⟨d, hd, v⟩ := h
  cases Except.ok.inj (hd.1.symm.trans hc.1)
  refine ⟨p, hp, ?_⟩
  cases tr with
  | nil => exact v
  | cons w rest =>
    have r := fun {x} (k : x ∈ w :: rest) => Canonical.path_reached v.1 k
    refine ⟨a.path v.1, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [(a.2 y (r (List.mem_cons_of_mem _ hy))).2]
      exact v.2.1 y hy
    · rw [(a.2 w (r (by simp))).2]
      exact v.2.2

/-! ## The certificate: v1.0 states in a tree, each beside its embedding -/

inductive Old where
  | leaf
  | node (l : Old) (v : Val) (key : V) (r : Old)
  deriving Inhabited

/-- The key only steers the search. The hit compares whole v1.0 values. -/
def Old.has (v : Val) (key : V) : Old → Bool
  | .leaf => false
  | .node l w k r => match V.cmp key k with
    | .lt => l.has v key
    | .eq => decide (v = w)
    | .gt => r.has v key

def Old.Mem (v : Val) : Old → Prop
  | .leaf => False
  | .node l w _ r => l.Mem v ∨ v = w ∨ r.Mem v

theorem Old.mem_of_has {v k} : ∀ {t : Old}, t.has v k = true → t.Mem v
  | .node l w _ r, h => by
    unfold Old.has at h
    split at h
    · exact .inl (mem_of_has h)
    · exact .inr (.inl (of_decide_eq_true h))
    · exact .inr (.inr (mem_of_has h))

/-- Both ways round, as sets: neither version has a successor that the other lacks. -/
def matched (all : Old) (ws : List Val) (us : List V) : Bool :=
  let ks := ws.map embed
  (ws.zip ks).all (fun (w, k) => all.has w k && mem k us) && us.all (mem · ks)

def agreeAt (c : F0.Canonical.Context) (p : Program) (all : Old) (v : Val) : Bool :=
  match p.look (embed v) with
  | .ok (us, f) => decide (c.diagnostic v = .ok f) && matched all (c.edges v) us
  | _ => false

def agreeIn (c : F0.Canonical.Context) (p : Program) (all : Old) : Old → Bool
  | .leaf => true
  | .node l v _ r => agreeIn c p all l && (agreeAt c p all v && agreeIn c p all r)

/-- Checks one subtree. The v1.0 context is read from the graph each time. -/
def agreeOn (g : Surface.Graph) (m : String) (p : Program) (all t : Old) : Bool :=
  match F0.Canonical.read g m with
  | .ok c => agreeIn c p all t
  | .error _ => false

def agreeStart (g : Surface.Graph) (m : String) (p : Program) (all : Old) : Bool :=
  match F0.Canonical.read g m with
  | .ok c => matched all c.starts p.starts
  | .error _ => false

theorem agreeOn_node {g m p all l v k r} (a : agreeOn g m p all l = true)
    (b : agreeOn g m p all (.node .leaf v k .leaf) = true) (c : agreeOn g m p all r = true) :
    agreeOn g m p all (.node l v k r) = true := by
  unfold agreeOn at *
  cases h : F0.Canonical.read g m with
  | error e => rw [h] at a; cases a
  | ok d =>
    simp only [h, agreeIn, Bool.true_and, Bool.and_true] at a b c ⊢
    simp only [a, b, c, Bool.and_self]

theorem matched_sound {all ws us} (h : matched all ws us = true) :
    (∀ w ∈ ws, all.Mem w) ∧ ∀ u, u ∈ us ↔ ∃ w ∈ ws, embed w = u := by
  simp only [matched, Bool.and_eq_true, List.all_eq_true] at h
  have pairs : ∀ w ∈ ws, (w, embed w) ∈ ws.zip (ws.map embed) := by
    clear h
    induction ws with
    | nil => simp
    | cons x xs ih =>
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · simp
      · exact List.mem_cons_of_mem _ (ih w hw)
  refine ⟨fun w hw => Old.mem_of_has (h.1 _ (pairs w hw)).1, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · obtain ⟨w, hw, e⟩ := List.mem_map.mp (mem_iff.mp (h.2 u hu))
    exact ⟨w, hw, e⟩
  · rintro ⟨w, hw, rfl⟩
    exact mem_iff.mp (h.1 _ (pairs w hw)).2

theorem agreeIn_at {c p all v} : ∀ {t : Old}, agreeIn c p all t = true → t.Mem v →
    agreeAt c p all v = true
  | .node l w k r, h, m => by
    simp only [agreeIn, Bool.and_eq_true] at h
    rcases m with m | rfl | m
    · exact agreeIn_at (t := l) h.1 m
    · exact h.2.1
    · exact agreeIn_at (t := r) h.2.2 m

theorem agrees {g m p all} (bound : read g m = .ok p)
    (scope : (match F0.Canonical.read g m with
      | .ok c => decide (c.coverage = p.scope) | _ => false) = true)
    (starts : agreeStart g m p all = true) (body : agreeOn g m p all all = true) :
    Agrees g m p.scope := by
  unfold agreeStart at starts
  unfold agreeOn at body
  cases hc : F0.Canonical.read g m with
  | error e => rw [hc] at starts; cases starts
  | ok c =>
    rw [hc] at starts body scope
    refine ⟨c, p, ⟨hc, of_decide_eq_true scope⟩, ⟨bound, rfl⟩, (matched_sound starts).2, ?_⟩
    have at_ : ∀ v, all.Mem v →
        (∀ w ∈ c.edges v, all.Mem w) ∧
        (∀ u, u ∈ p.edges (embed v) ↔ ∃ w ∈ c.edges v, embed w = u) ∧
        p.diagnostic (embed v) = c.diagnostic v := by
      intro v hv
      have h := agreeIn_at body hv
      unfold agreeAt at h
      split at h
      · rename_i us f e
        simp only [Bool.and_eq_true] at h
        have k := matched_sound h.2
        refine ⟨k.1, fun u => ?_, ?_⟩
        · simp only [Program.edges, e, mem_dedup]; exact k.2 u
        · simp only [Program.diagnostic, e]; exact (of_decide_eq_true h.1).symm
      · cases h
    have inside : ∀ v, F0.Canonical.Reached c v → all.Mem v := by
      intro v h
      induction h with
      | start h => exact (matched_sound starts).1 _ h
      | step _ e ih => exact (at_ _ ih).1 _ e
    exact fun v h => (at_ v (inside v h)).2

end F0.V11
