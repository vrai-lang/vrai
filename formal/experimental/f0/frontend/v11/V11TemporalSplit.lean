import V11TemporalCert

/-!
# A temporal property, one state at a time

`proves` of `V11TemporalCert` is one check about a whole product. The kernel computes the list of all its arcs,
compares it with the one in the certificate, and filters it again at every component, so the memory grows with the
product. The same proof is checked here arc by arc: `Empty.fine` asks of one arc what `Empty.check` asks of a list.
Then every condition is about one state and what it steps to, and a table can be checked in slices:

- `goesOn`: the state has a way to a fair loop;
- `passes`: the atoms and the fairness have a meaning there, and each arc of the product from there leads to a node
  and breaks no rule of the proof of emptiness.

`judged_each` has the conclusion of `proves_sound`. No statement depends on this file.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)

/-! ## Emptiness, one arc at a time -/

/-- Does the proof let this arc be there? `Empty.check` asks the same of a whole list. -/
def Empty.fine (cs : List Cond) : Empty → Arc → Bool
  | .done, _ => false
  | .often c, a => decide (.often c ∈ cs) && !a.has c
  | .strong i t rest, a => decide (.strong i t ∈ cs) && (!a.has t && (!a.has i || rest.fine cs a))
  | .split n low high, a =>
    match Nat.blt a.src n with
    | true => Nat.blt a.dst n && low.fine cs a
    | false => Nat.blt a.dst n || high.fine cs a

theorem Empty.fine_sound {cs} {e : Nat → Arc} (joined : ∀ n, (e n).dst = (e (n + 1)).src)
    (met : ∀ c ∈ cs, c.Met e) : ∀ {p : Empty} (n : Nat), ¬ ∀ m, n ≤ m → p.fine cs (e m) = true
  | .done, n, stays => by
    have := stays n (Nat.le_refl _)
    simp [Empty.fine] at this
  | .often c, n, stays => by
    simp only [Empty.fine, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at stays
    obtain ⟨m, le, yes⟩ := met _ (stays n (Nat.le_refl _)).1 n
    have := (stays m le).2
    rw [yes] at this
    cases this
  | .strong i t rest, n, stays => by
    simp only [Empty.fine, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true] at stays
    rcases met _ (stays n (Nat.le_refl _)).1 with ⟨k, idle⟩ | took
    · refine Empty.fine_sound joined met (p := rest) (max n k) fun m le => ?_
      rcases (stays m (by omega)).2.2 with no | yes
      · have := idle m (by omega)
        rw [no] at this
        cases this
      · exact yes
    · obtain ⟨m, le, yes⟩ := took n
      have := (stays m le).2.1
      rw [yes] at this
      cases this
  | .split cut low high, n, stays => by
    by_cases down : ∃ k, n ≤ k ∧ Nat.blt (e k).src cut = true
    · obtain ⟨k, le, below⟩ := down
      have here : ∀ m, n ≤ m → Nat.blt (e m).src cut = true →
          Nat.blt (e m).dst cut = true ∧ low.fine cs (e m) = true := by
        intro m le yes
        have := stays m le
        simpa only [Empty.fine, yes, Bool.and_eq_true] using this
      have all : ∀ i, Nat.blt (e (k + i)).src cut = true := by
        intro i
        induction i with
        | zero => exact below
        | succ i ih =>
          have := (here (k + i) (by omega) ih).1
          rw [joined] at this
          exact this
      refine Empty.fine_sound joined met (p := low) k fun m le' => ?_
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le'
      exact (here _ (by omega) (all i)).2
    · have above : ∀ m, n ≤ m → Nat.blt (e m).src cut = false := fun m le =>
        Bool.not_eq_true _ |>.mp fun yes => down ⟨m, le, yes⟩
      refine Empty.fine_sound joined met (p := high) n fun m le => ?_
      have := stays m le
      simp only [Empty.fine, above m le, Bool.or_eq_true] at this
      rcases this with no | yes
      · have up := above (m + 1) (by omega)
        rw [← joined, no] at up
        cases up
      · exact yes

/-! ## The product, one state at a time -/

/-- Every arc from the node `bs` at `v`, whose number is `i`, to a node at `w` leads to a node and is one that the
proof lets be there. `there` has the nodes at `w`. -/
def Product.onward (x : Product) (f : Fairness) (p : Empty) (v w : V)
    (there : List (List Bool × Nat)) (bs : List Bool) (i : Nat) : Bool :=
  (vectors x.bodies.length).all fun cs =>
    !(carries (x.values · v) x.bodies bs cs && viable (x.values · w) x.bodies cs) ||
    match numberOf cs there with
    | .some k => p.fine x.conds ⟨i, k, x.marksFor f v bs w⟩
    | .none => false

/-- Pass the common context directly so that steps and fairness marks reduce
once across products. For every suffix product of `c`, its context is `c` by definition. -/
def Product.tightWith (x : Product) (c : TemporalContext) (ns : Nodes) (p : Empty) (v : V)
    (steps : List V := legal.steps c.base v) : Bool :=
  match ns.find v with
  | .none => true
  | .some rows => (v :: steps).all fun w =>
    rows.all fun r => x.onward c.fairness p v w ((ns.find w).getD []) r.1 r.2

/-- The same for every node at `v` and every state that may come next. -/
def Product.tight (x : Product) (ns : Nodes) (p : Empty) (v : V)
    (steps : List V := legal.steps x.context.base v) : Bool :=
  x.tightWith x.context ns p v steps

/-- **No fair run goes through the product**, by what each of its states passes. -/
theorem Product.none_each {x : Product} {ns p} {P : Nat → V → Prop} {σ : Nat → V} {next : V → List V}
    (same : ∀ i v, x.values i v = true ↔ P i v) (closed : ∀ p ∈ x.bodies, ∀ q ∈ p.bodies, q ∈ x.bodies)
    (tight : ∀ n, x.tight ns p (σ n) (next (σ n)) = true)
    (runs : ∀ n, σ (n + 1) = σ n ∨ σ (n + 1) ∈ next (σ n)) (fair : x.context.fairness.Fair σ)
    {start : Nat} (first : (ns.number (σ start) (truths P σ x.bodies start)).isSome = true) : False := by
  have step : ∀ n i, ns.number (σ n) (truths P σ x.bodies n) = some i →
      ∃ k, ns.number (σ (n + 1)) (truths P σ x.bodies (n + 1)) = some k ∧
        p.fine x.conds ⟨i, k, x.marks (σ n) (truths P σ x.bodies n) (σ (n + 1))⟩ = true := by
    intro n i here
    obtain ⟨rows, found, row⟩ := Option.bind_eq_some_iff.mp here
    have there_ : σ (n + 1) ∈ σ n :: next (σ n) := List.mem_cons.mpr (runs n)
    have all := tight n
    simp only [Product.tight, Product.tightWith, found] at all
    have one := List.all_eq_true.mp (List.all_eq_true.mp all _ there_) _ (numberOf_mem row)
    have guess : truths P σ x.bodies (n + 1) ∈ vectors x.bodies.length := by
      have := @mem_vectors (truths P σ x.bodies (n + 1))
      rwa [show (truths P σ x.bodies (n + 1)).length = x.bodies.length by simp [truths]] at this
    have at_ := List.all_eq_true.mp one _ guess
    simp only [carries_truths same closed, viable_truths same closed, Bool.and_self, Bool.not_true,
      Bool.false_or] at at_
    split at at_
    · rename_i k number
      refine ⟨k, ?_, at_⟩
      cases there : ns.find (σ (n + 1)) with
      | none => rw [there] at number; cases number
      | some rows' =>
        rw [there] at number
        exact Option.bind_eq_some_iff.mpr ⟨rows', there, number⟩
    · cases at_
  have inside : ∀ n, start ≤ n → ∃ i, ns.number (σ n) (truths P σ x.bodies n) = some i := by
    intro n le
    induction le with
    | refl => exact Option.isSome_iff_exists.mp first
    | step le ih =>
      rename_i n
      obtain ⟨i, here⟩ := ih
      obtain ⟨k, there, _⟩ := step n i here
      exact ⟨k, there⟩
  let at_ := fun n => ((ns.number (σ n) (truths P σ x.bodies n)).getD 0)
  have place : ∀ n, start ≤ n → ns.number (σ n) (truths P σ x.bodies n) = some (at_ n) := by
    intro n le
    obtain ⟨i, e⟩ := inside n le
    simp only [at_, e, Option.getD_some]
  let e : Nat → Arc := fun n => ⟨at_ n, at_ (n + 1), x.marks (σ n) (truths P σ x.bodies n) (σ (n + 1))⟩
  refine Empty.fine_sound (cs := x.conds) (e := e) (fun n => rfl) ?_ (p := p) start fun m le => ?_
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact fair_met (n := 0) fair (fun m c h => List.mem_append_left _ h) c hc
    · exact body_met same closed (fun _ h => h) (fun m c h => List.mem_append_right _ h) c hc
  · obtain ⟨k, there, fine⟩ := step m _ (place m le)
    rw [place _ (Nat.le.step le)] at there
    cases there
    exact fine

/-! ## Every condition as one about a state -/

/-- The state has a way to a fair loop. -/
def TemporalContext.goesOnWith (c : TemporalContext) (ways : Map Way) (v : V) (steps : List V) : Bool :=
  match ways.find v with
  | some y => leads c ways v y steps
  | none => false

def TemporalContext.goesOn (c : TemporalContext) (ways : Map Way) (v : V) : Bool :=
  c.goesOnWith ways v (legal.steps c.base v)

/-- A product for a formula over the original property's atoms. -/
def TemporalContext.forFormula (c : TemporalContext) (j : JudgedT) (f : Plain) : Product :=
  ⟨c, j.reads, f.bodies⟩

/-- With an outer always, a second certificate can start the inner product at every reachable state.
    A non-universal formula cannot use this certificate. -/
def TemporalContext.startsFor (c : TemporalContext) (j : JudgedT) (ns : Nodes) (suffix : Bool) : Bool :=
  if suffix then j.form.plain matches .always _ else (c.product j).begins ns j.form.plain

def TemporalContext.passesWith (c : TemporalContext) (j : JudgedT) (ns : Nodes) (p : Empty) (suffix : Bool)
    (v : V) (steps : List V) : Bool :=
  c.answered j v && if suffix then
    match j.form.plain with
    | .always f => (c.forFormula j f).beginsAt ns f v && (c.forFormula j f).tight ns p v steps
    | _ => false
  else (c.product j).tight ns p v steps

def TemporalContext.passes (c : TemporalContext) (j : JudgedT) (ns : Nodes) (p : Empty) (suffix : Bool)
    (v : V) : Bool :=
  c.passesWith j ns p suffix v (legal.steps c.base v)

theorem goes_on_sound {c : TemporalContext} {ways} (h : ∀ v, Reached c.base v → c.goesOn ways v = true) :
    ∀ n v y, Reached c.base v → ways.find v = some y → y.left ≤ n → c.Continues v := by
  intro n
  induction n with
  | zero =>
    intro v y r found le
    have k := h v r
    simp only [TemporalContext.goesOn, TemporalContext.goesOnWith, found] at k
    cases y with
    | loop l =>
      simp only [leads, Bool.and_eq_true] at k
      obtain ⟨⟨none, head⟩, fair⟩ := k
      obtain ⟨runs, fair⟩ := TemporalContext.fairly_sound fair
      refine ⟨l.run, ?_, runs, fair⟩
      rw [Loop.run, List.isEmpty_iff.mp none, ← same_iff.mp head]
      simp [Loop.after]
    | step m w =>
      simp only [leads, Bool.and_eq_true] at k
      have k := k.2
      split at k
      · have := Nat.blt_eq.mp k
        simp only [Way.left] at le
        omega
      · cases k
  | succ n ih =>
    intro v y r found le
    cases y with
    | loop l => exact ih v _ r found (Nat.zero_le _)
    | step m w =>
      have k := h v r
      simp only [TemporalContext.goesOn, TemporalContext.goesOnWith, found, leads, Bool.and_eq_true] at k
      obtain ⟨go, k⟩ := k
      split at k
      · rename_i z next
        have := Nat.blt_eq.mp k
        simp only [Way.left] at le
        exact (ih w z (r.step (mem_steps go)) next (by omega)).before (.inr (mem_steps go))
      · cases k

theorem behaves_reached {p : Program} {σ : Nat → V} (h : p.Behaves σ) : ∀ n, Reached p (σ n)
  | 0 => .start h.1
  | n + 1 => by
    rcases h.2 n with stays | goes
    · exact stays ▸ behaves_reached h n
    · exact (behaves_reached h n).step goes

/-- Check the product on the same steps as the run, with implicit stutters. -/
theorem sat_each_by {c : TemporalContext} {j : JudgedT} {ns p start} {σ : Nat → V} {f : Plain} {next : V → List V}
    (runs : ∀ n, σ (n + 1) = σ n ∨ σ (n + 1) ∈ next (σ n)) (fair : c.fairness.Fair σ)
    (first : (c.forFormula j f).beginsAt ns f (σ start) = true)
    (tight : ∀ n, (c.forFormula j f).tight ns p (σ n) (next (σ n)) = true) :
    f.Sat (fun i v => j.truth i v = .ok true) σ start := by
  classical
  refine Decidable.byContradiction fun no => ?_
  let x := c.forFormula j f
  have same : ∀ i v, x.values i v = true ↔ j.truth i v = .ok true := fun i v => JudgedT.reads_iff
  have closed : ∀ a ∈ x.bodies, ∀ q ∈ a.bodies, q ∈ x.bodies := fun a ha => Plain.bodies_closed ha
  refine Product.none_each (start := start) same closed tight runs fair ?_
  have all := List.all_eq_true.mp first _
    (show truths (fun i v => j.truth i v = .ok true) σ x.bodies start ∈ vectors x.bodies.length by
      have := @mem_vectors (truths (fun i v => j.truth i v = .ok true) σ x.bodies start)
      simpa only [truths, List.length_map] using this)
  have value := value_truths (n := start) (σ := σ) same (f := f) (ps := x.bodies) fun _ h => h
  rw [viable_truths same closed, value] at all
  simpa [no] using all

/-- Exclude a counterexample starting at any position of the original fair behavior. -/
theorem sat_each {c : TemporalContext} {j : JudgedT} {ns p σ start} {f : Plain}
    (behaves : c.base.Behaves σ) (fair : c.fairness.Fair σ)
    (first : (c.forFormula j f).beginsAt ns f (σ start) = true)
    (tight : ∀ v, Reached c.base v → (c.forFormula j f).tight ns p v = true) :
    f.Sat (fun i v => j.truth i v = .ok true) σ start :=
  sat_each_by (next := legal.steps c.base) (fun n => (behaves.2 n).imp id mem_steps_iff.mpr)
    fair first (fun n => tight _ (behaves_reached behaves n))

/-! ## Slices -/

/-- `good` holds at every state of the table. -/
def EachState (good : V → Bool) (t : Tree) : Prop := t.every good = true

theorem EachState.node {good l v r} (a : EachState good l) (b : good v = true) (c : EachState good r) :
    EachState good (.node l v r) := by
  simp only [EachState, Tree.every] at *
  simp only [a, b, c, Bool.and_self]

/-- **The property at `k` holds**, by one check at each state of a table that has every reachable one. -/
theorem judged_each {c : TemporalContext} {k j all ways ns p} (suffix : Bool) (at_ : c.at_ k = some j)
    (reached : ∀ v, Reached c.base v → all.Mem v) (on : EachState (c.goesOn ways) all)
    (each : EachState (c.passes j ns p suffix) all) (first : c.startsFor j ns suffix = true) :
    ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j := by
  have on : ∀ v, Reached c.base v → c.goesOn ways v = true := fun v r => Tree.every_mem on (reached v r)
  have checks := fun v (r : Reached c.base v) => Bool.and_eq_true_iff.mp
    (show c.passes j ns p suffix v = true from Tree.every_mem each (reached v r))
  refine holdsAt at_ ⟨fun v r => TemporalContext.answered_iff.mp (checks v r).1, fun v r => ?_, ?_⟩
  · have here := on v r
    cases found : ways.find v with
    | none => simp [TemporalContext.goesOn, TemporalContext.goesOnWith, found] at here
    | some y => exact goes_on_sound on _ v y r found (Nat.le_refl _)
  · intro σ behaves fair
    apply Form.plain_sat.mp
    cases suffix with
    | false =>
      exact sat_each (j := j) (ns := ns) (p := p) behaves fair (List.all_eq_true.mp
        (show (c.product j).begins ns j.form.plain = true from first) _ behaves.1) fun v r => (checks v r).2
    | true =>
      simp only [TemporalContext.startsFor, ↓reduceIte] at first
      split at first <;> try contradiction
      rename_i f eq
      rw [eq, Plain.Sat]
      have parts : ∀ v, Reached c.base v →
          (c.forFormula j f).beginsAt ns f v = true ∧ (c.forFormula j f).tight ns p v = true := by
        intro v r
        have h := (checks v r).2
        simp only [eq, ↓reduceIte, Bool.and_eq_true] at h
        exact h
      exact fun n _ => sat_each behaves fair (parts _ (behaves.reached n)).1 fun v r => (parts v r).2

/-- **Safe, and one more property holds.** -/
theorem holdsT_each {g : Graph} {m : String} {scope : Coverage} {c ks k} (bound : BoundT g m scope c)
    (older : SafeT g m scope ks) (h : ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j) : SafeT g m scope (k :: ks) := by
  obtain ⟨d, b, safe, holds⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact h
  · exact holds i mem

end F0.V11
