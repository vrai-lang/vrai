import V11TemporalFast
import V11StepFast

/-!
# A temporal property checked state by state (scratch, for a measurement)

`proves` of `V11TemporalCert` is one check: the kernel computes every arc of the product as one list, compares it
with a list in the certificate, and filters that list again at every component. Here each arc is held against the
proof of emptiness alone (`Empty.fine`), so every condition is about one state and what it steps to. A theorem
about a table then follows from theorems about its slices, as for the states themselves.

The certificate is the same, without its list of arcs. No statement depends on this file.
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

theorem Empty.sound_fine {cs} {e : Nat → Arc} (joined : ∀ n, (e n).dst = (e (n + 1)).src)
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
    · refine Empty.sound_fine joined met (p := rest) (max n k) fun m le => ?_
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
      refine Empty.sound_fine joined met (p := low) k fun m le' => ?_
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le'
      exact (here _ (by omega) (all i)).2
    · have above : ∀ m, n ≤ m → Nat.blt (e m).src cut = false := fun m le =>
        Bool.not_eq_true _ |>.mp fun yes => down ⟨m, le, yes⟩
      refine Empty.sound_fine joined met (p := high) n fun m le => ?_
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
def Product.onward (x : Product) (p : Empty) (v w : V) (there : List (List Bool × Nat)) (bs : List Bool) (i : Nat) :
    Bool :=
  (vectors x.bodies.length).all fun cs =>
    !(carries (x.values · v) x.bodies bs cs && viable (x.values · w) x.bodies cs) ||
    match numberOf cs there with
    | .some k => p.fine x.conds ⟨i, k, x.marks v bs w⟩
    | .none => false

/-- The same for every node at `v` and every state that may come next. -/
def Product.tight (x : Product) (ns : Nodes) (p : Empty) (v : V) : Bool :=
  match ns.find v with
  | .none => true
  | .some rows => (v :: legal.steps x.context.base v).all fun w =>
    rows.all fun r => x.onward p v w ((ns.find w).getD []) r.1 r.2

/-- **No fair run goes through the product**, by what each of its states passes. -/
theorem Product.none_of {x : Product} {ns p} {P : Nat → V → Prop} {σ : Nat → V}
    (same : ∀ i v, x.values i v = true ↔ P i v) (closed : ∀ p ∈ x.bodies, ∀ q ∈ p.bodies, q ∈ x.bodies)
    (tight : ∀ n, x.tight ns p (σ n) = true)
    (runs : x.context.base.Runs σ) (fair : x.context.fairness.Fair σ)
    (first : (ns.number (σ 0) (truths P σ x.bodies 0)).isSome = true) : False := by
  have step : ∀ n i, ns.number (σ n) (truths P σ x.bodies n) = some i →
      ∃ k, ns.number (σ (n + 1)) (truths P σ x.bodies (n + 1)) = some k ∧
        p.fine x.conds ⟨i, k, x.marks (σ n) (truths P σ x.bodies n) (σ (n + 1))⟩ = true := by
    intro n i here
    obtain ⟨rows, found, row⟩ := Option.bind_eq_some_iff.mp here
    have next : σ (n + 1) ∈ σ n :: legal.steps x.context.base (σ n) := by
      rcases runs n with stays | goes
      · exact stays ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_steps_iff.mpr goes)
    have all := tight n
    simp only [Product.tight, found] at all
    have one := List.all_eq_true.mp (List.all_eq_true.mp all _ next) _ (numberOf_mem row)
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
  have inside : ∀ n, ∃ i, ns.number (σ n) (truths P σ x.bodies n) = some i := by
    intro n
    induction n with
    | zero => exact Option.isSome_iff_exists.mp first
    | succ n ih =>
      obtain ⟨i, here⟩ := ih
      obtain ⟨k, there, _⟩ := step n i here
      exact ⟨k, there⟩
  let at_ := fun n => ((ns.number (σ n) (truths P σ x.bodies n)).getD 0)
  have place : ∀ n, ns.number (σ n) (truths P σ x.bodies n) = some (at_ n) := by
    intro n
    obtain ⟨i, e⟩ := inside n
    simp only [at_, e, Option.getD_some]
  let e : Nat → Arc := fun n => ⟨at_ n, at_ (n + 1), x.marks (σ n) (truths P σ x.bodies n) (σ (n + 1))⟩
  refine Empty.sound_fine (cs := x.conds) (e := e) (fun n => rfl) ?_ (p := p) 0 fun m _ => ?_
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact fair_met (n := 0) fair (fun m c h => List.mem_append_left _ h) c hc
    · exact body_met same closed (fun _ h => h) (fun m c h => List.mem_append_right _ h) c hc
  · obtain ⟨k, there, fine⟩ := step m _ (place m)
    rw [place] at there
    cases there
    exact fine

/-! ## Every condition as one about a state -/

/-- The state has a way to a fair loop. -/
def TemporalContext.goesOn (c : TemporalContext) (ways : Map Way) (v : V) : Bool :=
  match ways.find v with
  | some y => leads c ways v y
  | none => false

/-- The atoms and the fairness have a meaning at the state, and no arc from it breaks the proof of emptiness. -/
def TemporalContext.passes (c : TemporalContext) (j : JudgedT) (ns : Nodes) (p : Empty) (v : V) : Bool :=
  c.answered j v && (c.product j).tight ns p v

theorem split_goesOn {c : TemporalContext} {ways} (h : ∀ v, Reached c.base v → c.goesOn ways v = true) :
    ∀ n v y, Reached c.base v → ways.find v = some y → y.left ≤ n → c.Continues v := by
  intro n
  induction n with
  | zero =>
    intro v y r found le
    have k := h v r
    simp only [TemporalContext.goesOn, found] at k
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
      simp only [TemporalContext.goesOn, found, leads, Bool.and_eq_true] at k
      obtain ⟨go, k⟩ := k
      split at k
      · rename_i z next
        have := Nat.blt_eq.mp k
        simp only [Way.left] at le
        exact (ih w z (r.step (mem_steps go)) next (by omega)).before (.inr (mem_steps go))
      · cases k

theorem split_reached {p : Program} {σ : Nat → V} (h : p.Behaves σ) : ∀ n, Reached p (σ n)
  | 0 => .start h.1
  | n + 1 => by
    rcases h.2 n with stays | goes
    · exact stays ▸ split_reached h n
    · exact (split_reached h n).step goes

theorem sat_split {c : TemporalContext} {j ns p} (first : (c.product j).begins ns j.form.plain = true)
    (tight : ∀ v, Reached c.base v → (c.product j).tight ns p v = true) :
    ∀ σ, c.base.Behaves σ → c.fairness.Fair σ → j.Sat σ := by
  classical
  intro σ behaves fair
  refine Decidable.byContradiction fun no => ?_
  have same : ∀ i v, (c.product j).values i v = true ↔ (fun i v => j.truth i v = .ok true) i v :=
    fun i v => JudgedT.reads_iff
  have closed : ∀ p ∈ (c.product j).bodies, ∀ q ∈ p.bodies, q ∈ (c.product j).bodies :=
    fun p hp => Plain.bodies_closed hp
  refine Product.none_of same closed (fun n => tight _ (split_reached behaves n)) behaves.2 fair ?_
  have all := List.all_eq_true.mp (List.all_eq_true.mp first _ behaves.1) _
    (show truths (fun i v => j.truth i v = .ok true) σ (c.product j).bodies 0 ∈ _ by
      have := @mem_vectors (truths (fun i v => j.truth i v = .ok true) σ (c.product j).bodies 0)
      rwa [show (truths (fun i v => j.truth i v = .ok true) σ (c.product j).bodies 0).length =
        (c.product j).bodies.length by simp [truths]] at this)
  have value := value_truths (n := 0) (σ := σ) same (f := j.form.plain) (ps := (c.product j).bodies) fun _ h => h
  rw [viable_truths same closed, value] at all
  have fails : ¬ j.form.plain.Sat (fun i v => j.truth i v = .ok true) σ 0 := fun s => no (Form.plain_sat.mp s)
  simpa [fails] using all

/-! ## Slices -/

/-- `good` holds at every state of the table. -/
def EachState (good : V → Bool) (t : Tree) : Prop := t.every good = true

theorem EachState.node {good l v r} (a : EachState good l) (b : good v = true) (c : EachState good r) :
    EachState good (.node l v r) := by
  simp only [EachState, Tree.every] at *
  simp only [a, b, c, Bool.and_self]

/-- **The property at `k` holds**, by one check at each state of a table that has every reachable one. -/
theorem judged_split {c : TemporalContext} {k j all ways ns p} (at_ : c.at_ k = some j)
    (reached : ∀ v, Reached c.base v → all.Mem v) (on : EachState (c.goesOn ways) all) (each : EachState (c.passes j ns p) all)
    (first : (c.product j).begins ns j.form.plain = true) : ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j := by
  have on : ∀ v, Reached c.base v → c.goesOn ways v = true := fun v r => Tree.every_mem on (reached v r)
  have each : ∀ v, Reached c.base v → c.answered j v = true ∧ (c.product j).tight ns p v = true := fun v r => by
    have := Tree.every_mem each (reached v r)
    simpa only [TemporalContext.passes, Bool.and_eq_true] using this
  refine holdsAt at_ ⟨fun v r => TemporalContext.answered_iff.mp (each v r).1, fun v r => ?_,
    sat_split first fun v r => (each v r).2⟩
  have here := on v r
  cases found : ways.find v with
  | none => simp [TemporalContext.goesOn, found] at here
  | some y => exact split_goesOn on _ v y r found (Nat.le_refl _)

/-- **Safe, and one more property holds.** -/
theorem holdsT_split {g : Graph} {m : String} {scope : Coverage} {c ks k} (bound : BoundT g m scope c)
    (older : SafeT g m scope ks) (h : ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j) : SafeT g m scope (k :: ks) := by
  obtain ⟨d, b, safe, holds⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact h
  · exact holds i mem

/-! ## Commands, which only write terms -/

open Lean Elab Command

/-- A definition without compiled code. -/
def splitLiteral (name type : Name) (value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl { name := name, levelParams := [], type := mkConst type, value := value,
                                      hints := .abbrev, safety := .safe }

/-- `waystable "temporal.json" "7.0"` defines `ways_`. -/
elab "waystable " path:str key:str : command => do
  let p ← entry path.getString key.getString "proof" Proof.ofJson
  liftCoreM <| addDecl <| .defnDecl { name := `ways_, levelParams := [], type := mkApp (mkConst ``Map) (mkConst ``Way),
                                      value := toExpr p.ways, hints := .abbrev, safety := .safe }

/-- `producttable 0 "temporal.json" "7.0"` defines `nodes0_` and `empty0_`. -/
elab "producttable " i:num path:str key:str : command => do
  let p ← entry path.getString key.getString "proof" Proof.ofJson
  splitLiteral (.mkSimple s!"nodes{i.getNat}_") ``Nodes (toExpr p.nodes)
  splitLiteral (.mkSimple s!"empty{i.getNat}_") ``Empty (toExpr p.empty)

/-- `alongslice w x good "01"` proves `w_01 : EachState good t_01`, and `x_` for the state after the slice. -/
elab "alongslice " h:ident r:ident good:ident path:str : command => do
  let good := mkConst (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo good)
  Fast.everySlice h.getId.toString r.getId.toString path.getString (mkApp2 (mkConst ``EachState) good) good
    fun parts => mkAppN (mkConst ``EachState.node) (#[good] ++ parts)

end F0.V11
