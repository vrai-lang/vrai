import V11Agree
import V11Slice
import TupleSymbolic

/-!
# From v1.0.1 symbolic proofs to v1.1

A v1.0.1 symbolic proof ends in `F0.Canonical.Safe`, by an invariant and not by a state set. On
the way it proves what the source step does at every row that satisfies the invariant.
`V11Agree` carries `Safe` to v1.1 once both versions agree on the states that v1.0 reaches, but
its own certificate evaluates the v1.0 reader at each of them. Here that side is the proved
equation instead, so only v1.1 is evaluated.

`Steps` is what a symbolic engine provides. Nothing below names a model, and an engine needs
one definition to take part: `Scatter.steps` and `Timer.steps` do so for the two rules here.
The rows are untrusted. They need not be exactly the reached ones, but they must hold the
initial states and be closed under both versions' steps.
-/

namespace F0.V11.Induct
open SourceSem (Val)

/-- A safety proof by an invariant of v1.1 values, as a claim about the source model. -/
theorem inductionSafe {g m scope p} (bound : Bound g m scope p) (I : V → Prop)
    (initial : ∀ v ∈ p.starts, I v)
    (step : ∀ v, I v → ∃ ws, p.look v = .ok (ws, none) ∧ ∀ w ∈ ws, I w) : Safe g m scope :=
  ⟨p, bound, F0.V11.inductionSafe I initial step⟩

/-- The integers of a row, field by field. -/
abbrev Code := List (List Int)

def sameInts : List Int → List Int → Bool
  | [], [] => true
  | a :: as, b :: bs => isame a b && sameInts as bs
  | _, _ => false

def sameCode : Code → Code → Bool
  | [], [] => true
  | a :: as, b :: bs => sameInts a b && sameCode as bs
  | _, _ => false

theorem sameInts_sound : ∀ {a b}, sameInts a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | x :: a, y :: b, h => by
    simp only [sameInts, Bool.and_eq_true] at h
    have e : x = y := by
      have k := h.1
      unfold isame at k
      split at k
      · rename_i e; exact icmp_eq.mp e
      · cases k
    rw [e, sameInts_sound h.2]

theorem sameCode_sound : ∀ {a b}, sameCode a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | x :: a, y :: b, h => by
    simp only [sameCode, Bool.and_eq_true] at h
    rw [sameInts_sound h.1, sameCode_sound h.2]

/-- What a symbolic proof knows about the v1.0 step, for every row at once: the successors, in
the order of the source, wherever `next` gives an answer. -/
structure Steps (c : F0.Canonical.Context) where
  row : Code → Val
  next : Code → Option (List Code)
  same : ∀ i ws, next i = some ws → SourceSem.step c.ctx (row i) = .done (ws.map row) false

/-- Rows in a tree, each beside its v1.1 value. Slots are those of `V11Fast`. -/
inductive Rows where
  | leaf
  | node (l : Rows) (i : Code) (k : V) (r : Rows)
  deriving Inhabited

def Rows.Mem (i : Code) (k : V) : Rows → Prop
  | .leaf => False
  | .node l j u r => l.Mem i k ∨ (i = j ∧ k = u) ∨ r.Mem i k

def Rows.fetch : Rows → Nat → Option (Code × V)
  | .leaf, _ => none
  | .node l i k r, n => match Nat.beq n 1, Nat.beq (Nat.mod n 2) 0 with
    | true, _ => some (i, k)
    | false, true => l.fetch (Nat.div n 2)
    | false, false => r.fetch (Nat.div n 2)

theorem Rows.mem_fetch {i k} : ∀ {t : Rows} {n}, t.fetch n = some (i, k) → t.Mem i k
  | .leaf, _, h => by cases h
  | .node _ _ _ _, n, h => by
    unfold Rows.fetch at h
    split at h
    · cases h; exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inl (mem_fetch h)
    · exact .inr (.inr (mem_fetch h))

variable {c : F0.Canonical.Context}

/-- Two lists of successors, one against the other, each pair at a row of the table. -/
def pairs {α} (is : α → Code → Bool) (all : Rows) : List α → List V → List Nat → Bool
  | [], [], [] => true
  | w :: ws, u :: us, n :: ns => (match all.fetch n with
      | some (j, k) => is w j && u.same k
      | none => false) && pairs is all ws us ns
  | _, _, _ => false

def Paired (row : Code → Val) (all : Rows) (ws : List Val) (us : List V) : Prop :=
  (∀ w ∈ ws, ∃ j k, all.Mem j k ∧ w = row j ∧ k ∈ us) ∧
  ∀ u ∈ us, ∃ j, all.Mem j u ∧ row j ∈ ws

theorem pairs_sound {α} {is : α → Code → Bool} {row : Code → Val} {to : α → Val} {all}
    (sound : ∀ w j, is w j = true → to w = row j) : ∀ {ws us ns}, pairs is all ws us ns = true →
    Paired row all (ws.map to) us
  | [], [], [], _ => ⟨by simp, by simp⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by cases h
  | w :: ws, u :: us, n :: ns, h => by
    simp only [pairs, Bool.and_eq_true] at h
    have ih := pairs_sound sound h.2
    have k := h.1
    split at k
    · rename_i j k' e
      simp only [Bool.and_eq_true] at k
      have r := sound _ _ k.1
      cases same_iff.mp k.2
      have m := Rows.mem_fetch e
      rw [List.map_cons, r]
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨j, _, m, rfl, List.mem_cons_self⟩
        · obtain ⟨a, b, p, q, r⟩ := ih.1 x hx
          exact ⟨a, b, p, q, List.mem_cons_of_mem _ r⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨j, m, List.mem_cons_self⟩
        · obtain ⟨a, p, q⟩ := ih.2 x hx
          exact ⟨a, p, List.mem_cons_of_mem _ q⟩
    · cases k

/-- The value beside the row is its embedding, and both versions step alike from it. -/
def Agreed (s : Steps c) (p : Program) (all : Rows) (i : Code) (k : V) : Prop :=
  embed (s.row i) = k ∧ ∃ ws us, s.next i = some ws ∧ p.look k = .ok (us, none) ∧
    Paired s.row all (ws.map s.row) us

def agree (s : Steps c) (p : Program) (all : Rows) (i : Code) (k : V) (ns : List Nat) : Bool :=
  (embed (s.row i)).same k && match s.next i, p.look k with
  | some ws, .ok (us, none) => pairs sameCode all ws us ns
  | _, _ => false

theorem agree_sound {s : Steps c} {p all i k ns} (h : agree s p all i k ns = true) :
    Agreed s p all i k := by
  simp only [agree, Bool.and_eq_true] at h
  refine ⟨same_iff.mp h.1, ?_⟩
  have k := h.2
  split at k
  · rename_i ws us a b; exact ⟨ws, us, a, b, pairs_sound (fun _ _ h => by rw [sameCode_sound h]) k⟩
  · cases k

def cover (s : Steps c) (p : Program) (all : Rows) : Rows → Fast.Slots → Bool
  | .leaf, .leaf => true
  | .node l i k r, .node a ns b => cover s p all l a && (agree s p all i k ns && cover s p all r b)
  | _, _ => false

def Covered (s : Steps c) (p : Program) (all t : Rows) : Prop :=
  ∀ i k, t.Mem i k → Agreed s p all i k

theorem covered {s : Steps c} {p all} : ∀ {t h}, cover s p all t h = true → Covered s p all t
  | .leaf, _, _, _, _, m => m.elim
  | .node _ _ _ _, .leaf, h, _, _, _ => by cases h
  | .node l j u r, .node a ns b, h, i, k, m => by
    simp only [cover, Bool.and_eq_true] at h
    rcases m with m | ⟨rfl, rfl⟩ | m
    · exact covered h.1 i k m
    · exact agree_sound h.2.1
    · exact covered h.2.2 i k m

theorem Covered.node {s : Steps c} {p all l i k r} (a : Covered s p all l)
    (b : Agreed s p all i k) (d : Covered s p all r) : Covered s p all (.node l i k r) := by
  intro j u m
  rcases m with m | ⟨rfl, rfl⟩ | m
  · exact a j u m
  · exact b
  · exact d j u m

/-- A v1.0 safety proof, however it was found, and rows on which both versions step alike. -/
theorem agrees {g m scope p all ns} (old : F0.Canonical.Bound g m scope c) (new : Bound g m scope p)
    (prior : F0.Canonical.Safe g m scope) (s : Steps c)
    (starts : pairs (fun w j => decide (w = s.row j)) all c.starts p.starts ns = true) (body : Covered s p all all) :
    Agrees g m scope := by
  have clean := (F0.Canonical.safe_iff old).mp prior
  have start := pairs_sound (to := id) (row := s.row) (fun _ _ h => of_decide_eq_true h) starts
  rw [List.map_id] at start
  have edges : ∀ {i ws}, s.next i = some ws → c.edges (s.row i) =
      SourceSem.dedup (ws.map s.row) := by
    intro i ws e
    simp only [F0.Canonical.Context.edges, F0.Canonical.Context.transition, s.same i ws e]
  have inside : ∀ v, F0.Canonical.Reached c v → ∃ i k, all.Mem i k ∧ v = s.row i := by
    intro v h
    induction h with
    | start h => obtain ⟨j, k, m, e, _⟩ := start.1 _ h; exact ⟨j, k, m, e⟩
    | step _ e ih =>
      obtain ⟨i, k, m, rfl⟩ := ih
      obtain ⟨_, ws, us, r, _, q⟩ := body i k m
      rw [edges r] at e
      obtain ⟨j, k, m, e, _⟩ := q.1 _ (TupleProof.Batch.raw e)
      exact ⟨j, k, m, e⟩
  refine ⟨c, p, old, new, fun u => ⟨fun h => ?_, ?_⟩, fun v h => ?_⟩
  · obtain ⟨j, m, e⟩ := start.2 u h
    exact ⟨_, e, (body j u m).1⟩
  · rintro ⟨v, h, rfl⟩
    obtain ⟨j, k, m, rfl, e⟩ := start.1 v h
    rwa [(body j k m).1]
  · obtain ⟨i, k, m, rfl⟩ := inside v h
    obtain ⟨e, ws, us, r, l, q⟩ := body i k m
    refine ⟨fun u => ?_, ?_⟩
    · rw [e, edges r]
      simp only [Program.edges, l, mem_dedup]
      constructor
      · intro h
        obtain ⟨j, m, w⟩ := q.2 u h
        exact ⟨_, kept w, (body j u m).1⟩
      · rintro ⟨w, h, rfl⟩
        obtain ⟨j, k, m, rfl, h⟩ := q.1 w (TupleProof.Batch.raw h)
        rwa [(body j k m).1]
    · rw [e, clean _ h]
      simp only [Program.diagnostic, l]
where
  kept {w : Val} : ∀ {ws}, w ∈ ws → w ∈ SourceSem.dedup ws
    | x :: xs, h => by
      by_cases e : w = x
      · exact e ▸ List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨kept ?_, decide_eq_true e⟩)
        exact (List.mem_cons.mp h).resolve_left e

/-! ## The two rules

Each rule of v1.0.1 already equates the source step with a batch of runs. Under its invariant
the batch has a closed form, a list of rows. That is proved once for every layout. -/

theorem concat_map {α} (f : α → SourceSem.Run) (g : α → List Val) : ∀ (xs : List α),
    (∀ x ∈ xs, f x = SourceSem.Run.done (g x) false) → SourceSem.Run.concat (xs.map f) = .done (xs.flatMap g) false
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, SourceSem.Run.concat, h x List.mem_cons_self,
      concat_map f g xs fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem concat_one (ws : List Val) : SourceSem.Run.concat [.done ws false] = .done ws false := by
  simp [SourceSem.Run.concat, SourceSem.Run.join]

theorem concat_two (ws us : List Val) :
    SourceSem.Run.concat [.done ws false, .done us false] = .done (ws ++ us) false := by
  simp [SourceSem.Run.concat, SourceSem.Run.join]

def column (fs : Code) (n : Nat) (i : Nat) : Int := (nth ((nth fs n).getD []) i).getD 0

section Scatter
open TupleProof.Scatter
variable {l : Layout} {r : Row}

def Scatter.holds (l : Layout) (r : Row) : Bool :=
  l.keys.all (fun i => (decide (r.x i = 0) || decide (r.x i = 1)) &&
    ((decide (r.y i = 0) || decide (r.y i = 1)) && (Nat.blt (r.pc i) 3 &&
      (Nat.beq (r.pc i) 0 || decide (r.x i = 1))))) &&
  (!l.keys.all (fun i => Nat.beq (r.pc i) 2) || l.keys.any fun i => decide (r.y i = 1))

theorem Scatter.holds_sound (h : Scatter.holds l r = true) : TupleProof.Scatter.Inv l r := by
  simp only [Scatter.holds, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Nat.blt_eq, Bool.not_eq_true', List.any_eq_true] at h
  refine ⟨fun i hi => ?_, fun d => ?_⟩
  · obtain ⟨a, b, e, f⟩ := h.1 i hi
    exact ⟨a, b, e, fun n => f.resolve_left fun z => n (Nat.eq_of_beq_eq_true z)⟩
  · rcases h.2 with h | ⟨i, hi, h⟩
    · have : l.keys.all (fun i => Nat.beq (r.pc i) 2) = true :=
        List.all_eq_true.mpr fun i hi => by rw [d i hi]; rfl
      rw [this] at h; cases h
    · exact ⟨i, hi, h⟩

def Scatter.successors (l : Layout) (r : Row) : List Row :=
  (l.keys.flatMap fun i => (if r.pc i = 0 then [publish r i] else []) ++
    (if r.pc i = 1 then [TupleProof.Scatter.gather l r i] else [])) ++
  if l.keys.all (fun i => Nat.beq (r.pc i) 2) then [r] else []

theorem Scatter.batch_eq (b : Bridge l c) (inv : TupleProof.Scatter.Inv l r) :
    batch l c.ctx r = .done ((Scatter.successors l r).map l.row) false := by
  have on : ∀ i k, test l r k i = decide (r.pc i = k) := by
    intro i k; simp [test, Layout.tag]
  have arm : ∀ i ∈ l.keys, pair l c.ctx r i =
      .done ((if r.pc i = 0 then [l.row (publish r i)] else []) ++
        (if r.pc i = 1 then [l.row (TupleProof.Scatter.gather l r i)] else [])) false := by
    intro i hi
    have p : branch (test l r 0 i) (TupleProof.Scatter.emit l c.ctx (publish r i)) =
        .done (if r.pc i = 0 then [l.row (publish r i)] else []) false := by
      rw [on, emit_ok b (publish_ok inv hi)]
      by_cases h : r.pc i = 0 <;> simp [h, branch, SourceSem.boolOf, SourceSem.Run.ofRes]
    have q : branch (test l r 1 i) (TupleProof.Scatter.emit l c.ctx (TupleProof.Scatter.gather l r i)) =
        .done (if r.pc i = 1 then [l.row (TupleProof.Scatter.gather l r i)] else []) false := by
      rw [on]
      by_cases h : r.pc i = 1
      · rw [emit_ok b (gather_ok b inv hi h)]
        simp [h, branch, SourceSem.boolOf, SourceSem.Run.ofRes]
      · simp [h, branch, SourceSem.boolOf]
    rw [pair, p, q, concat_two, concat_one]
  have last : stutter l r =
      .done (if l.keys.all (fun i => Nat.beq (r.pc i) 2) then [l.row r] else []) false := by
    have e : l.keys.all (test l r 2) = l.keys.all (fun i => Nat.beq (r.pc i) 2) := by
      congr 1; funext i; rw [on, Bool.eq_iff_iff]; simp
    rw [stutter, finish_eval, e]
    cases l.keys.all (fun i => Nat.beq (r.pc i) 2) <;> rfl
  rw [batch, concat_map _ _ _ arm, last, concat_two, concat_one]
  congr 1
  simp only [Scatter.successors, List.map_append, List.map_flatMap, apply_ite (List.map l.row),
    List.map_cons, List.map_nil]

/-- A row as three columns: two of integers and one of phases. -/
def Scatter.code (l : Layout) (r : Row) : Code :=
  [l.keys.map r.x, l.keys.map r.y, l.keys.map fun i => Int.ofNat (r.pc i)]

def Scatter.decode (fs : Code) : Row := ⟨column fs 0, column fs 1, fun i => (column fs 2 i).toNat⟩

theorem nth_range {α} (f : Nat → α) {i n : Nat} (h : i < n) : nth ((List.range n).map f) i = some (f i) := by
  have get : ∀ (xs : List α) i, nth xs i = xs[i]? := by
    intro xs
    induction xs with
    | nil => intro i; rfl
    | cons x xs ih => intro i; cases i with | zero => rfl | succ i => exact ih i
  rw [get]
  simp [h]

theorem Scatter.row_code (l : Layout) (r : Row) : l.row (Scatter.decode (Scatter.code l r)) = l.row r := by
  have alike : ∀ {f g : Nat → Val}, (∀ i ∈ l.keys, f i = g i) → l.table f = l.table g := by
    intro f g h; unfold Layout.table; rw [List.map_congr_left h]
  have x : l.data (Scatter.decode (Scatter.code l r)).x = l.data r.x := alike fun i hi => by
    simp only [Scatter.decode, Scatter.code, column, nth, Option.getD_some, Layout.keys,
      nth_range _ (List.mem_range.mp hi)]
  have y : l.data (Scatter.decode (Scatter.code l r)).y = l.data r.y := alike fun i hi => by
    simp only [Scatter.decode, Scatter.code, column, nth, Option.getD_some, Layout.keys,
      nth_range _ (List.mem_range.mp hi)]
  have pc : l.tags (Scatter.decode (Scatter.code l r)) = l.tags r := alike fun i hi => by
    simp only [Scatter.decode, Scatter.code, column, nth, Option.getD_some, Layout.keys,
      nth_range _ (List.mem_range.mp hi), Int.ofNat_eq_natCast, Int.toNat_natCast]
  unfold Layout.row
  rw [x, y, pc]

/-- Two integer columns and a phase column. -/
def scatter {l : Layout} (b : Bridge l c) : Steps c where
  row fs := l.row (Scatter.decode fs)
  next fs := bif Scatter.holds l (Scatter.decode fs) then
    some ((Scatter.successors l (Scatter.decode fs)).map (Scatter.code l)) else none
  same fs ws h := by
    cases e : Scatter.holds l (Scatter.decode fs) <;> rw [e] at h <;> cases h
    rw [b.actions, Scatter.batch_eq b (Scatter.holds_sound e), List.map_map]
    exact congrArg (SourceSem.Run.done · false) (List.map_congr_left fun r _ => (Scatter.row_code l r).symm)

end Scatter

section Timer
open TupleProof.Timer
variable {l : Layout} {h t a : Int}

def Timer.holds (l : Layout) (h t a : Int) : Bool :=
  decide (1 ≤ h) && (decide (h ≤ l.last) && (decide (0 ≤ t) && (decide (t ≤ l.horizon) &&
    (decide (0 ≤ a) && decide (a ≤ l.cap)))))

theorem Timer.holds_sound (k : Timer.holds l h t a = true) : TupleProof.Timer.Inv l h t a := by
  unfold TupleProof.Timer.Inv
  simpa only [Timer.holds, Bool.and_eq_true, decide_eq_true_eq] using k

def Timer.successors (l : Layout) (h t a : Int) : List Code :=
  (if a ≥ l.threshold then [[[if h = l.last then 1 else h + 1], [t], [0]]] else []) ++
  l.times.flatMap fun j => if j ≥ t then if a + (j - t) ≤ l.cap then [[[h], [j], [a + (j - t)]]] else []
    else []

def Timer.row (l : Layout) (fs : Code) : Val := l.row (column fs 0 0) (column fs 1 0) (column fs 2 0)

theorem Timer.batch_eq (b : Bridge l c) (inv : TupleProof.Timer.Inv l h t a) :
    batch l c.ctx h t a = .done ((Timer.successors l h t a).map (Timer.row l)) false := by
  have tick : reset l c.ctx h t a =
      .done (if a ≥ l.threshold then [l.row (if h = l.last then 1 else h + 1) t 0] else []) false := by
    have k : inc l h = .ok (.int (if h = l.last then 1 else h + 1)) := by
      have := b.limits
      unfold TupleProof.Timer.Inv at inv
      by_cases e : h = l.last
      · simp [inc, SourceSem.boolOf, Bind.bind, SourceSem.Res.bind, e, pure]
      · simp [inc, SourceSem.boolOf, Bind.bind, SourceSem.Res.bind, e, pure, SourceSem.add,
          small (x := h + 1) (by omega) (by omega)]
    unfold reset
    rw [k]
    by_cases e : a ≥ l.threshold
    · rw [decide_eq_true e, ite_eq_left e]
      change SourceSem.Run.ofRes (do
        let vs ← SourceSem.assemble c.ctx c.ctx.frame.state.fields
          [(l.dial, .int (if h = l.last then 1 else h + 1)), (l.age, .int 0)]
          (some (l.row h t a)) l.span
        pure (.record l.owner [l.dial, l.clock, l.age] (.ofList vs))) = _
      rw [b.write]
      rfl
    · rw [decide_eq_false e, ite_eq_right e]; rfl
  have wait : ∀ j ∈ l.times, advance l c.ctx h t a j =
      .done (if j ≥ t then if a + (j - t) ≤ l.cap then [l.row h j (a + (j - t))] else [] else [])
        false := by
    intro j hj
    by_cases e : j ≥ t
    · rw [advance_eq b inv hj e, ite_eq_left e]; split <;> rfl
    · rw [ite_eq_right e]; unfold advance; rw [decide_eq_false e]; rfl
  rw [batch, tick, concat_map _ _ _ wait, concat_two, concat_one]
  congr 1
  simp only [Timer.successors, List.map_append, List.map_flatMap, apply_ite (List.map (Timer.row l)),
    List.map_cons, List.map_nil]
  rfl

/-- Three integers. -/
def timer {l : Layout} (b : Bridge l c) : Steps c where
  row := Timer.row l
  next fs := bif Timer.holds l (column fs 0 0) (column fs 1 0) (column fs 2 0) then
    some (Timer.successors l (column fs 0 0) (column fs 1 0) (column fs 2 0)) else none
  same fs ws h := by
    cases e : Timer.holds l (column fs 0 0) (column fs 1 0) (column fs 2 0) <;> rw [e] at h <;> cases h
    rw [Timer.row, b.actions, Timer.batch_eq b (Timer.holds_sound e)]

end Timer

/-! ## Rows from files -/

open Lean Elab Command

/-- A row's code: each field is an integer, or a table of integers or bare constructors. -/
def codeOf (v : V) : Except String Code := do
  let .con 0 fields := v | throw "a row is a struct"
  fields.mapM fun
    | .int z => pure [z]
    | .list rows => rows.mapM fun
      | .con 0 [_, .int z] => pure z
      | .con 0 [_, .con i []] => pure (Int.ofNat i)
      | _ => throw "a table of integers"
    | _ => throw "a field of integers"

private def oldContext (graph model : String) : IO F0.Canonical.Context := do
  match F0.Canonical.read (← graphFile graph) model with
  | .ok c => pure c
  | .error _ => throw (.userError "v1.0 does not load the model")

deriving instance ToExpr for TupleProof.Timer.Layout

/-- The layout that v1.0.1 proposes, as a literal. The bridge decides whether it fits. -/
elab "timerLayout% " graph:str model:str : term => do
  let some l := TupleProof.Timer.proposeLayout (← oldContext graph.getString model.getString)
    | throwError "no layout"
  return toExpr l

/-- The same for the scatter rule, whose route is always one place to the left. -/
def leftward (owner first second phase variant : String) (n : Nat) : TupleProof.Scatter.Layout :=
  ⟨owner, first, second, phase, variant, n, fun i => (i + n - 1) % n⟩

elab "scatterLayout% " graph:str model:str : term => do
  let some l := TupleProof.Scatter.proposeLayout (← oldContext graph.getString model.getString)
    | throwError "no layout"
  return mkApp6 (mkConst ``leftward) (toExpr l.owner) (toExpr l.first) (toExpr l.second)
    (toExpr l.phase) (toExpr l.variant) (toExpr l.n)

def rows : Fast.Kind where
  space := `F0.V11.Induct
  tree := ``Rows
  names := ["i", "k"]
  parts v := do pure [(toTypeExpr Code, toExpr (← codeOf v)), (mkConst ``V, v.quote)]
  claim := ``Agreed
  check := ``agree
  sound := ``agree_sound
  context := [mkConst `context, mkConst `steps, mkConst `program]

/-- As `table`, with rows. It reads nothing from the environment. -/
elab "rows " path:str : command => rows.table path.getString

/-- As `slice`, for `Covered steps program t_ t_01`. It reads `context` and `steps` too. -/
elab "rowslice " path:str at_:str : command => rows.slice path.getString at_.getString

end F0.V11.Induct
