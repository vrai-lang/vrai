import V11BehaviorAgree

/-!
# The limits that the evaluator once had, and what a claim under them says now

`V11Core` once stopped at a set of more than 4,096 elements, after 1,024 nested steps and at a pattern or a stored type
that nests deeper than 32. Those were guards against long elaboration. This file keeps that evaluator (`Limits.eyes`), and
proves that whatever it answers, the evaluator without them answers too:

- `eval_raised`, `run_raised`: a value, a fault or the successors that it finds are the ones found now;
- `safe_raised`, `violation_raised`: a context that was safe, or had a violation, still is and has.

Only a gap may become an answer. No claim rests on a gap (`V11System`), so no claim is lost by that and none changes.

What the reader makes of a source is not part of this. It is the same function of the source, except that a refusal
for size may become a context, and that a binder over `Map<K, V>` now goes over the maps without some of the keys as well.
`controls/limits/readers.py` compares the two readers on every model of the corpus.
-/

namespace F0.V11.Limits
open SourceSem (Res Gap Pred Verdict Failure)

/-! ## The evaluator with its limits -/

/-- A set of at most 4,096 elements, if the operator makes one. -/
def few : Op → List V → Bool
  | .range inc, [.int a, .int b] => Nat.ble ((if inc then b + 1 else b) - a).toNat 4096
  | .subsets, [.list xs] => Nat.ble (2 ^ xs.length) 4096
  | .maps, [.list ks, .list vs] => Nat.ble (vs.length ^ ks.length) 4096
  | _, _ => true

def applyFew (o : Op) (vs : List V) : Res V := if few o vs then apply o vs else bad "set budget"

/-- The pattern nests less than `n` deep. The reader took none that nests deeper than 24. -/
def shallow : Nat → Pat → Bool
  | 0, _ => false
  | n + 1, p => match p with
    | .con _ ps | .or ps => ps.all (shallow n)
    | _ => true

def selectFew {β} (ev : List V → Core → Res V) (v : V) (env : List V) :
    List (Pat × Option Core × β) → Res (Option (List V × β))
  | [] => .ok none
  | (p, g, b) :: rest => if !shallow 32 p then bad "pattern depth" else match matches_ 32 p v env with
    | none => selectFew ev v env rest
    | some env' => match g with
      | none => .ok (some (env', b))
      | some c => match ev env' c with
        | .ok (.bool true) => .ok (some (env', b))
        | .ok (.bool false) => selectFew ev v env rest
        | .ok _ => bad "guard"
        | .fault => .fault
        | .gap g => .gap g

def evalStepFew (p : Prog) (I : Interp) (env : List V) : Core → Res V
  | .op o args => (evals (I.ev env) args).bind (applyFew o)
  | .match_ e arms => (I.ev env e).bind fun v => (selectFew I.ev v env arms).bind fun
    | some (env', b) => I.ev env' b
    | none => bad "match"
  | .store t e => (I.ev env e).bind fun v => (natural p.defs 32 t v).bind fun _ => .ok v
  | e => evalStep p I env e

def runStepFew (p : Prog) (I : Interp) (env : List V) : Act → Run
  | .match_ part e arms => Run.after (I.ev env e) fun v => Run.after (selectFew I.ev v env arms) fun
    | some (env', b) => I.rn env' b
    | none => if part then .done [] false else .gap (.frame "match")
  | a => runStep p I env a

def interpFew (p : Prog) : Nat → Interp
  | 0 => ⟨fun _ _ => .gap .fuel, fun _ _ => .gap .fuel⟩
  | n + 1 => ⟨evalStepFew p (interpFew p n), runStepFew p (interpFew p n)⟩

/-! ## Its answers are the ones found now -/

theorem apply_few (o vs) : BelowR (applyFew o vs) (apply o vs) := by
  unfold applyFew
  split
  · exact .refl
  · exact .inl ⟨_, rfl⟩

mutual
theorem matches_deeper : ∀ {n m : Nat} {p : Pat} {v env}, n ≤ m → shallow n p = true →
    matches_ n p v env = matches_ m p v env
  | n + 1, m + 1, p, v, env, le, h => by
    have le := Nat.le_of_succ_le_succ le
    cases p with
    | con i ps =>
      simp only [shallow] at h
      cases v with
      | con j vs => simp only [matches_]; rw [fields_deeper le h]
      | _ => rfl
    | or ps =>
      simp only [shallow, List.all_eq_true] at h
      simp only [matches_]
      induction ps with
      | nil => rfl
      | cons q qs ih =>
        simp only [List.findSome?_cons]
        rw [matches_deeper le (h q (List.mem_cons_self ..)), ih fun x k => h x (List.mem_cons_of_mem _ k)]
    | _ => rfl
theorem fields_deeper : ∀ {n m : Nat} {ps : List Pat} {vs env}, n ≤ m → ps.all (shallow n) = true →
    fields (matches_ n) ps vs env = fields (matches_ m) ps vs env
  | n, m, [], vs, env, _, _ => by cases vs <;> rfl
  | n, m, p :: ps, [], env, _, _ => rfl
  | n, m, p :: ps, v :: vs, env, le, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [fields]
    rw [matches_deeper le h.1]
    split
    · exact fields_deeper le h.2
    · rfl
end

theorem allOk_below {α} {f g : α → Res Bool} (h : ∀ x, BelowR (f x) (g x)) : ∀ xs, BelowR (allOk f xs) (allOk g xs)
  | [] => .refl
  | x :: xs => by
    unfold allOk
    rcases h x with ⟨_, k⟩ | k
    · rw [k]; exact .inl ⟨_, rfl⟩
    · rw [← k]
      split
      · exact allOk_below h xs
      · exact .refl

theorem natural_below {defs} : ∀ {n m : Nat}, n ≤ m → ∀ t v, BelowR (natural defs n t v) (natural defs m t v)
  | 0, _, _, _, _ => .inl ⟨_, by unfold natural; rfl⟩
  | n + 1, m + 1, le, t, v => by
    have ih := natural_below (defs := defs) (Nat.le_of_succ_le_succ le)
    cases t <;> cases v <;>
      first | exact .refl | exact allOk_below (fun x => ih _ x) _ | exact allOk_below (fun x : Ty × V => ih x.1 x.2) _

theorem within_below {defs} : ∀ {n m : Nat}, n ≤ m → ∀ t v, BelowR (within defs n t v) (within defs m t v)
  | 0, _, _, _, _ => .inl ⟨_, by unfold within; rfl⟩
  | n + 1, m + 1, le, t, v => by
    have ih := within_below (defs := defs) (Nat.le_of_succ_le_succ le)
    cases t <;> cases v <;> first
      | exact .refl
      | exact allOk_below (fun x => ih _ x) _
      | exact allOk_below (fun x : Ty × V => ih x.1 x.2) _
      | (simp only [within]
         split <;> first
           | exact .refl
           | exact allOk_below (fun x : Ty × V => ih x.1 x.2) _
           | (split <;> first | exact .refl | exact allOk_below (fun x : Ty × V => ih x.1 x.2) _))

theorem select_few {β} {f g : List V → Core → Res V} (h : ∀ env e, BelowR (f env e) (g env e)) {v env} :
    ∀ arms : List (Pat × Option Core × β), BelowR (selectFew f v env arms) (select g v env arms)
  | [] => .refl
  | (p, c, b) :: rest => by
    unfold selectFew select
    split
    · exact .inl ⟨_, rfl⟩
    · rename_i deep
      rw [matches_deeper (m := patDepth) (by decide) (by simpa using deep)]
      cases matches_ patDepth p v env with
      | none => exact select_few h rest
      | some env' => cases c with
        | none => exact .refl
        | some c =>
          dsimp only
          rcases h env' c with ⟨_, k⟩ | k
          · rw [k]; exact .inl ⟨_, rfl⟩
          · rw [k]
            cases g env' c with
            | ok x => cases x <;> first
              | exact .refl
              | (rename_i b; cases b <;> first | exact select_few h rest | exact .refl)
            | _ => exact .refl

theorem same (p : Prog) : p.Longer p := ⟨id, id, rfl⟩

theorem evalStep_few {p I J} (h : Interp.Below I J) (env) : ∀ e, BelowR (evalStepFew p I env e) (evalStep p J env e)
  | .op o args => (evals_below (h.ev env) args).bind fun _ => apply_few _ _
  | .match_ e arms => (h.ev env e).bind fun _ => (select_few h.ev arms).bind fun
    | some (env', b) => h.ev env' b
    | none => .refl
  | .store t e => (h.ev env e).bind fun v => (natural_below (by decide) t v).bind fun _ => .refl
  | .lit _ | .var _ | .unused => .refl
  | .con i args => evalStep_below (same p) h env (.con i args)
  | .list args => evalStep_below (same p) h env (.list args)
  | .ite c t e => evalStep_below (same p) h env (.ite c t e)
  | .let_ a b => evalStep_below (same p) h env (.let_ a b)
  | .call f args => evalStep_below (same p) h env (.call f args)
  | .all d b => evalStep_below (same p) h env (.all d b)
  | .exists_ d b => evalStep_below (same p) h env (.exists_ d b)
  | .choose d b => evalStep_below (same p) h env (.choose d b)
  | .collect d b => evalStep_below (same p) h env (.collect d b)
  | .enabled a => evalStep_below (same p) h env (.enabled a)

theorem runStep_few {p I J} (h : Interp.Below I J) (env) : ∀ a, BelowN (runStepFew p I env a) (runStep p J env a)
  | .match_ _ e arms => (h.ev env e).after fun _ => (select_few h.ev arms).after fun
    | some (env', b) => h.rn env' b
    | none => .refl
  | .ret e => runStep_below (same p) h env (.ret e)
  | .require c a => runStep_below (same p) h env (.require c a)
  | .let_ e a => runStep_below (same p) h env (.let_ e a)
  | .ite c t e => runStep_below (same p) h env (.ite c t e)
  | .any d a => runStep_below (same p) h env (.any d a)
  | .arms as => runStep_below (same p) h env (.arms as)
  | .call f args => runStep_below (same p) h env (.call f args)
  | .bind a b => runStep_below (same p) h env (.bind a b)
  | .unused => .refl

theorem interp_few {p} : ∀ {n m : Nat}, n ≤ m → (interpFew p n).Below (interp p m)
  | 0, _, _ => ⟨fun _ _ => .inl ⟨_, rfl⟩, fun _ _ => .inl ⟨_, rfl⟩⟩
  | _ + 1, _ + 1, le =>
    have ih := interp_few (Nat.le_of_succ_le_succ le)
    ⟨fun env e => evalStep_few ih env e, fun env a => runStep_few ih env a⟩

/-- **A value or a fault under the limits is the one found now.** -/
theorem eval_raised {p env e} : BelowR ((interpFew p 1024).ev env e) (eval p budget env e) :=
  (interp_few (by decide)).ev env e

/-- **So are the successors.** -/
theorem run_raised {p env a} : BelowN ((interpFew p 1024).rn env a) (run p budget env a) :=
  (interp_few (by decide)).rn env a

/-! ## What a context says to an evaluator -/

/-- All that `Context.Safe` and `Context.Violation` ask of the evaluator. -/
structure Eyes where
  ev : Core → Res V
  rn : Act → Run
  fits : Ty → V → Res Bool

/-- Those of `V11System`. -/
def now (p : Program) : Eyes := ⟨eval p.prog budget [], run p.prog budget [], within p.prog.defs typeDepth⟩

/-- Those with the limits. -/
def eyes (p : Program) : Eyes := ⟨(interpFew p.prog 1024).ev [], (interpFew p.prog 1024).rn [], within p.prog.defs 32⟩

section
variable (I : Eyes) (p : Program)

def slots (v : V) : List Pred :=
  (if p.bounded then [predOf ((I.fits p.state v).bind fun b => .ok (.bool b))] else []) ++
  p.invariants.map fun f => predOf (I.ev (.call f [.lit v]))

def look (v : V) : Res (List V × Option Failure) :=
  match I.rn (.call p.next [.lit v]) with
  | .gap g => .gap g
  | .done ws fault =>
    let ps := slots I p v
    match ps.find? SourceSem.isGap with
    | some (.gap g) => .gap g
    | _ =>
      if fault then .ok (ws, some .stepFault) else
      match SourceSem.firstIndex (· == .verdict .faults) 0 ps with
      | some i => .ok (ws, some (.predicateFault i))
      | none => match SourceSem.firstIndex (· == .verdict .fails) 0 ps with
        | some i => .ok (ws, some (.predicateFalse i))
        | none => match p.terminal with
          | none => .ok (ws, if p.deadlock && ws.isEmpty then some .deadlock else none)
          | some t => if !(p.deadlock && ws.isEmpty) then .ok (ws, none) else
            match predOf (I.ev (.call t [.lit v])) with
            | .verdict .holds => .ok (ws, none)
            | .verdict .fails => .ok (ws, some .deadlock)
            | .verdict .faults => .ok (ws, some (.predicateFault ps.length))
            | .gap g => .gap g

def edges (v : V) : List V := match look I p v with | .ok (ws, _) => dedup ws | _ => []

def diagnostic (v : V) : Res (Option Failure) := match look I p v with
  | .ok (_, f) => .ok f
  | .fault => .fault
  | .gap g => .gap g

def holds (f : Nat) (vs : List V) : Res Bool := match I.ev (.call f (vs.map .lit)) with
  | .ok (.bool b) => .ok b
  | .ok _ => .gap (.frame "constraint value")
  | .fault => .fault
  | .gap g => .gap g

def meets (vs : List V) : List Constraint → Res Bool
  | [] => .ok true
  | k :: ks => match holds I k.pred vs with
    | .ok true => meets vs ks
    | r => r

def path : List V → Prop
  | [] => False
  | [v] => v ∈ p.starts
  | w :: v :: vs => path (v :: vs) ∧ w ∈ edges I p v

inductive Reached : V → Prop where
  | start : v ∈ p.starts → Reached v
  | step : Reached v → w ∈ edges I p v → Reached w
end

section
variable (I : Eyes) (c : Context)

def lets (from_ : Option V) (w : V) : Res Bool := match meets I [w] c.filters with
  | .ok true => match from_ with
    | none => .ok true
    | some v => meets I [v, w] c.steps
  | r => r

def Boundary (from_ : Option V) (w : V) : Prop :=
  lets I c from_ w = .ok true ∨
    (lets I c from_ w = .ok false ∧ (slots I c.base w).all (· == .verdict .holds) = true)

inductive Within : V → Prop where
  | start : v ∈ c.base.starts → lets I c none v = .ok true → Within v
  | step : Within v → w ∈ edges I c.base v → lets I c (some v) w = .ok true → Within w

def passes : List V → Bool
  | [] => false
  | [v] => lets I c none v == .ok true
  | w :: v :: rest => lets I c (some v) w == .ok true && passes (v :: rest)

/-- `Context.Safe`, as an evaluator sees it. -/
def Safe : Prop := match c.constraints with
  | [] => ∀ v, Reached I c.base v → diagnostic I c.base v = .ok none
  | _ :: _ => (∃ v ∈ c.base.starts, lets I c none v = .ok true) ∧ (∀ v ∈ c.base.starts, Boundary I c none v) ∧
    ∀ v, Within I c v → diagnostic I c.base v = .ok none ∧ ∀ w ∈ edges I c.base v, Boundary I c (some v) w

/-- `Context.Violation`, as an evaluator sees it. -/
def Violation (tr : List V) (f : Failure) : Prop :=
  (match tr with
    | [] => False
    | w :: rest => path I c.base (w :: rest) ∧ (∀ v ∈ rest, diagnostic I c.base v = .ok none) ∧
        diagnostic I c.base w = .ok (some f)) ∧ passes I c tr = true
end

/-! ## With the evaluator of now they are the statements of `V11System` and `V11Constrain` -/

theorem look_now (p : Program) (v) : look (now p) p v = p.look v := rfl
theorem edges_now (p : Program) (v) : edges (now p) p v = p.edges v := rfl
theorem diagnostic_now (p : Program) (v) : diagnostic (now p) p v = p.diagnostic v := rfl

theorem meets_now {p : Program} {vs} : ∀ ks, meets (now p) vs ks = p.meets vs ks
  | [] => rfl
  | k :: ks => by
    unfold meets Program.meets
    rw [meets_now ks]
    rfl

theorem lets_now (c : Context) (from_ w) : lets (now c.base) c from_ w = c.lets from_ w := by
  unfold lets Context.lets Program.admits
  rw [meets_now]
  cases c.base.meets [w] c.filters with
  | ok b => cases b <;> cases from_ <;> first | rfl | exact meets_now _
  | _ => rfl

theorem reached_now {p : Program} {v} : Reached (now p) p v ↔ F0.V11.Reached p v :=
  ⟨fun h => by induction h with
    | start m => exact .start m
    | step _ e ih => exact .step ih e,
   fun h => by induction h with
    | start m => exact .start m
    | step _ e ih => exact .step ih e⟩

theorem within_now {c : Context} {v} : Within (now c.base) c v ↔ c.Within v :=
  ⟨fun h => by induction h with
    | start m ok => exact .start m (lets_now .. ▸ ok)
    | step _ e ok ih => exact .step ih e (lets_now .. ▸ ok),
   fun h => by induction h with
    | start m ok => exact .start m ((lets_now ..).trans ok)
    | step _ e ok ih => exact .step ih e ((lets_now ..).trans ok)⟩

theorem boundary_now {c : Context} {from_ w} : Boundary (now c.base) c from_ w ↔ c.Boundary from_ w := by
  unfold Boundary Context.Boundary
  rw [lets_now]
  rfl

theorem safe_now {c : Context} : Safe (now c.base) c ↔ c.Safe := by
  unfold Safe Context.Safe
  cases c.constraints with
  | nil => exact forall_congr' fun _ => imp_congr reached_now .rfl
  | cons =>
    unfold Context.Filtered
    simp only [lets_now, boundary_now, within_now]
    rfl

theorem path_now {p : Program} : ∀ {tr}, path (now p) p tr ↔ p.path tr
  | [] | [_] => .rfl
  | _ :: _ :: _ => and_congr path_now .rfl

theorem passes_now {c : Context} : ∀ {tr}, passes (now c.base) c tr = c.passes tr
  | [] => rfl
  | [_] => by simp only [passes, Context.passes, lets_now]
  | _ :: v :: rest => by simp only [passes, Context.passes, lets_now, passes_now (tr := v :: rest)]

theorem violation_now {c : Context} {tr f} : Violation (now c.base) c tr f ↔ c.Violation tr f := by
  unfold Violation Context.Violation
  rw [passes_now]
  refine and_congr ?_ .rfl
  cases tr with
  | nil => exact .rfl
  | cons w rest => exact and_congr path_now .rfl

/-! ## An evaluator that answers more -/

/-- `J` answers whatever `I` does, and the same. -/
structure Eyes.Below (I J : Eyes) : Prop where
  ev : ∀ e, BelowR (I.ev e) (J.ev e)
  rn : ∀ a, BelowN (I.rn a) (J.rn a)
  fits : ∀ t v, BelowR (I.fits t v) (J.fits t v)

theorem eyes_below (p : Program) : (eyes p).Below (now p) :=
  ⟨fun _ => eval_raised, fun _ => run_raised, fun t v => within_below (by decide) t v⟩

theorem BelowR.known {α} {a b : Res α} (h : BelowR a b) (k : ∀ g, a ≠ .gap g) : a = b := by
  rcases h with ⟨g, e⟩ | e
  · exact absurd e (k g)
  · exact e

section
variable {I J : Eyes} (h : I.Below J)
include h

omit h in
theorem pred_below {a b : Res V} (h : BelowR a b) : (∃ g, predOf a = .gap g) ∨ predOf a = predOf b := by
  rcases h with ⟨g, rfl⟩ | rfl
  · exact .inl ⟨g, rfl⟩
  · exact .inr rfl

theorem slots_same {p : Program} {v} (k : ∀ g, Pred.gap g ∉ slots I p v) : slots I p v = slots J p v := by
  unfold slots at k ⊢
  simp only [List.mem_append, not_or] at k
  congr 1
  · split
    · rename_i b
      rcases pred_below ((h.fits p.state v).bind (f := fun b => .ok (.bool b)) (g := fun b => .ok (.bool b)) fun _ => .refl) with ⟨g, e⟩ | e
      · exact absurd (by simp only [b, ite_true, ← e, List.mem_singleton]) (k g).1
      · rw [e]
    · rfl
  · refine List.map_congr_left fun f m => ?_
    rcases pred_below (h.ev (.call f [.lit v])) with ⟨g, e⟩ | e
    · exact absurd (List.mem_map.mpr ⟨f, m, e⟩) (k g).2
    · exact e

theorem look_below {p : Program} {v r} (k : look I p v = .ok r) : look J p v = .ok r := by
  unfold look at k ⊢
  rcases h.rn (.call p.next [.lit v]) with ⟨g, e⟩ | e
  · rw [e] at k; cases k
  rw [← e]
  split at k
  · cases k
  dsimp only at k ⊢
  split at k
  · cases k
  rename_i none_
  have clean : ∀ g, Pred.gap g ∉ slots I p v := by
    intro g m
    cases f : (slots I p v).find? SourceSem.isGap with
    | none => exact List.find?_eq_none.mp f _ m rfl
    | some x =>
      have gap := List.find?_some f
      cases x with
      | gap g => exact none_ g f
      | verdict => cases gap
  rw [← slots_same h clean]
  split
  · rename_i g f; exact absurd f (none_ g)
  split at k
  · rename_i b; rw [ite_eq_left b]; exact k
  rename_i b
  rw [ite_eq_right b]
  split at k
  · exact k
  split at k
  · exact k
  split at k
  · exact k
  split at k
  · rename_i b; rw [ite_eq_left b]; exact k
  rename_i t _ b
  rw [ite_eq_right b]
  rcases pred_below (h.ev (.call t [.lit v])) with ⟨g, e⟩ | e
  · rw [e] at k; cases k
  · rw [← e]; exact k

theorem diagnostic_below {p : Program} {v f} (k : diagnostic I p v = .ok f) :
    diagnostic J p v = .ok f ∧ edges J p v = edges I p v := by
  unfold diagnostic edges at *
  split at k
  · rename_i ws f' e
    rw [look_below h e, e]
    exact ⟨k, rfl⟩
  · cases k
  · cases k

theorem holds_below {f vs b} (k : holds I f vs = .ok b) : holds J f vs = .ok b := by
  unfold holds at k ⊢
  rcases h.ev (.call f (vs.map .lit)) with ⟨g, e⟩ | e
  · rw [e] at k; cases k
  · rw [← e]; exact k

theorem meets_below {vs b} : ∀ {ks}, meets I vs ks = .ok b → meets J vs ks = .ok b
  | [], k => k
  | c :: ks, k => by
    unfold meets at k ⊢
    split at k
    · rename_i e
      rw [holds_below h e]
      exact meets_below k
    · rename_i no
      rw [holds_below h k]
      cases b with
      | true => exact absurd k no
      | false => rfl

theorem lets_below {c : Context} {from_ w b} (k : lets I c from_ w = .ok b) : lets J c from_ w = .ok b := by
  unfold lets at k ⊢
  split at k
  · rename_i e
    rw [meets_below h e]
    cases from_ with
    | none => exact k
    | some v => exact meets_below h k
  · rename_i no
    rw [meets_below h k]
    cases b with
    | true => exact absurd k no
    | false => rfl

theorem boundary_below {c : Context} {from_ w} (k : Boundary I c from_ w) : Boundary J c from_ w := by
  rcases k with k | ⟨k, all⟩
  · exact .inl (lets_below h k)
  · refine .inr ⟨lets_below h k, ?_⟩
    rw [← slots_same h]
    · exact all
    · intro g m
      have := List.all_eq_true.mp all _ m
      cases this

/-- Where `I` has a boundary, `J` lets nothing more through. -/
theorem boundary_lets {c : Context} {from_ w} (k : Boundary I c from_ w) (l : lets J c from_ w = .ok true) :
    lets I c from_ w = .ok true := by
  rcases k with k | ⟨k, _⟩
  · exact k
  · cases (lets_below h k).symm.trans l

theorem safe_below {c : Context} (k : Safe I c) : Safe J c := by
  unfold Safe at k ⊢
  split at k
  · intro v r
    suffices Reached I c.base v from (diagnostic_below h (k v this)).1
    induction r with
    | start m => exact .start m
    | step _ e ih => exact .step ih ((diagnostic_below h (k _ ih)).2 ▸ e)
  · obtain ⟨⟨v, m, ok⟩, starts, inside⟩ := k
    refine ⟨⟨v, m, lets_below h ok⟩, fun v m => boundary_below h (starts v m), fun v r => ?_⟩
    have old : Within I c v := by
      induction r with
      | start m ok => exact .start m (boundary_lets h (starts _ m) ok)
      | step _ e ok ih =>
        have e := (diagnostic_below h (inside _ ih).1).2 ▸ e
        exact .step ih e (boundary_lets h ((inside _ ih).2 _ e) ok)
    obtain ⟨clean, out⟩ := inside v old
    have ⟨clean, same⟩ := diagnostic_below h clean
    exact ⟨clean, fun w e => boundary_below h (out w (same ▸ e))⟩

theorem path_below {p : Program} : ∀ {w rest}, path I p (w :: rest) → (∀ v ∈ rest, diagnostic I p v = .ok none) →
    path J p (w :: rest)
  | _, [], k, _ => k
  | _, v :: _, k, clean =>
    ⟨path_below k.1 fun x m => clean x (List.mem_cons_of_mem _ m),
      (diagnostic_below h (clean v (List.mem_cons_self ..))).2 ▸ k.2⟩

theorem passes_below {c : Context} : ∀ {tr}, passes I c tr = true → passes J c tr = true
  | [], k => k
  | [v], k => by
    simp only [passes, beq_iff_eq] at k ⊢
    exact lets_below h k
  | _ :: _ :: _, k => by
    simp only [passes, Bool.and_eq_true, beq_iff_eq] at k ⊢
    exact ⟨lets_below h k.1, passes_below k.2⟩

theorem violation_below {c : Context} {tr f} (k : Violation I c tr f) : Violation J c tr f := by
  refine ⟨?_, passes_below h k.2⟩
  cases tr with
  | nil => exact k.1
  | cons w rest =>
    obtain ⟨p, clean, fails⟩ := k.1
    exact ⟨path_below h p clean, fun v m => (diagnostic_below h (clean v m)).1, (diagnostic_below h fails).1⟩
end

/-- **What was safe under the limits is safe.** -/
theorem safe_raised {c : Context} (h : Safe (eyes c.base) c) : c.Safe :=
  safe_now.mp (safe_below (eyes_below c.base) h)

/-- **What had this violation under the limits has it.** -/
theorem violation_raised {c : Context} {tr f} (h : Violation (eyes c.base) c tr f) : c.Violation tr f :=
  violation_now.mp (violation_below (eyes_below c.base) h)

end F0.V11.Limits
