import SymInduct
import V11StepQuote

/-!
# Step properties by a symbolic invariant

`F0.V11.SafeS` asks more than `SafeC`: every raw step from a state within the constraints satisfies the
step properties, or changes nothing. `edgeCheck` follows `next` once more from an arbitrary state of the
invariant. The action it follows is `paired`, which returns each successor together with its source, so a
certificate says of a pair why the properties hold.

The properties run on a table of their own (`Judged.table`), which the loader links from the same source.
`readS` runs `init` on that table too and fails if it faults. So `safeS` also takes a certificate for the
starts of the table. It lists neither set of starts.

The checks speak of raw successors, before any constraint. A step to an excluded state is judged as well.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap)
open F0.Canonical (Coverage)
open Frontend Loading

/-! ## Why the properties hold of a step -/

inductive Keep where
  /-- The step changes nothing, so no property is asked. -/
  | same
  /-- Each property holds, part by part. There is one proof for each, in the order of the list. -/
  | all (ts : List Total)

def keeps (T : Tables) (ks : List StepProperty) (x : Ctx) (a b : Sv) : Keep → Bool
  | .same => x.cube.equal a b
  | .all ts => zipAll (fun k t => t.check T .steps deep (some true) x budget [a, b]
      (.call k.pred [.var 0, .var 1])) ks ts

/-- The same of a pair, in cases. -/
def edgeGoal (T : Tables) (ks : List StepProperty) (x : Ctx) (s : Sv) (t : Case Keep) : Bool :=
  match s.fields x.cube with
  | some (_, [a, b]) => Case.check T (fun x k => keeps T ks x a b k) deep x t
  | _ => false

/-- The pair is a step that satisfies the properties of `s`. -/
def Kept (s : StepContext) (w : V) : Prop := ∃ t a b, w = .con t [a, b] ∧ s.judge ⟨a, b⟩ = .ok none

theorem holds_pair {p : Program} {f v w b}
    (h : eval p.prog budget [v, w] (.call f [.var 0, .var 1]) = .ok (.bool b)) : p.holds f [v, w] = .ok b := by
  have same : eval p.prog budget [] (.call f ([v, w].map .lit)) =
      eval p.prog budget [v, w] (.call f [.var 0, .var 1]) := by
    rw [show budget = 1022 + 2 from rfl]
    rfl
  simp only [Program.holds, same, h]

theorem scan_all {p : Program} {e : Edge} : ∀ {ks : List StepProperty},
    (∀ k ∈ ks, p.holds k.pred [e.source, e.target] = .ok true) → p.scan e ks = .ok none
  | [], _ => rfl
  | k :: ks, h => by
    simp only [Program.scan, scan_all fun j m => h j (List.mem_cons_of_mem _ m), h k List.mem_cons_self]

theorem keeps_sound {T : Tables} {s : StepContext} (linked : T .steps = s.table.prog) {x : Ctx} {a b : Sv} {k ρ}
    (v : x.Valid T ρ) (h : keeps T s.properties x a b k = true) :
    s.judge ⟨a.inst ρ, b.inst ρ⟩ = .ok none := by
  unfold StepContext.judge
  cases k with
  | same =>
    have e := equal_sound v.sat h
    simp only [e, same_iff.mpr rfl, ite_true]
  | all ts =>
    split
    · rfl
    · refine scan_all fun k m => ?_
      obtain ⟨t, h⟩ := zipAll_mem h k m
      obtain ⟨r, e, w⟩ := total_sound h ρ v
      cases beqBool_iff.mp w
      rw [linked] at e
      exact holds_pair e

theorem edgeGoal_sound {T : Tables} {s : StepContext} (linked : T .steps = s.table.prog) :
    GoalSound T (edgeGoal T s.properties) (Kept s) := by
  intro x p t ρ v h
  unfold edgeGoal at h
  split at h
  · rename_i i a b e
    refine ⟨i, a.inst ρ, b.inst ρ, fields_sound v.sat e, ?_⟩
    exact case_sound (fun y k v h => keeps_sound linked v h) v h
  · cases h

/-! ## The step with its source -/

/-- The step, with each successor `w` of `v` returned as the pair of `v` and `w`. -/
def paired (next : Nat) : Act := .bind (.call next [.var 0]) (.ret (.con 0 [.var 1, .var 0]))

theorem runs_pairs {f : V → Run} {g : V → V} (one : ∀ w, f w = .done [g w] false) :
    ∀ {ws}, runs f ws = .done (ws.map g) false
  | [] => rfl
  | w :: ws => by simp only [runs, one, runs_pairs one, Run.join, List.map_cons, Bool.or_false]; rfl

theorem paired_run {p : Program} {v ws f} (h : p.transition v = .done ws f) :
    run p.prog (budget + 1) [v] (paired p.next) = .done (ws.map fun w => .con 0 [v, w]) f := by
  have one : ∀ w, run p.prog budget [w, v] (.ret (.con 0 [.var 1, .var 0])) = .done [.con 0 [v, w]] false := by
    intro w
    rw [show budget = 1021 + 3 from rfl]
    rfl
  rw [transition_var] at h
  change rnBind (run p.prog budget) [v] _ (run p.prog budget [v] (.call p.next [.var 0])) = _
  rw [h]
  simp only [rnBind, runs_pairs one, Run.join, List.nil_append, Bool.or_false]

theorem look_ran {p : Program} {v ws f} (h : p.look v = .ok (ws, f)) : ∃ b, p.transition v = .done ws b := by
  unfold Program.look at h
  split at h
  · cases h
  · rename_i us b e
    refine ⟨b, e.trans ?_⟩
    dsimp only at h
    repeat' first | contradiction | (cases h; rfl) | split at h

/-! ## The check -/

structure EdgeCert where
  run : Cert (Case Keep)
  /-- What fills the holes of `run`. -/
  subs : Subs (Case Keep) := []

/-- Every successor of an arbitrary state of the invariant, with its source. Of the certificates that fill
the holes, the parts from `p` to `q` of the groups from `a` to `b` are checked. -/
def edgeRun (c : Context) (h : Hint) (ks : List StepProperty) (t : EdgeCert) (a b p q : Nat) : Bool :=
  let T := tables c.base.prog h
  check T (edgeGoal T ks) (filled T (edgeGoal T ks) t.subs a b p q) deep (source c h) [] (budget + 1) [h.shape]
    (paired c.base.next) t.run

theorem edgeRun_groups {c h ks t a b d p q} (l : edgeRun c h ks t a b p q = true)
    (r : edgeRun c h ks t b d p q = true) : edgeRun c h ks t a d p q = true := check_meet groups_join l r

theorem edgeRun_parts {c h ks t a b p q r} (l : edgeRun c h ks t a b p q = true)
    (m : edgeRun c h ks t a b q r = true) : edgeRun c h ks t a b p r = true := check_meet parts_join l m

def edgeCheck (c : Context) (h : Hint) (ks : List StepProperty) (t : EdgeCert) : Bool :=
  edgeRun c h ks t 0 t.subs.length 0 (longest t.subs)

theorem edgeCheck_of {c h ks t n m} (run : edgeRun c h ks t 0 n 0 m = true)
    (sizes : (Nat.beq t.subs.length n && Nat.beq (longest t.subs) m) = true) : edgeCheck c h ks t = true := by
  simp only [Bool.and_eq_true] at sizes
  cases Nat.eq_of_beq_eq_true sizes.1
  cases Nat.eq_of_beq_eq_true sizes.2
  exact run

/-- Every raw step from a state of the invariant satisfies the properties. -/
theorem edge_sound {s : StepContext} {h : Hint} {t} (linked : h.steps = s.table.prog)
    (ok : edgeCheck s.context h s.properties t = true) {v} (inside : s.context.lets none v = .ok true)
    (inv : h.Inv (tables s.context.base.prog h) v) :
    ∀ w ∈ s.context.base.edges v, s.judge ⟨v, w⟩ = .ok none := by
  obtain ⟨⟨_, sat, rfl⟩, preds⟩ := inv
  obtain ⟨ρ, sat, same⟩ := room_sat sat
  rw [← same] at inside preds ⊢
  intro w m
  unfold Program.edges at m
  split at m
  · rename_i ws f l
    obtain ⟨b, ran⟩ := look_ran l
    obtain ⟨us, all, each⟩ := filled_sound (edgeGoal_sound (T := tables s.context.base.prog h) linked)
      (source_valid sat inside preds) ok
    have pairs : us = ws.map fun w => .con 0 [h.shape.inst ρ, w] := by
      have := (paired_run ran).symm.trans all
      injection this with e
      exact e.symm
    obtain ⟨i, a, b, e, good⟩ := each (.con 0 [h.shape.inst ρ, w])
      (pairs ▸ List.mem_map_of_mem (mem_dedup.mp m))
    cases e
    exact good
  · cases m

/-! ## The properties of the source -/

/-- What the loader makes of the setting. The starts of the table are a placeholder. -/
structure Judged where
  table : Program
  setting : Listing
  preds : List Nat
  properties : List StepProperty
  /-- The place of `init` in the table. -/
  place : Nat

/-- The table as a model without constraints, for the check of its starts. -/
def Judged.states (e : Judged) : Context := ⟨e.table, []⟩

/-- The second load of `readS`, with a variable run and the setting that it reads. -/
def readSR (r : Loads.Runs) (g : Surface.Graph) (m : String) :
    Option (Listing × Load (Program × List Nat)) :=
  match prepare g m with
  | .ok (p, _) => match listing p m with
    | .ok (some l) => some (l, Loads.loadR r p m (l.names.map (FilterKind.step, ·)))
    | _ => none
  | .error _ => none

/-- The source sets the properties as `e` has them, whatever the run of `init` on their table gives. -/
def AroundS (g : Surface.Graph) (m : String) (e : Judged) : Prop :=
  ∀ r, readSR r g m = some (e.setting, Loads.finish e.table e.preds (r e.table.prog e.place))

/-- The parts of `readS`. No start is listed, of the model or of the table. -/
theorem boundS {g m scope raw raw'} {c : Context} {e : Judged} (states : BoundC g m scope (Loads.startAt c raw))
    (around : AroundS g m e) (number : numbered 0 e.setting.names e.preds = some e.properties)
    (ran : Loads.initial e.table.prog e.place = .done raw' false) (some_ : raw' ≠ []) :
    BoundS g m scope ⟨Loads.startAt c raw, { e.table with starts := compact raw' }, some e.setting, e.properties⟩ := by
  refine ⟨?_, states.2⟩
  have load := around Loads.initial
  have done : Loads.finish e.table e.preds (.done raw' false) =
      .ok ({ e.table with starts := compact raw' }, e.preds) := by
    cases raw' with
    | nil => exact absurd rfl some_
    | cons => rfl
  rw [ran, done] at load
  unfold readSR at load
  split at load <;> try contradiction
  rename_i p fs prepared
  split at load <;> try contradiction
  rename_i l set
  injection load with load
  injection load with same table
  subst same
  rw [← Loads.load_run] at table
  exact readS_of states.1 prepared set table number

/-- No step constraint and no start matters to the check of the steps. -/
theorem edges_starts {c : Context} {raw v} : (Loads.startAt c raw).base.edges v = c.base.edges v := rfl

/-- Every state is safe and every step satisfies the step properties, within the constraints and the stated
scope. All certificates and both hints are untrusted. The starts of `c` and of the table are placeholders. -/
theorem safeS {g m scope i} {c : Context} {e : Judged} (h : Hint) {frames cert pick subs t}
    (around : Loads.AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true)
    (h' : Hint) {frames' cert' pick' subs' u} (table : AroundS g m e)
    (number : numbered 0 e.setting.names e.preds = some e.properties)
    (first : startCheck e.states h' e.place frames' cert' pick' subs' = true)
    (linked : h.steps = e.table.prog) (edges : edgeCheck c h e.properties u = true) : SafeS g m scope := by
  obtain ⟨raw, bound, _, inside⟩ := covers h around same starts body
  obtain ⟨raw', ran, some_, _⟩ := init_sound first
  refine safeS_of_safeC (boundS bound table number ran some_) (safe h around same starts body)
    (StepContext.holds_within (fun v => c.lets none v = .ok true ∧ h.Inv (tables c.base.prog h) v)
      (fun v w => ⟨lets_starts.symm.trans (within_lets w), inside v w⟩) fun v ⟨ok, inv⟩ w m => ?_)
  exact StepContext.judge_starts.trans
    (edge_sound (s := ⟨c, e.table, some e.setting, e.properties⟩) linked edges ok inv w (edges_starts ▸ m))

/-! ## Reading the source for a proof file -/

/-- A hint that says nothing: any state at all. It is enough for the starts of the table. -/
def anything : Hint := { shape := .cell 0, cube := ⟨[.any], []⟩, q := ⟨[], [], []⟩, preds := [] }

/-- The second load without its starts. `AroundS` checks it. -/
def judgedOf (g : Surface.Graph) (m : String) : Except String Judged := do
  let some (l, .ok (table, preds)) := readSR (fun _ _ => .done [.bool false] false) g m
    | throw "no step properties"
  -- The loader passes the place of `init` to its run, so a run can give it back.
  let some (_, .gap (.frame at_)) := readSR (fun _ i => .gap (.frame (toString i))) g m | throw "no init"
  let some place := at_.toNat? | throw "no init"
  let some properties := numbered 0 l.names preds | throw "step properties"
  return ⟨{ table with starts := [] }, l, preds, properties, place⟩

open Lean Elab
deriving instance ToExpr for Judged

elab "judged% " path:str model:str : term => do
  match judgedOf (← graphFile path.getString) model.getString with
  | .ok e => pure (toExpr e)
  | .error e => throwError e

end F0.V11.Sym
