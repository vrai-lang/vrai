import FilterResponse

/-!
# Three symbolic checks for an admitted response

Service runs on the fairness table and tests admission on the model table.
The two property checks use the model and the property's own table. None
of the three can use a conclusion about a different table as a hypothesis.
-/

namespace F0.V11.Progress.Filter
open F0.V11.Sym

/-- A response must hold by the first change. A persistent trigger must
imply its guarantee now and preserve the trigger. -/
structure Request where
  trigger : Option (Form Nat)
  goal : Form Nat
  reply : Bool

def request : Form Nat → Option Request
  | .leadsTo p q => if p.still && q.still then some ⟨some p, q, true⟩ else none
  | .eventually q => if q.still then some ⟨none, q, true⟩ else none
  | .always (.implies p (.always q)) =>
    if p.still && q.still then some ⟨some p, q, false⟩ else none
  | _ => none

def Request.pending (r : Request) (j : JudgedT) (v : V) : Prop :=
  ∀ p, r.trigger = some p → At j p v

def Request.target (r : Request) : Form Nat :=
  if r.reply then r.goal else r.trigger.getD r.goal

inductive First where
  | outside (t : Total)
  | now (t : Total)
  | path (ps : List Pick)

inductive Change where
  | same
  | outside (t : Total)
  | already (t : Total)
  | after (t : Total)

def first (T : Tables) (f : Fairness) (l : Clause) (r : Request) (s : Sv) (x : Ctx) : First → Bool
  | .outside t => r.trigger.any fun p => tells T .steps false x [s] (coreAt 0 p) t
  | .now t => tells T .steps true x [s] (coreAt 0 r.goal) t
  | .path ps => r.reply && match follow f.table x.cube deep [] budget [s] (.call l.act [.var 0]) ps with
    | none => false
    | some w => differ x.cube s w

def change (T : Tables) (r : Request) (a s : Sv) (x : Ctx) : Change → Bool
  | .same => x.cube.equal a s
  | .outside t => r.trigger.any fun p => tells T .steps false x [a] (coreAt 0 p) t
  | .already t => r.reply && tells T .steps true x [a] (coreAt 0 r.goal) t
  | .after t => tells T .steps true x [s] (coreAt 0 r.target) t

/-- The action is run on its own table. In this task the steps table holds
the constraints of the model. -/
def admitted (c : Context) (T : Tables) (a s : Sv) (x : Ctx) : Option (List Total) → Bool
  | none => x.cube.equal a s
  | some ts => zipAll (fun k => tells T .steps true x [s] (on k.pred 0)) c.filters ts

/-- Use only the proved shape, never predicates on another table. -/
def bare (h : Hint) : Hint := { h with preds := [], quots := [] }
def raw (c : Context) : Context := { c with constraints := [] }

section
variable (c : Context) (h : Hint) (f : Fairness) (l : Clause) (j : JudgedT) (r : Request)

def permitTask : Task (Option (List Total)) :=
  let T := views f.table h c.base.prog
  ⟨T, source (raw c) h, budget + 1, [h.shape], paired l.act, pairGoal T (admitted c T)⟩

def firstTask : Task First :=
  let T := views c.base.prog h j.table
  ⟨T, source c h, budget, [h.shape], .ret (.var 0), oneGoal T (first T f l r)⟩

def changeTask : Task Change :=
  let T := views c.base.prog h j.table
  ⟨T, source c h, budget + 1, [h.shape], paired c.base.next, pairGoal T (change T r)⟩
end

section
variable {c : Context} {h : Hint} {f : Fairness} {l : Clause} {j : JudgedT} {r : Request}
variable {T : Tables} {a s : Sv} {x : Ctx} {ρ : Nat → V}

theorem admitted_sound {t} (model : T .steps = c.base.prog) (states : c.steps = [])
    (v : x.Valid T ρ) (ok : admitted c T a s x t = true) :
    a.inst ρ = s.inst ρ ∨ c.lets (some (a.inst ρ)) (s.inst ρ) = .ok true := by
  cases t with
  | none => exact .inl (equal_sound v.sat ok)
  | some ts =>
    refine .inr (Context.lets_some.mpr ⟨?_, by rw [states]; rfl⟩)
    rw [Context.lets_none]
    apply meets_true
    intro k mem
    obtain ⟨t, checked⟩ := zipAll_mem ok k mem
    have e := tells_sound (env := [s]) v checked
    rw [model] at e
    simp only [Program.holds, List.map_cons, List.map_nil, call_at (i := 0) (Nat.le_refl _) rfl e]

private theorem atom {p t b} (tab : T .steps = j.table) (v : x.Valid T ρ)
    (ok : tells T .steps b x [s] (coreAt 0 p) t = true) : At j p (s.inst ρ) ↔ b = true :=
  core_means (Nat.le_refl _) rfl (tab ▸ tells_sound (env := [s]) v ok)

private theorem outside {t} (tab : T .steps = j.table) (v : x.Valid T ρ)
    (ok : (r.trigger.any fun p => tells T .steps false x [s] (coreAt 0 p) t) = true)
    (given : r.pending j (s.inst ρ)) : False := by
  cases e : r.trigger with
  | none => rw [e] at ok; cases ok
  | some p =>
    rw [e] at ok
    cases (atom (p := p) (t := t) (b := false) tab v ok).mp (given p e)

def Ready (f : Fairness) (l : Clause) (j : JudgedT) (r : Request) (v : V) : Prop :=
  r.pending j v → At j r.goal v ∨ r.reply = true ∧
    Gives (run f.table budget [v] (.call l.act [.var 0])) (v ≠ ·)

theorem first_sound {t} (tab : T .steps = j.table) (v : x.Valid T ρ)
    (ok : first T f l r s x t = true) : Ready f l j r (s.inst ρ) := by
  intro given
  cases t with
  | outside t => exact (outside tab v ok given).elim
  | now t => exact .inl ((atom (b := true) (t := t) tab v ok).mpr rfl)
  | path ps =>
    simp only [first, Bool.and_eq_true] at ok
    refine .inr ⟨ok.1, fun ws b ran => ?_⟩
    obtain ⟨_, path⟩ := ok
    split at path <;> try contradiction
    rename_i w eq
    obtain ⟨u, mem, e⟩ := follow_sound (p := f.table) (env := [s]) v.sat eq ws b ran
    exact ⟨u, mem, fun same => differ_sound v.sat path (same.trans e)⟩

def Keeps (j : JudgedT) (r : Request) (v w : V) : Prop :=
  r.pending j v → v ≠ w → (r.reply = true ∧ At j r.goal v) ∨ At j r.target w

theorem change_sound {t} (tab : T .steps = j.table) (v : x.Valid T ρ)
    (ok : change T r a s x t = true) : Keeps j r (a.inst ρ) (s.inst ρ) := by
  intro given ne
  cases t with
  | same => exact (ne (equal_sound v.sat ok)).elim
  | outside t => exact (outside tab v ok given).elim
  | already t =>
    obtain ⟨reply, yes⟩ := Bool.and_eq_true_iff.mp ok
    exact .inl ⟨reply, (atom tab v yes).mpr rfl⟩
  | after t => exact .inr ((atom (b := true) (t := t) tab v ok).mpr rfl)
end

end F0.V11.Progress.Filter
