import ProgressSym

/-!
# Symbolic checks for recurring opportunities

The two clause indices are checked against the source. An opening is witnessed by a path to a
different state. Totality of each fair action is proved separately, by the same service checks
as for the ranked rule.
-/

namespace F0.V11.Progress
open F0.V11.Sym

inductive Opportunity where
  | same
  | past (t : Total)
  | goal (t : Total)
  | first (ps : List Pick)
  | second (ps : List Pick)

def changesAlong (f : Fairness) (l : Clause) (s : Sv) (x : Ctx) (ps : List Pick) : Bool :=
  match follow f.table x.cube deep [] budget [s] (.call l.act [.var 0]) ps with
  | some w => differ x.cube s w
  | none => false

/-- At a state, try each action. On a step of the second action, try the first action at
either end. Equality discharges only a step, never the obligation at a single state. -/
def opportunity (T : Tables) (f : Fairness) (k l : Clause) (goal : Form Nat) (step : Bool)
    (a s : Sv) (x : Ctx) : Opportunity → Bool
  | .same => step && x.cube.equal a s
  | .past t => tells T .steps true x [a] (coreAt 0 goal) t
  | .goal t => tells T .steps true x [s] (coreAt 0 goal) t
  | .first ps => changesAlong f k a x ps
  | .second ps => changesAlong f l s x ps

def PathToChange (f : Fairness) (l : Clause) (v : V) : Prop :=
  Gives (run f.table budget [v] (.call l.act [.var 0])) (v ≠ ·)

private theorem changesAlong_sound {T : Tables} {f l s x ps ρ} (v : x.Valid T ρ)
    (ok : changesAlong f l s x ps = true) : PathToChange f l (s.inst ρ) := by
  unfold changesAlong at ok
  split at ok <;> try contradiction
  rename_i w path
  intro ws b ran
  obtain ⟨u, m, e⟩ := follow_sound (p := f.table) (env := [s]) v.sat path ws b ran
  exact ⟨u, m, fun same => differ_sound v.sat ok (same.trans e)⟩

def Offered (j : JudgedT) (f : Fairness) (k l : Clause) (goal : Form Nat) (step : Bool) (v w : V) : Prop :=
  (step = true ∧ v = w) ∨ At j goal v ∨ At j goal w ∨ PathToChange f k v ∨ PathToChange f l w

private theorem opportunity_sound {T : Tables} {j : JudgedT} {f k l goal step a s x t ρ}
    (atoms : T .steps = j.table) (v : x.Valid T ρ) (ok : opportunity T f k l goal step a s x t = true) :
    Offered j f k l goal step (a.inst ρ) (s.inst ρ) := by
  cases t with
  | same =>
    obtain ⟨yes, eq⟩ := Bool.and_eq_true_iff.mp ok
    exact .inl ⟨yes, equal_sound v.sat eq⟩
  | past t => exact .inr (.inl ((core_means (Nat.le_refl _) rfl (atoms ▸ tells_sound (env := [a]) v ok)).mpr rfl))
  | goal t => exact .inr (.inr (.inl ((core_means (Nat.le_refl _) rfl (atoms ▸ tells_sound (env := [s]) v ok)).mpr rfl)))
  | first ps => exact .inr (.inr (.inr (.inl (changesAlong_sound v ok))))
  | second ps => exact .inr (.inr (.inr (.inr (changesAlong_sound v ok))))

section
variable (c : Context) (h : Hint) (f : Fairness) (j : JudgedT) (goal : Form Nat)

def readyTask (k l : Clause) : Task Opportunity :=
  let T := views c.base.prog h j.table
  ⟨T, source c h, budget, [h.shape], .ret (.var 0), oneGoal T fun s => opportunity T f k l goal false s s⟩

def openTask (k l : Clause) : Task Opportunity :=
  let T := views f.table h j.table
  ⟨T, source c h, budget + 1, [h.shape], paired l.act, pairGoal T (opportunity T f k k goal true)⟩

def finishTask (k : Clause) : Task Reason :=
  let T := views f.table h j.table
  ⟨T, source c h, budget + 1, [h.shape], paired k.act, pairGoal T (reasons T goal no)⟩
end

theorem window_of {c : Context} {h : Hint} {f : Fairness} {j : JudgedT} {goal : Form Nat} {k l : Clause}
    {a b : Track Opportunity} {e : Track Reason} (hint : hinted c h = true) (serve : Serves c h f f.clauses)
    (u v : Nat) (first : nth f.clauses u = some k) (second : nth f.clauses v = some l)
    (strong : k.strong = true) (ready : Done (readyTask c h f j goal k l) a)
    (opens : Done (openTask c h f j goal k l) b) (ends : Done (finishTask c h f j goal k) e) :
    Window f k l (Inside c h) (At j goal) := by
  have enabled : ∀ {i v}, i ∈ f.clauses → Inside c h v → PathToChange f i v → Enabled f i v := by
    intro i v m inv path
    obtain ⟨ws, ran, _⟩ := serves_sound hint inv serve i m
    obtain ⟨w, mem, other⟩ := path ws false ran
    obtain ⟨us, eq, mem⟩ := (takes_of ran).mpr ⟨mem, other⟩
    cases us with
    | nil => cases mem
    | cons u us => exact ⟨u, us, eq⟩
  refine ⟨strong, nth_mem first, nth_mem second, ?_, ?_, ?_⟩
  · intro v inv miss
    have one := one_sound hint inv (P := fun v => Offered j f k l goal false v v)
      (fun valid ok => opportunity_sound rfl valid ok) ready
    rcases one with ⟨bad, _⟩ | past | now | p | p
    · cases bad
    · exact absurd past miss
    · exact absurd now miss
    · exact .inl (enabled (nth_mem first) inv p)
    · exact .inr (enabled (nth_mem second) inv p)
  · intro v w inv inv' miss miss' takes
    obtain ⟨_, ran, each⟩ := pair_sound hint inv (opportunity_sound (j := j) rfl) opens
    obtain ⟨m, other⟩ := (takes_of ran).mp takes
    rcases each w m with ⟨_, same⟩ | past | now | p | p
    · exact absurd same other
    · exact absurd past miss
    · exact absurd now miss'
    · exact .inl (enabled (nth_mem first) inv p)
    · exact .inr (enabled (nth_mem first) inv' p)
  · intro v w inv miss takes
    obtain ⟨_, ran, each⟩ := pair_sound hint inv (reasons_sound (j := j) rfl rfl) ends
    obtain ⟨m, other⟩ := (takes_of ran).mp takes
    rcases each w m with same | past | now | impossible
    · exact absurd same other
    · exact absurd past miss
    · exact now
    · cases lit_ok impossible

end F0.V11.Progress
