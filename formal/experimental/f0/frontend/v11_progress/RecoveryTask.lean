import Recovery
import SuffixTasks

namespace F0.V11.Progress.Recovery
open F0.V11.Sym

/-- The same natural-valued function is used on the entire detour. -/
def size (q : Prog) (v : V) : Nat := natOf (value q 0 v)

def fall : Core :=
  .ite (.op (.rel .lt) [.lit (.int 0), on 0 0]) (.op (.rel .lt) [on 0 1, on 0 0]) no

theorem fall_sound {q : Prog} {v w} (ran : eval q budget [v, w] fall = .ok (.bool true)) :
    size q w < size q v := by
  rcases ite_ok (n := budget - 1) ran with ⟨pos, lt⟩ | ⟨_, nope⟩
  · obtain ⟨x, z, ex, ez, cmp⟩ := ints_of (n := budget - 2) pos
    cases lit_ok ex
    have positive := ilt_iff.mp (V.bool.inj (SourceSem.Res.ok.inj cmp))
    have old : value q 0 v = .ok (.int z) := on_value (by decide) rfl ez
    obtain ⟨a, b, ea, eb, lower⟩ := lower_of (r := ⟨0, 0, 0⟩) (n := budget - 2) (by decide) lt
    cases old.symm.trans ea
    simp only [size, old, eb, natOf]
    omega
  · cases lit_ok nope

inductive Permit where
  | direct (admit : Option (List Total))
  | via (path : List Pick) (admit : List Total) (lt : Total)

/-- The rank is a separate, untrusted program. Its proof inherits only the
numeric facts about this branch, never hypotheses about a different program. -/
def possible (c : Context) (q : Prog) (T : Tables) (a s : Sv) (x : Ctx) : Permit → Bool
  | .direct t => Filter.admitted c T a s x t
  | .via ps ts lt =>
    match follow c.base.prog x.cube deep [] budget [a] (.call c.base.next [.var 0]) ps with
    | none => false
    | some w => Filter.admitted c T a w x (some ts) &&
      tells (fun _ => q) .hint true ⟨x.cube, []⟩ [a,w] fall lt

def task (c : Context) (h : Hint) (f : Fairness) (q : Prog) (k : Clause) : Task Permit :=
  let a := Suffix.constrained c h
  let T := views f.table a c.base.prog
  ⟨T, source (Filter.raw c) a, budget + 1, [h.shape], paired k.act, pairGoal T (possible c q T)⟩

variable {c : Context} {h : Hint} {vs : List V} {f : Fairness} {q : Prog}

def Allowed (c : Context) (q : Prog) (v w : V) : Prop :=
  v = w ∨ c.lets (some v) w = .ok true ∨
    Gives (run c.base.prog budget [v] (.call c.base.next [.var 0]))
      (fun u => c.lets (some v) u = .ok true ∧ size q u < size q v)

theorem possible_sound {T : Tables} {a s x t ρ}
    (model : T .steps = c.base.prog) (states : c.steps = []) (v : x.Valid T ρ)
    (check : possible c q T a s x t = true) : Allowed c q (a.inst ρ) (s.inst ρ) := by
  cases t with
  | direct b => exact (Filter.admitted_sound model states v check).imp_right Or.inl
  | via ps ts lt =>
    simp only [possible] at check
    split at check <;> try contradiction
    rename_i w path
    simp only [Bool.and_eq_true] at check
    obtain ⟨yes, less⟩ := check
    have smaller : size q (w.inst ρ) < size q (a.inst ρ) :=
      fall_sound (tells_sound (T := fun _ => q) (env := [a, w]) (x := ⟨x.cube, []⟩)
        ⟨v.sat, fun _ m => by cases m⟩ less)
    have admit := Filter.admitted_sound model states v yes
    refine .inr (.inr fun ws b ran => ?_)
    obtain ⟨u, mem, eq⟩ := follow_sound (p := c.base.prog) (env := [a]) v.sat path ws b ran
    refine ⟨u, mem, ?_⟩
    rw [eq]
    exact ⟨admit.resolve_left (fun same => Nat.lt_irrefl _ (same ▸ smaller)), smaller⟩

def Service (c : Context) (h : Hint) (f : Fairness) (q : Prog) (k : Clause) : Prop :=
  ∃ t u, Done (serveTask (Filter.raw c) (Filter.bare h) f k) t ∧ Done (task c h f q k) u

theorem schedule (cov : Filter.Covered c vs h) (states : c.steps = [])
    (each : ∀ k ∈ f.clauses, Service c h f q k) :
    CanServe (Loads.startAt c vs) f (size q) ∧ ∀ k ∈ f.clauses, Filter.Runs c vs f k := by
  have one : ∀ v, (Loads.startAt c vs).Within v → ∀ k ∈ f.clauses,
      ∃ ws, run f.table budget [v] (.call k.act [.var 0]) = .done ws false ∧
        ∀ w ∈ ws, v ≠ w → (Loads.startAt c vs).Goes v w ∨
          ∃ u, (Loads.startAt c vs).Goes v u ∧ size q u < size q v := by
    intro v reach k m
    obtain ⟨_, _, member, permit⟩ := each k m
    have inv : Inside (Filter.raw c) (Filter.bare h) v := ⟨(cov.inv v reach).1, fun _ mem => by cases mem⟩
    obtain ⟨ws, ran, all⟩ := pair_sound (c := Filter.raw c) (h := Filter.bare h) rfl inv
      (P := fun v w => v = w ∨ Gives (run c.base.prog budget [v] (.call c.base.next [.var 0])) (· = w))
      (served_sound (c := Filter.raw c)) member
    obtain ⟨us, ran', allowed⟩ := pair_sound (Suffix.constrained_hint c h) (Suffix.constrained_inside cov v reach)
      (P := Allowed c q) (possible_sound rfl states) permit
    cases ran.symm.trans ran'
    obtain ⟨xs, look⟩ := cov.clean v reach
    have next : run c.base.prog budget [v] (.call c.base.next [.var 0]) = .done xs false :=
      transition_var.symm.trans (look_clean look)
    have goes : ∀ u ∈ xs, c.lets (some v) u = .ok true → (Loads.startAt c vs).Goes v u := by
      intro u mem admitted
      exact ⟨by rw [cov.edges reach next]; exact mem_dedup.mpr mem, lets_starts.trans admitted⟩
    refine ⟨ws, ran, fun w mem ne => ?_⟩
    rcases (allowed w mem).resolve_left ne with direct | via
    · obtain ⟨_, m, rfl⟩ := (all w mem).resolve_left ne xs false next
      exact .inl (goes _ m direct)
    · obtain ⟨u, m, yes, less⟩ := via xs false next
      exact .inr ⟨u, goes u m yes, less⟩
  constructor
  · intro v reach k m
    obtain ⟨_, ran, allowed⟩ := one v reach k m
    have result := changes_of (f := f) (l := k) ran
    cases eq : f.changes k v with
    | ok ws =>
      cases ws with
      | nil => exact .inl eq
      | cons w ws =>
        have take : f.Takes k v w := ⟨_, eq, List.mem_cons_self⟩
        obtain ⟨mem, ne⟩ := (takes_of ran).mp take
        exact .inr ((allowed w mem ne).imp_left fun goes => ⟨w, goes, take⟩)
    | _ => cases eq.symm.trans result
  · intro k m v reach
    obtain ⟨ws, ran, _⟩ := one v reach k m
    exact ⟨_, ran⟩

end F0.V11.Progress.Recovery
