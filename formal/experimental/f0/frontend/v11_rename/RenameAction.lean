import RenameDomain
import V11OrbitCert

/-!
# From simultaneous successful runs to graph symmetry

Before using the transition law we need *both* states reachable.
Induction starts from closure of the actual starts. A separate safety
proof rules out a fault or a gap in either run. No successor is assumed
reachable on the strength of a symmetry still to be proved.
-/

namespace F0.V11.Rename
open SourceSem (Res)

def Action (n : Nat) (p : Prog) (Γ : List Shape) (a : Act) (s : Shape) : Prop :=
  ∀ (fuel : Nat) {σ xs ys us vs}, Permutation n σ → Args n σ Γ xs ys →
    run p fuel xs a = .done us false → run p fuel ys a = .done vs false →
    MatchList (Pair n σ s) us vs

variable {n : Nat} {p : Prog} {Γ ss : List Shape} {s t : Shape} {c : Core} {a b : Act}

theorem after_ok {α} {v : Res α} {f us} (h : Run.after v f = .done us false) :
    ∃ x, v = .ok x ∧ f x = .done us false := by
  cases v with
  | ok x => exact ⟨x, rfl, h⟩
  | _ => cases h

theorem ret (x : Expr n p Γ c s) : Action n p Γ (.ret c) s := by
  rintro (_ | k) σ xs ys _ _ i h l r
  · cases l
  · change runStep p (interp p k) xs (.ret c) = _ at l
    change runStep p (interp p k) ys (.ret c) = _ at r
    rw [runStep] at l r
    obtain ⟨u, lu, l⟩ := after_ok l
    obtain ⟨v, rv, r⟩ := after_ok r
    cases l; cases r
    have e := x k i h lu rv
    constructor <;> simp [e]

theorem letAction (x : Expr n p Γ c t) (y : Action n p (t :: Γ) a s) :
    Action n p Γ (.let_ c a) s := by
  rintro (_ | k) σ xs ys _ _ i h l r
  · cases l
  · change runStep p (interp p k) xs (.let_ c a) = _ at l
    change runStep p (interp p k) ys (.let_ c a) = _ at r
    rw [runStep] at l r
    obtain ⟨_, lu, l⟩ := after_ok l
    obtain ⟨_, rv, r⟩ := after_ok r
    exact y k i (.cons (x k i h lu rv) h) l r

theorem onBool_ok {v yes no us} (e : onBool v yes no (.done [] true) Run.gap = .done us false) :
    ∃ x, v = .ok (.bool x) ∧ (if x then yes () else no ()) = .done us false := by
  unfold onBool at e
  split at e <;> first | exact ⟨true, rfl, e⟩ | exact ⟨false, rfl, e⟩ | cases e

theorem requireGuard (x : Expr n p Γ c .plain) (y : Action n p Γ a s) :
    Action n p Γ (.require c a) s := by
  rintro (_ | k) σ xs ys _ _ i h l r
  · cases l
  · change runStep p (interp p k) xs (.require c a) = _ at l
    change runStep p (interp p k) ys (.require c a) = _ at r
    rw [runStep] at l r
    obtain ⟨u, lu, l⟩ := onBool_ok l
    obtain ⟨v, rv, r⟩ := onBool_ok r
    cases (x k i h lu rv).eq
    cases u
    · cases l; cases r; constructor <;> simp
    · exact y k i h l r

theorem conditionalAction (x : Expr n p Γ c .plain) (y : Action n p Γ a s)
    (z : Action n p Γ b s) :
    Action n p Γ (.ite c a b) s := by
  rintro (_ | k) σ xs ys _ _ i h l r
  · cases l
  · change runStep p (interp p k) xs (.ite c a b) = _ at l
    change runStep p (interp p k) ys (.ite c a b) = _ at r
    rw [runStep] at l r
    obtain ⟨u, lu, l⟩ := onBool_ok l
    obtain ⟨v, rv, r⟩ := onBool_ok r
    cases (x k i h lu rv).eq
    cases u
    · exact z k i h l r
    · exact y k i h l r

theorem callAction {j es} (args : Terms n p Γ es ss) (e : nth p.acts j = some b)
    (body : Action n p ss.reverse b s) : Action n p Γ (.call j es) s := by
  rintro (_ | k) σ xs ys _ _ i h l r
  · cases l
  · change rnCall p (interp p k) xs j es = _ at l
    change rnCall p (interp p k) ys j es = _ at r
    unfold rnCall at l r
    obtain ⟨_, la, l⟩ := after_ok l
    obtain ⟨_, ra, r⟩ := after_ok r
    rw [e] at l r
    have a := (args k i h la ra).frame .nil
    rw [List.append_nil] at a
    exact body k i a l r

theorem branches {α} {f : α → Run} {xs us} (h : runs f xs = .done us false) :
    (∀ x ∈ xs, ∃ ws, f x = .done ws false) ∧
    ∀ u, u ∈ us ↔ ∃ x ∈ xs, ∃ ws, f x = .done ws false ∧ u ∈ ws := by
  induction xs generalizing us with
  | nil => cases h; simp
  | cons x xs ih =>
    rw [runs] at h
    cases a : f x with
    | gap => rw [a] at h; cases h
    | done ws b =>
      cases e : runs f xs with
      | gap => rw [a, e] at h; cases h
      | done vs d =>
        rw [a, e, Run.join, Run.done.injEq, Bool.or_eq_false_iff] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨all, each⟩ := ih e
        refine ⟨List.forall_mem_cons.mpr ⟨⟨_, a⟩, all⟩, fun u => ?_⟩
        rw [List.mem_append, each]
        simp [List.mem_cons, or_and_right, exists_or, a]

theorem together {α β} {r : α → β → Prop} {xs ys} {f : α → Run} {g : β → Run} {us vs σ}
    (m : MatchList r xs ys)
    (body : ∀ x ∈ xs, ∀ y, r x y → ∀ {ws zs}, f x = .done ws false → g y = .done zs false →
      MatchList (Pair n σ s) ws zs)
    (l : runs f xs = .done us false) (h : runs g ys = .done vs false) :
    MatchList (Pair n σ s) us vs := by
  obtain ⟨all, each⟩ := branches l
  obtain ⟨every, one⟩ := branches h
  constructor
  · intro u hu
    obtain ⟨x, mx, _, a, mu⟩ := (each u).mp hu
    obtain ⟨y, my, r⟩ := m.left x mx
    obtain ⟨_, b⟩ := every y my
    obtain ⟨v, mv, e⟩ := (body x mx y r a b).left u mu
    exact ⟨v, (one v).mpr ⟨y, my, _, b, mv⟩, e⟩
  · intro v hv
    obtain ⟨y, my, _, b, mv⟩ := (one v).mp hv
    obtain ⟨x, mx, r⟩ := m.right y my
    obtain ⟨_, a⟩ := all x mx
    obtain ⟨u, mu, e⟩ := (body x mx y r a b).right v mv
    exact ⟨u, (each u).mpr ⟨x, mx, _, a, mu⟩, e⟩

theorem alternatives {as} (all : ∀ a ∈ as, Action n p Γ a s) : Action n p Γ (.arms as) s := by
  rintro (_ | k) σ xs ys _ _ i h l r
  · cases l
  · have m : MatchList Eq as as := ⟨fun x e => ⟨x, e, rfl⟩, fun x e => ⟨x, e, rfl⟩⟩
    exact together (f := run p k xs) (g := run p k ys) m
      (fun x hx y e => by subst y; exact fun a b => all x hx k i h a b) l r

theorem anyOf (d : Domain n p Γ c t) (body : Action n p (t :: Γ) a s) :
    Action n p Γ (.any c a) s := by
  rintro (_ | k) σ xs ys _ _ i h l r
  · cases l
  · change runStep p (interp p k) xs (.any c a) = _ at l
    change runStep p (interp p k) ys (.any c a) = _ at r
    rw [runStep] at l r
    obtain ⟨_, la, l⟩ := after_ok l
    obtain ⟨_, ra, r⟩ := after_ok r
    exact together (f := fun x => run p k (x :: xs) a) (g := fun y => run p k (y :: ys) a)
      (d k i h la ra) (fun _ _ _ e {_ _} l r => body k i (.cons e h) l r) l r

theorem runs_clean {q : Program} {v} (ok : q.diagnostic v = .ok none) :
    ∃ ws, q.transition v = .done ws false ∧ q.edges v = dedup ws := by
  cases l : q.look v with
  | fault | gap => simp [Program.diagnostic, l] at ok
  | ok pair =>
    obtain ⟨ws, f⟩ := pair
    simp only [Program.diagnostic, l, Res.ok.injEq] at ok
    subst f
    refine ⟨ws, ?_, by simp only [Program.edges, l]⟩
    unfold Program.look at l
    split at l <;> try contradiction
    rename_i ys fault tr
    dsimp only at l
    cases fault <;> repeat' first | contradiction | (cases l <;> exact tr) | split at l

def Rule (q : Program) (n : Nat) (s : Shape) : Prop :=
  closedStarts (.of n) q s = true ∧
  ∃ body, nth q.prog.acts q.next = some body ∧ Action n q.prog [s] body s

theorem cleanSteps {q : Program} {σ u v} (proof : Rule q n s) (i : Permutation n σ)
    (pair : Pair n σ s u v) (a : q.diagnostic u = .ok none) (b : q.diagnostic v = .ok none) :
    MatchList (Pair n σ s) (q.edges u) (q.edges v) := by
  obtain ⟨_, body, next, step⟩ := proof
  obtain ⟨_, l, e⟩ := runs_clean a
  obtain ⟨_, r, f⟩ := runs_clean b
  unfold Program.transition at l r
  rw [call_run, next] at l r
  obtain ⟨left, right⟩ := step inner i (.cons pair .nil) l r
  rw [e, f]
  constructor <;> simp only [mem_dedup] <;> assumption

theorem symmetric {q : Program} (proof : Rule q n s) (safe : q.Safe) : Symmetric q n s := by
  have init := proof.1
  have paired : ∀ {σ u v}, Permutation n σ → Pair n σ s u v → Reached q u → Reached q v →
      MatchList (Pair n σ s) (q.edges u) (q.edges v) :=
    fun i pair ru rv => cleanSteps proof i pair (safe _ ru) (safe _ rv)
  have reached : ∀ {σ}, Permutation n σ → ∀ v, Reached q v →
      s.fits n v = true ∧ Reached q (s.ren (act σ) v) := by
    intro σ i v r
    induction r with
    | start m =>
      obtain ⟨fit, all⟩ := closedStarts_ren init m
      exact ⟨fit, .start (all σ i.perm)⟩
    | step r m ih =>
      obtain ⟨_, mem, fit, e⟩ := (paired i ⟨ih.1, rfl⟩ r ih.2).left _ m
      exact ⟨fit, e ▸ Reached.step ih.2 mem⟩
  refine ⟨fun v r => (reached (in_group (.refl _)) v r).1,
    fun σ h _ m => (closedStarts_ren init m).2 σ h, fun σ h v r => (reached (in_group h) v r).2,
    fun σ h v r w => ?_, fun σ h v r => (safe _ (reached (in_group h) v r).2).trans (safe v r).symm⟩
  obtain ⟨f, rv⟩ := reached (in_group h) v r
  have pair := paired (in_group h) ⟨f, rfl⟩ r rv
  constructor
  · intro m
    obtain ⟨u, mu, _, e⟩ := pair.right w m
    exact ⟨u, mu, e.symm⟩
  · rintro ⟨u, mu, rfl⟩
    obtain ⟨_, m, _, e⟩ := pair.left u mu
    exact e ▸ m

end F0.V11.Rename
