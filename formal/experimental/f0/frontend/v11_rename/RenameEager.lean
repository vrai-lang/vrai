import RenameSource

/-!
# Quantifiers that evaluate their whole domain

RFD0007 can require evaluating elements that V11Core's quantifier skips.
Use the same evaluator, but collect all the Boolean answers first. A fault
or gap in the tail of a collection propagates even with a decisive head.

This is an additional check on the *loaded* program. At this level types
of binders have been erased. Check every quantifier, even on ranges.
Leave choices and sums unsupported instead of assuming the ordinary
evaluation order is safe for them.
-/

namespace F0.V11.Rename.Eager

mutual
def expr : Nat → Core → Core
  | 0, _ => .unused
  | k+1, e =>
    let go := expr k
    match e with
    | .all d b => .all (.collect (go d) (.list [go b])) (.var 0)
    | .exists_ d b => .exists_ (.collect (go d) (.list [go b])) (.var 0)
    | .op .sum _ | .choose .. => .unused
    | .op o es => .op o (es.map go)
    | .con j es => .con j (es.map go)
    | .list es => .list (es.map go)
    | .call j es => .call j (es.map go)
    | .let_ a b => .let_ (go a) (go b)
    | .ite a b c => .ite (go a) (go b) (go c)
    | .collect d b => .collect (go d) (go b)
    | .match_ a bs => .match_ (go a) (bs.map fun (p, g, b) => (p, g.map go, go b))
    | .enabled a => .enabled (action k a)
    | .store t a => .store t (go a)
    | .lit _ | .var _ | .unused => e
def action : Nat → Act → Act
  | 0, _ => .unused
  | k+1, a =>
    let go := expr k
    let act := action k
    match a with
    | .ret e => .ret (go e)
    | .require c b => .require (go c) (act b)
    | .let_ c b => .let_ (go c) (act b)
    | .any d b => .any (go d) (act b)
    | .ite c a b => .ite (go c) (act a) (act b)
    | .bind a b => .bind (act a) (act b)
    | .arms bs => .arms (bs.map act)
    | .call j es => .call j (es.map go)
    | .match_ part a bs => .match_ part (go a) (bs.map fun (p, g, b) => (p, g.map go, act b))
    | .unused => .unused
end

/-- On a successful run, the list being quantified over required a
successful body evaluation even at the very last element of the input. -/
theorem visited {p k env d b vs}
    (h : eval p (k + 3) env (.collect d (.list [b])) = .ok (.list vs)) :
    ∃ xs, elements (eval p (k + 2) env d) = .ok xs ∧
      ∀ v ∈ xs, ∃ w, eval p (k + 1) (v :: env) b = .ok w := by
  change evCollect (eval p (k + 2)) env d (.list [b]) = _ at h
  unfold evCollect at h
  obtain ⟨xs, domain, h⟩ := success h
  obtain ⟨_, answers, _⟩ := success h
  refine ⟨xs, domain, ?_⟩
  intro v m
  obtain ⟨_, answer⟩ := (collected answers).1 v m
  change (evals (eval p (k + 1) (v :: env)) [b]).bind _ = _ at answer
  rw [evals] at answer
  cases e : eval p (k + 1) (v :: env) b with
  | ok w => exact ⟨w, rfl⟩
  | _ => rw [e] at answer; cases answer

def compiled (p : Prog) : Prog :=
  { p with funcs := p.funcs.map (expr depth), acts := p.acts.map (action depth) }

def program (p : Program) : Program := { p with prog := compiled p.prog }

/-- Ordered successor lists, including duplicates, and all diagnostics. -/
def Agreement (p : Program) : Prop :=
  ∀ v, Reached p v → (program p).look v = p.look v

variable {p : Program}

theorem edges (a : Agreement p) {v} (r : Reached p v) :
    (program p).edges v = p.edges v := by rw [Program.edges, a v r]; rfl

theorem reach (a : Agreement p) (v) : Reached (program p) v ↔ Reached p v := by
  constructor
  · intro h
    induction h with
    | start m => exact .start m
    | step _ m ih => exact .step ih (by rwa [edges a ih] at m)
  · intro h
    induction h with
    | start m => exact .start m
    | step r m ih => exact .step ih (by rwa [edges a r])

theorem safe (a : Agreement p) (h : p.Safe) : (program p).Safe := by
  intro v r
  have m := (reach a v).mp r
  rw [Program.diagnostic, a _ m]
  exact h v m

theorem laws {fs} (a : Agreement p) (h : Laws p fs) : Laws (program p) fs := by
  intro f m
  have l := h f m
  refine ⟨fun v r => l.fits _ ((reach a v).mp r), l.starts,
    fun σ i v r => (reach a _).mpr (l.reached σ i v ((reach a v).mp r)), ?_, ?_⟩
  · intro σ i v r w
    have u := (reach a v).mp r
    rw [edges a u, edges a (l.reached σ i v u)]
    exact l.steps σ i v u w
  · intro σ i v r
    have u := (reach a v).mp r
    simp only [Program.diagnostic, a v u, a _ (l.reached σ i v u)]
    exact l.failure σ i v u

/-- Same graph, complete setting, same starts, both evaluation orders. -/
def Checked (g : Surface.Graph) (m : String) (names : List Grouping) : Prop :=
  ∃ p fs, read g m = .ok (p, fs) ∧ fs.map Prod.fst = names ∧
    p.Safe ∧ Laws p fs ∧ Agreement p ∧ (program p).Safe ∧
    (∀ v, Reached (program p) v ↔ Reached p v) ∧
    ∀ f, Product fs f → Preserves (program p) f

theorem checked {g m names} (h : ∃ p fs, read g m = .ok (p, fs) ∧ fs.map Prod.fst = names ∧
    p.Safe ∧ Laws p fs ∧ ∀ f, Product fs f → Preserves p f)
    (ok : ∀ p fs, read g m = .ok (p, fs) → Agreement p) : Checked g m names := by
  obtain ⟨p, fs, e, ns, good, symm, _⟩ := h
  have a := ok p fs e
  exact ⟨p, fs, e, ns, good, symm, a, safe a good, reach a, fun _ => product (laws a symm)⟩

def readEager (g : Surface.Graph) (m : String) : Option Program :=
  match read g m with
  | .ok (p, _) => some (program p)
  | _ => none

theorem byEquality {g m}
    (same : readEager g m = (read g m).toOption.map Prod.fst) :
    ∀ p fs, read g m = .ok (p, fs) → Agreement p := by
  intro p fs e v _
  simp only [readEager, e, Except.toOption, Option.map, Option.some.injEq] at same
  rw [same]

end F0.V11.Rename.Eager
