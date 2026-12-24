import SymFrame

/-!
# Sets by kinds of element

A recursive function can build a set of thousands of sequences. `cover` follows the function as `interp` does, but
says of the set only which kinds of element it has: a `Fam` is a term over cells of its own, with their domains and
linear facts. The sorted sequences up to length 8 are 8 kinds, one for each length. It also gives a few elements
that are there for sure, so that a proof can show one.

`cover_sound` says that the evaluation gives a list at this fuel, so it does not fault or run out, that every element
is of one of the kinds, and that the known elements are in it. A kind may allow more than the set has.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap)

structure Fam where
  cube : Cube
  term : Sv

structure Coll where
  fams : List Fam
  /-- Some elements that are there. -/
  has : List V

def Fam.Has (f : Fam) (v : V) : Prop := ∃ ρ, f.cube.Sat ρ ∧ f.term.inst ρ = v

def Coll.Of (k : Coll) (ws : List V) : Prop := (∀ w ∈ ws, ∃ f ∈ k.fams, f.Has w) ∧ ∀ v ∈ k.has, v ∈ ws

/-! ## Kinds with few cells -/

mutual
/-- The cells of a term in the order of their first use. -/
def Sv.cells : Sv → List Nat → List Nat
  | .cell i, is => if is.any (Nat.beq i) then is else is ++ [i]
  | .con _ as, is => cellsOf as is
  | .list xs, is => cellsOf xs is
  | _, is => is
def cellsOf : List Sv → List Nat → List Nat
  | [], is => is
  | s :: ss, is => cellsOf ss (s.cells is)
end

def placeOf (i : Nat) : List Nat → Option Nat
  | [] => none
  | j :: js => if Nat.beq i j then some 0 else (placeOf i js).map (· + 1)

mutual
/-- The term with each cell called by its place in `is`. -/
def Sv.renamed (is : List Nat) : Sv → Option Sv
  | .val v => some (.val v)
  | .cell i => (placeOf i is).map .cell
  | .con t as => (renamedAll is as).map (.con t)
  | .list xs => (renamedAll is xs).map .list
  | _ => none
def renamedAll (is : List Nat) : List Sv → Option (List Sv)
  | [] => some []
  | s :: ss => match s.renamed is, renamedAll is ss with
    | some t, some ts => some (t :: ts)
    | _, _ => none
end

def renamedTerms (is : List Nat) : List (Int × Nat) → Option (List (Int × Nat))
  | [] => some []
  | (a, i) :: ts => match placeOf i is, renamedTerms is ts with
    | some j, some us => some ((a, j) :: us)
    | _, _ => none

/-- Only the cells of the term, and the facts about nothing else. Two terms that were found in different ways then
are the same kind. The last line checks it, so nothing above has to be right. -/
def tidy (c : Cube) (s : Sv) : Fam :=
  let is := s.cells []
  match s.renamed is with
  | none => ⟨c, s⟩
  | some t =>
    let doms := is.map fun i => match nth c.doms i with
      | some (.fin vs) => .fin vs
      | some .int => .int
      | _ => .any
    let facts := c.facts.filterMap fun a => (renamedTerms is a.ts).map (Atom.mk a.k)
    let σ := is.map Sv.cell
    if c.seats σ ⟨doms, facts⟩ && c.fits σ t s then ⟨⟨doms, facts⟩, t⟩ else ⟨c, s⟩

theorem tidy_has {c : Cube} {ρ s} (sat : c.Sat ρ) : (tidy c s).Has (s.inst ρ) := by
  unfold tidy
  dsimp only
  split
  · exact ⟨ρ, sat, rfl⟩
  · split
    · rename_i ok
      simp only [Bool.and_eq_true] at ok
      exact ⟨_, seats_sound sat ok.1, fits_sound sat ok.2⟩
    · exact ⟨ρ, sat, rfl⟩

/-- Every element of the kind `f` is one of `g`. -/
def Fam.under (f g : Fam) : Bool :=
  let σ := (List.range f.cube.doms.length).map Sv.cell
  f.cube.seats σ g.cube && f.cube.fits σ g.term f.term

theorem under_has {f g : Fam} {v} (h : f.under g = true) : f.Has v → g.Has v := by
  rintro ⟨ρ, sat, rfl⟩
  simp only [Fam.under, Bool.and_eq_true] at h
  exact ⟨_, seats_sound sat h.1, fits_sound sat h.2⟩

/-- `gs`, and those of `fs` that are new. -/
def addFams : List Fam → List Fam → List Fam
  | [], gs => gs
  | f :: fs, gs => addFams fs (if gs.any (f.under ·) then gs else gs ++ [f])

theorem addFams_has {v} : ∀ {fs gs : List Fam}, ((∃ f ∈ fs, f.Has v) ∨ ∃ f ∈ gs, f.Has v) → ∃ f ∈ addFams fs gs, f.Has v
  | [], gs, h => by
    rcases h with ⟨f, m, _⟩ | h
    · cases m
    · exact h
  | f :: fs, gs, h => by
    refine addFams_has (fs := fs) ?_
    have keep : (∃ g ∈ gs, g.Has v) → ∃ g ∈ (if gs.any (f.under ·) then gs else gs ++ [f]), g.Has v := by
      rintro ⟨g, m, k⟩
      split
      · exact ⟨g, m, k⟩
      · exact ⟨g, List.mem_append_left _ m, k⟩
    rcases h with ⟨g, m, k⟩ | h
    · rcases List.mem_cons.mp m with rfl | m
      · right
        split
        · rename_i old
          obtain ⟨g', m', u⟩ := List.any_eq_true.mp old
          exact ⟨g', m', under_has u k⟩
        · exact ⟨g, List.mem_append_right _ List.mem_cons_self, k⟩
      · exact .inl ⟨g, m, k⟩
    · exact .inr (keep h)

/-! ## Following an expression -/

/-- Cells that hold a set, and what is known of it. The cell itself has the domain `any`, so `sev` cannot read it. -/
abbrev Shelf := List (Nat × Coll)

def onShelf (i : Nat) : Shelf → Option Coll
  | [] => none
  | (j, k) :: ks => if Nat.beq i j then some k else onShelf i ks

def Shelf.Holds (c : Cube) (ρ : Nat → V) (ks : Shelf) : Prop :=
  ∀ x ∈ ks, (nth c.doms x.1).isSome = true ∧ ∃ ws, ρ x.1 = .list ws ∧ x.2.Of ws

theorem shelf_sound {c : Cube} {ρ i k} : ∀ {ks : Shelf}, ks.Holds c ρ → onShelf i ks = some k →
    ∃ ws, ρ i = .list ws ∧ k.Of ws
  | [], _, h => by cases h
  | (j, k') :: ks, all, h => by
    unfold onShelf at h
    split at h
    · rename_i e
      cases Nat.eq_of_beq_eq_true e
      cases h
      exact (all _ List.mem_cons_self).2
    · exact shelf_sound (fun x m => all x (List.mem_cons_of_mem _ m)) h

/-- An environment for a cube that has none of its cells: known values, and from cell `m` on what is not known. -/
def carried (c : Cube) (m : Nat) : List Sv → List Sv
  | [] => []
  | s :: ss => (match s.known c with | some v => .val v | none => .cell m) :: carried c (m + 1) ss

theorem carried_inst {c : Cube} {ρ ρ'} (sat : c.Sat ρ) : ∀ {env m},
    (∀ j x, nth (insts ρ env) j = some x → ρ' (m + j) = x) → insts ρ' (carried c m env) = insts ρ env
  | [], _, _ => rfl
  | s :: ss, m, at_ => by
    have rest := carried_inst sat (env := ss) (m := m + 1) fun j x e => by
      rw [Nat.add_right_comm]; exact at_ (j + 1) x e
    simp only [carried, insts, rest]
    split
    · rename_i k; rw [known_sound sat k]; rfl
    · rw [show (Sv.cell m).inst ρ' = _ from at_ 0 _ rfl]

abbrev Coverer := Cube → Shelf → Nat → List Sv → Core → Option Coll

/-- An expression that `cover` should follow, and `sev` should not: it could list all elements. -/
def isSet : Core → Bool
  | .call .. | .op .toSet _ | .op .union _ | .collect .. | .var _ => true
  | _ => false

/-- A list whose length is known. -/
def coverList (c : Cube) (r : Sr) : Option Coll :=
  match sElements c r with
  | .ok ss => some ⟨addFams (ss.map (tidy c)) [], (knowns c ss).getD []⟩
  | _ => none

def coverIf (p : Prog) (rec : Coverer) (c : Cube) (ks : Shelf) (n : Nat) (env : List Sv) (b t e : Core) : Option Coll :=
  match (sev p c n env b).bind (Sv.truth c) with
  | .ok true => rec c ks n env t
  | .ok false => rec c ks n env e
  | _ => none

/-- The same where a linear question decides the condition. Both answers are taken. -/
def coverIte (p : Prog) (rec : Coverer) (c : Cube) (ks : Shelf) (n : Nat) (env : List Sv) (b t e : Core) : Option Coll :=
  match (sev p c n env b).bind (Sv.truth c) with
  | .need (.ask a) => match coverIf p rec (c.know a) ks n env b t e, coverIf p rec (c.know a.neg) ks n env b t e with
    | some x, some y => some ⟨addFams y.fams x.fams, []⟩
    | _, _ => none
  | _ => coverIf p rec c ks n env b t e

def coverEach (f : Fam → Option Coll) : List Fam → Option (List Fam)
  | [] => some []
  | x :: xs => match f x, coverEach f xs with
    | some k, some rest => some (addFams rest k.fams)
    | _, _ => none

/-- The body for an arbitrary element of the kind `f`. -/
def coverIn (rec : Coverer) (c : Cube) (n : Nat) (env : List Sv) (b : Core) (f : Fam) : Option Coll :=
  if f.cube.wf && f.term.wf f.cube then
    rec (f.cube.add (env.map fun _ => .any)) [] n (f.term :: carried c f.cube.doms.length env) b
  else none

/-- What the body gives for this element, if that is known. -/
def coverOne (p : Prog) (c : Cube) (n : Nat) (env : List Sv) (b : Core) : List V → List V
  | [] => []
  | v :: _ => match sElements c (sev p c n (.val v :: env) b) with
    | .ok ss => (knowns c ss).getD []
    | _ => []

/-- One new cell stands for every element of a domain that is known. -/
def coverKnown (p : Prog) (rec : Coverer) (c : Cube) (ks : Shelf) (n : Nat) (env : List Sv) (d b : Core) : Option Coll :=
  match sElements c (sev p c n env d) with
  | .ok ss => match knowns c ss with
    | some vs => if c.wf && wfs c env then match rec (c.add [.fin vs]) ks n (.cell c.doms.length :: env) b with
        | some k => some ⟨k.fams, coverOne p c n env b vs⟩
        | none => none
      else none
    | none => none
  | _ => none

def coverCollect (p : Prog) (rec : Coverer) (c : Cube) (ks : Shelf) (n : Nat) (env : List Sv) (d b : Core) : Option Coll :=
  if isSet d then match rec c ks n env d with
    | some k => (coverEach (coverIn rec c n env b) k.fams).map fun fs => ⟨fs, []⟩
    | none => none
  else coverKnown p rec c ks n env d b

def coverLet (p : Prog) (rec : Coverer) (c : Cube) (ks : Shelf) (n : Nat) (env : List Sv) (a b : Core) : Option Coll :=
  if isSet a then match rec c ks n env a with
    | some k => if c.wf && wfs c env then
        rec (c.add [.any]) ((c.doms.length, k) :: ks) n (.cell c.doms.length :: env) b else none
    | none => none
  else match sev p c n env a with
    | .ok s => rec c ks n (s :: env) b
    | _ => none

def coverStep (p : Prog) (rec : Coverer) (c : Cube) (ks : Shelf) (n : Nat) (env : List Sv) : Core → Option Coll
  | .var i => match nth env i with
    | some (.cell j) => onShelf j ks
    | _ => none
  | .op .toSet [a] => rec c ks n env a
  | .op .union [a, b] => match rec c ks n env a, rec c ks n env b with
    | some x, some y => some ⟨addFams y.fams x.fams, x.has ++ y.has⟩
    | _, _ => none
  | .ite b t e => coverIte p rec c ks n env b t e
  | .let_ a b => coverLet p rec c ks n env a b
  | .call f args => match sEvals (sev p c n env) args, nth p.funcs f with
    | .ok ss, some b => rec c ks n (sFrame ss []) b
    | _, _ => none
  | .collect d b => coverCollect p rec c ks n env d b
  | .list es => coverList c (sev p c (n + 1) env (.list es))
  | .lit v => coverList c (.ok (.val v))
  | _ => none

/-- `n` is the fuel of the expression, as in `interp`. The first number bounds the depth of this function. -/
def cover (p : Prog) : Nat → Coverer
  | 0, _, _, _, _, _ => none
  | k + 1, c, ks, n, env, e => match n with
    | 0 => none
    | n + 1 => coverStep p (cover p k) c ks n env e

/-! ## Soundness -/

def Covers (p : Prog) (rec : Coverer) : Prop :=
  ∀ {c ks n env e k ρ}, c.Sat ρ → Shelf.Holds c ρ ks → rec c ks n env e = some k →
    ∃ ws, eval p n (env.map (Sv.inst ρ)) e = .ok (.list ws) ∧ k.Of ws

theorem coverList_sound {c : Cube} {ρ r s k} (sat : c.Sat ρ) (a : Agrees (Sv.inst ρ) r s)
    (h : coverList c s = some k) : ∃ ws, r = .ok (.list ws) ∧ k.Of ws := by
  unfold coverList at h
  split at h <;> cases h
  rename_i ss e
  have d := elements_agrees sat a
  rw [e] at d
  have shape : r = .ok (.list (insts ρ ss)) := by
    cases r with
    | ok v => cases v with
      | list ws => rw [show insts ρ ss = ws from ((Res.ok.inj d).symm)]
      | _ => cases d
    | fault => cases d
    | gap => cases d
  refine ⟨_, shape, fun w m => ?_, fun v m => ?_⟩
  · rw [insts_map] at m
    obtain ⟨s, here, rfl⟩ := List.mem_map.mp m
    exact addFams_has (.inl ⟨_, List.mem_map_of_mem here, tidy_has sat⟩)
  · cases known : knowns c ss with
    | none => rw [known] at m; cases m
    | some vs => rw [known] at m; rwa [knowns_sound sat known]

theorem coverIf_sound {p : Prog} {rec : Coverer} (ih : Covers p rec) {c ks n env b t e k ρ} (sat : c.Sat ρ)
    (shelf : Shelf.Holds c ρ ks) (h : coverIf p rec c ks n env b t e = some k) :
    ∃ ws, eval p (n + 1) (env.map (Sv.inst ρ)) (.ite b t e) = .ok (.list ws) ∧ k.Of ws := by
  have one := truth_cases sat (sev_agrees (p := p) (n := n) (env := env) (e := b) sat)
  change ∃ ws, onBool (eval p n _ b) (fun _ => eval p n _ t) (fun _ => eval p n _ e) .fault .gap = _ ∧ _
  unfold coverIf at h
  split at h <;> try contradiction
  · rename_i v; rw [v] at one; rw [show eval p n _ b = _ from one]; exact ih sat shelf h
  · rename_i v; rw [v] at one; rw [show eval p n _ b = _ from one]; exact ih sat shelf h

theorem coverIte_sound {p : Prog} {rec : Coverer} (ih : Covers p rec) {c ks n env b t e k ρ} (sat : c.Sat ρ)
    (shelf : Shelf.Holds c ρ ks) (h : coverIte p rec c ks n env b t e = some k) :
    ∃ ws, eval p (n + 1) (env.map (Sv.inst ρ)) (.ite b t e) = .ok (.list ws) ∧ k.Of ws := by
  unfold coverIte at h
  split at h
  · rename_i a _
    split at h <;> cases h
    rename_i x y hx hy
    by_cases yes : a.Holds ρ
    · obtain ⟨ws, v, all, _⟩ := coverIf_sound ih (sat_know sat yes) shelf hx
      exact ⟨ws, v, fun w m => addFams_has (.inr (all w m)), by simp⟩
    · obtain ⟨ws, v, all, _⟩ := coverIf_sound ih (sat_know sat (neg_holds.mpr yes)) shelf hy
      exact ⟨ws, v, fun w m => addFams_has (.inl (all w m)), by simp⟩
  · exact coverIf_sound ih sat shelf h

/-- If the body gives a list for each element, the comprehension has the elements of those lists. -/
theorem gather_lists {f : V → Res V} : ∀ {vs : List V}, (∀ v ∈ vs, ∃ xs, f v = .ok (.list xs)) →
    ∃ ys, gather f vs = .ok ys ∧ ∀ y, y ∈ ys ↔ ∃ v ∈ vs, ∃ xs, f v = .ok (.list xs) ∧ y ∈ xs
  | [], _ => ⟨[], rfl, by simp⟩
  | v :: vs, h => by
    obtain ⟨xs, e⟩ := h v List.mem_cons_self
    obtain ⟨ys, e', all⟩ := gather_lists (vs := vs) fun w m => h w (List.mem_cons_of_mem _ m)
    refine ⟨xs ++ ys, by simp only [gather, e, e'], fun y => ?_⟩
    simp only [List.mem_append, all, List.mem_cons, exists_eq_or_imp, e, Res.ok.injEq, V.list.injEq, exists_eq_left']

theorem coverEach_sound {f : Fam → Option Coll} {v} : ∀ {gs fs}, coverEach f gs = some fs →
    (∃ g ∈ gs, ∃ k, f g = some k ∧ ∃ h ∈ k.fams, h.Has v) → ∃ h ∈ fs, h.Has v
  | [], _, _, h => by obtain ⟨_, m, _⟩ := h; cases m
  | g :: gs, fs, e, h => by
    unfold coverEach at e
    split at e <;> cases e
    rename_i k rest hk hr
    obtain ⟨g', m, k', e', has⟩ := h
    rcases List.mem_cons.mp m with rfl | m
    · cases hk.symm.trans e'; exact addFams_has (.inr has)
    · exact addFams_has (.inl (coverEach_sound hr ⟨g', m, k', e', has⟩))

theorem coverEach_all {f : Fam → Option Coll} : ∀ {gs fs}, coverEach f gs = some fs → ∀ g ∈ gs, ∃ k, f g = some k
  | [], _, _, _, m => by cases m
  | g :: gs, fs, e, g', m => by
    unfold coverEach at e
    split at e <;> cases e
    rename_i k rest hk hr
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨k, hk⟩
    · exact coverEach_all hr g' m

theorem fill_any : ∀ {env : List Sv} {vs : List V}, vs.length = env.length → Fill (env.map fun _ => .any) vs
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: env, _ :: vs, h => .any (fill_any (env := env) (by simpa using h))

theorem shelf_add {c : Cube} {ρ ds ws} {ks : Shelf} (h : ks.Holds c ρ) : ks.Holds (c.add ds) (extend ρ c.doms.length ws) :=
  fun x m => by
    obtain ⟨here, vs, e, of_⟩ := h x m
    refine ⟨?_, vs, (same_extend _ here).trans e, of_⟩
    have := below here
    simp only [Cube.add, nth_get, List.getElem?_append_left this]
    rwa [← nth_get]

theorem coverIn_sound {p : Prog} {rec : Coverer} (ih : Covers p rec) {c n env b f k ρ w} (sat : c.Sat ρ)
    (h : coverIn rec c n env b f = some k) (is : f.Has w) :
    ∃ ws, eval p n (w :: env.map (Sv.inst ρ)) b = .ok (.list ws) ∧ k.Of ws := by
  unfold coverIn at h
  split at h <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨ρ', sat', rfl⟩ := is
  have more := sat_add sat' ok.1 (fill_any (env := env) (vs := insts ρ env) (by simp [insts_map]))
  have := ih more (fun _ m => by cases m) h
  rw [← insts_map] at this ⊢
  simp only [insts, same_inst same_extend ok.2, carried_inst sat fun j x => extend_at] at this
  exact this

theorem coverOne_sound {p : Prog} {c n env b vs ρ} (sat : c.Sat ρ) : ∀ x ∈ coverOne p c n env b vs,
    ∃ v ∈ vs, ∀ xs, eval p n (v :: env.map (Sv.inst ρ)) b = .ok (.list xs) → x ∈ xs := by
  intro x m
  unfold coverOne at m
  split at m
  · cases m
  · rename_i v _
    split at m
    · rename_i ss e
      have d := elements_agrees sat (sev_agrees (p := p) (n := n) (env := .val v :: env) (e := b) sat)
      rw [e] at d
      cases known : knowns c ss with
      | none => rw [known] at m; cases m
      | some us =>
        rw [known] at m
        refine ⟨v, List.mem_cons_self, fun xs val => ?_⟩
        rw [List.map_cons, show (Sv.val v).inst ρ = v from rfl, val] at d
        cases (Res.ok.inj d)
        rwa [knowns_sound sat known]
    · cases m

theorem coverKnown_sound {p : Prog} {rec : Coverer} (ih : Covers p rec) {c ks n env d b k ρ} (sat : c.Sat ρ)
    (shelf : Shelf.Holds c ρ ks) (h : coverKnown p rec c ks n env d b = some k) :
    ∃ ws, eval p (n + 1) (env.map (Sv.inst ρ)) (.collect d b) = .ok (.list ws) ∧ k.Of ws := by
  unfold coverKnown at h
  split at h <;> try contradiction
  rename_i ss e
  split at h <;> try contradiction
  rename_i vs known
  split at h <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true] at ok
  split at h <;> cases h
  rename_i k' body
  have d' := elements_agrees sat (sev_agrees (p := p) (n := n) (env := env) (e := d) sat)
  rw [e] at d'
  have d' : elements (eval p n (env.map (Sv.inst ρ)) d) = .ok vs := by rw [← knowns_sound sat known]; exact d'
  have each : ∀ v ∈ vs, ∃ xs, eval p n (v :: env.map (Sv.inst ρ)) b = .ok (.list xs) ∧ k'.Of xs := fun v m => by
    have := ih (sat_add sat ok.1 (.cons m .nil)) (shelf_add shelf) body
    rw [← insts_map] at this ⊢
    simp only [insts, same_insts same_extend ok.2, show (Sv.cell c.doms.length).inst (extend ρ c.doms.length [v]) = v
      from extend_at (j := 0) rfl] at this
    exact this
  obtain ⟨ys, g, all⟩ := gather_lists (f := fun v => eval p n (v :: env.map (Sv.inst ρ)) b)
    fun v m => (each v m).imp fun _ h => h.1
  refine ⟨ys, ?_, fun y m => ?_, fun x m => ?_⟩
  · change (elements (eval p n _ d)).bind _ = _
    rw [d']
    change (gather (fun v => eval p n (v :: env.map (Sv.inst ρ)) b) vs).bind _ = _
    rw [g]; rfl
  · obtain ⟨v, m, xs, val, m'⟩ := (all y).mp m
    obtain ⟨xs', val', of_⟩ := each v m
    cases val.symm.trans val'
    exact of_.1 y m'
  · obtain ⟨v, m, there_⟩ := coverOne_sound sat x m
    obtain ⟨xs, val, _⟩ := each v m
    exact (all x).mpr ⟨v, m, xs, val, there_ xs val⟩

theorem coverCollect_sound {p : Prog} {rec : Coverer} (ih : Covers p rec) {c ks n env d b k ρ} (sat : c.Sat ρ)
    (shelf : Shelf.Holds c ρ ks) (h : coverCollect p rec c ks n env d b = some k) :
    ∃ ws, eval p (n + 1) (env.map (Sv.inst ρ)) (.collect d b) = .ok (.list ws) ∧ k.Of ws := by
  unfold coverCollect at h
  split at h
  · split at h <;> try contradiction
    rename_i dom hd
    obtain ⟨fs, he, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨vs, val, of_⟩ := ih sat shelf hd
    have each : ∀ v ∈ vs, ∃ f ∈ dom.fams, ∃ k, coverIn rec c n env b f = some k ∧
        ∃ xs, eval p n (v :: env.map (Sv.inst ρ)) b = .ok (.list xs) ∧ k.Of xs := fun v m => by
      obtain ⟨f, mf, is⟩ := of_.1 v m
      obtain ⟨k, hk⟩ := coverEach_all he f mf
      exact ⟨f, mf, k, hk, coverIn_sound ih sat hk is⟩
    obtain ⟨ys, g, all⟩ := gather_lists (f := fun v => eval p n (v :: env.map (Sv.inst ρ)) b)
      fun v m => let ⟨_, _, _, _, xs, e, _⟩ := each v m; ⟨xs, e⟩
    refine ⟨ys, ?_, fun y m => ?_, fun _ m => by cases m⟩
    · change (elements (eval p n _ d)).bind _ = _
      rw [val]
      change (gather (fun v => eval p n (v :: env.map (Sv.inst ρ)) b) vs).bind _ = _
      rw [g]; rfl
    · obtain ⟨v, m, xs, e, m'⟩ := (all y).mp m
      obtain ⟨f, mf, k, hk, xs', e', of'⟩ := each v m
      cases e.symm.trans e'
      exact coverEach_sound he ⟨f, mf, k, hk, of'.1 y m'⟩
  · exact coverKnown_sound ih sat shelf h

theorem coverLet_sound {p : Prog} {rec : Coverer} (ih : Covers p rec) {c ks n env a b k ρ} (sat : c.Sat ρ)
    (shelf : Shelf.Holds c ρ ks) (h : coverLet p rec c ks n env a b = some k) :
    ∃ ws, eval p (n + 1) (env.map (Sv.inst ρ)) (.let_ a b) = .ok (.list ws) ∧ k.Of ws := by
  change ∃ ws, (eval p n _ a).bind (fun v => eval p n (v :: _) b) = _ ∧ _
  unfold coverLet at h
  split at h
  · split at h <;> try contradiction
    rename_i k' ha
    split at h <;> try contradiction
    rename_i ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨vs, val, of_⟩ := ih sat shelf ha
    rw [val]
    have new : extend ρ c.doms.length [.list vs] c.doms.length = .list vs := extend_at (j := 0) rfl
    have := ih (sat_add sat ok.1 (.any .nil)) (ks := (c.doms.length, k') :: ks) (fun x m => by
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨by simp [Cube.add, nth_get], vs, new, of_⟩
      · exact shelf_add shelf x m) h
    rw [← insts_map] at this ⊢
    simp only [insts, same_insts same_extend ok.2, Sv.inst, new] at this
    exact this
  · split at h <;> try contradiction
    rename_i s e
    rw [sev_ok sat e]
    exact ih (env := s :: env) sat shelf h

theorem coverStep_sound {p : Prog} {rec : Coverer} (ih : Covers p rec) {c ks n env e k ρ} (sat : c.Sat ρ)
    (shelf : Shelf.Holds c ρ ks) (h : coverStep p rec c ks n env e = some k) :
    ∃ ws, eval p (n + 1) (env.map (Sv.inst ρ)) e = .ok (.list ws) ∧ k.Of ws := by
  unfold coverStep at h
  split at h
  · rename_i i
    split at h <;> try contradiction
    rename_i j e
    obtain ⟨ws, v, of_⟩ := shelf_sound shelf h
    refine ⟨ws, ?_, of_⟩
    change (match nth (env.map (Sv.inst ρ)) i with | some v => Res.ok v | none => _) = _
    rw [nth_map, e]
    exact congrArg Res.ok v
  · rename_i a
    obtain ⟨ws, v, all, has⟩ := ih sat shelf h
    refine ⟨toSet ws, ?_, fun w m => all w (mem_toSet.mp m), fun v m => mem_toSet.mpr (has v m)⟩
    change (evals (eval p n _) [a]).bind (apply .toSet) = _
    simp only [evals, v, Res.bind]; rfl
  · rename_i a b
    split at h <;> cases h
    rename_i x y hx hy
    obtain ⟨us, u, allu, hasu⟩ := ih sat shelf hx
    obtain ⟨vs, v, allv, hasv⟩ := ih sat shelf hy
    refine ⟨toSet (us ++ vs), ?_, fun w m => ?_, fun v m => mem_toSet.mpr ?_⟩
    · change (evals (eval p n _) [a, b]).bind (apply .union) = _
      simp only [evals, u, v, Res.bind]; rfl
    · rcases List.mem_append.mp (mem_toSet.mp m) with m | m
      · exact addFams_has (.inr (allu w m))
      · exact addFams_has (.inl (allv w m))
    · rcases List.mem_append.mp m with m | m
      · exact List.mem_append_left _ (hasu v m)
      · exact List.mem_append_right _ (hasv v m)
  · exact coverIte_sound ih sat shelf h
  · exact coverLet_sound ih sat shelf h
  · rename_i f args
    split at h <;> try contradiction
    rename_i ss b k' found
    have a' := evals_agrees (es := args) fun e => sev_agrees (p := p) (n := n) (env := env) (e := e) sat
    rw [k'] at a'
    have := ih (env := sFrame ss []) sat shelf h
    rw [← insts_map, ← frame_insts] at this
    change ∃ ws, (evals (eval p n _) args).bind _ = _ ∧ _
    rw [show evals _ _ = _ from a']
    simp only [Res.bind, found]
    exact this
  · exact coverCollect_sound ih sat shelf h
  · exact coverList_sound sat (sev_agrees sat) h
  · exact coverList_sound (s := .ok (.val _)) sat rfl h
  · cases h

theorem cover_sound {p : Prog} : ∀ {k}, Covers p (cover p k)
  | 0, _, _, _, _, _, _, _, _, _, h => by cases h
  | k + 1, _, _, n, _, _, _, _, sat, shelf, h => by
    cases n with
    | zero => cases h
    | succ n => exact coverStep_sound (cover_sound (k := k)) sat shelf h

end F0.V11.Sym
