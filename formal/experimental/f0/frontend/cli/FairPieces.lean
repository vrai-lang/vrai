import V11FairRefineCert

/-! Replay a fair request in pieces. The order proof is small, but storing a
    literal list of all marked edges per clause can exhaust the elaborator.
    Reconstruct the lists in the proof instead, using the same arcTo and
    Empty.check as FairProof.dead. -/
namespace F0.V11.FairPieces

/-- Check both indexes while visiting a state. The checks on the entries
themselves still range over the entire lists, including any extra entries. -/
def indexed (p : FairProof) (v : V) : Bool :=
  (p.ways.find v).isSome && p.covers (.node .leaf v .leaf)

theorem indexes {p : FairProof} {t : Tree} (h : t.every (indexed p) = true) :
    (t.every fun v => (p.ways.find v).isSome) = true ∧ p.covers t = true := by
  induction t with
  | leaf => exact ⟨rfl, rfl⟩
  | node l v r left right =>
    simp only [Tree.every, indexed, FairProof.covers, Bool.and_eq_true, true_and, and_true] at *
    obtain ⟨a, ⟨b, c⟩, d⟩ := h
    exact ⟨⟨(left a).1, b, (right d).1⟩, (left a).2, c, (right d).2⟩

/-- Descend the map before listing its entries. The row separating two
subtrees travels with the right half, ahead of its first entry. -/
structure Rows (α : Type) where
  before : List (V × α)
  tree : Map α

def rows {α : Type} (m : Map α) : Rows α := ⟨[], m⟩

def Rows.toList {α : Type} (xs : Rows α) := xs.before ++ xs.tree.toList

def Rows.split {α : Type} (xs : Rows α) : Rows α × Rows α :=
  match xs.tree with
  | .leaf => (xs, rows .leaf)
  | .node l v a r => (⟨xs.before, l⟩, ⟨[(v, a)], r⟩)

theorem halves {α : Type} {xs : Rows α} {test : V × α → Bool}
    (l : xs.split.1.toList.all test = true) (r : xs.split.2.toList.all test = true) :
    xs.toList.all test = true := by
  have eq : xs.split.1.toList ++ xs.split.2.toList = xs.toList := by
    cases xs with
    | mk before t => cases t <;> simp [Rows.split, Rows.toList, rows, Map.toList]
  rw [← eq, List.all_append, l, r]
  rfl

private theorem combine {cs : List Cond} {e : Empty} {xs ys : List Arc}
    (a : e.check cs xs = true) (b : e.check cs ys = true) : e.check cs (xs ++ ys) = true := by
  induction e generalizing xs ys with
  | done => simp [Empty.check] at *; simp [a, b]
  | often => simp only [Empty.check, List.all_append, Bool.and_eq_true] at *; exact ⟨a.1, a.2, b.2⟩
  | strong i t rest ih =>
    simp only [Empty.check, List.all_append, List.filter_append, Bool.and_eq_true] at *
    exact ⟨⟨a.1.1, a.1.2, b.1.2⟩, ih a.2 b.2⟩
  | split cut low high l r =>
    simp only [Empty.check, List.all_append, List.filter_append, Bool.and_eq_true] at *
    exact ⟨⟨⟨a.1.1, b.1.1⟩, l a.1.2 b.1.2⟩, r a.2 b.2⟩

private theorem collect {cs : List Cond} {e : Empty} (zero : e.check cs [] = true)
    (rows : List (Option (List Arc))) (ok : ∀ x ∈ rows, x.any (e.check cs) = true) :
    ∃ es, joined rows = some es ∧ e.check cs es = true := by
  induction rows with
  | nil => exact ⟨[], rfl, zero⟩
  | cons x xs ih =>
    have first := ok x List.mem_cons_self
    obtain ⟨es, h, dead⟩ := ih fun y hy => ok y (List.mem_cons_of_mem _ hy)
    cases x with
    | none => cases first
    | some ys => exact ⟨ys ++ es, by simp only [joined, h], combine first dead⟩

private def order (p : FairProof) (i : Nat) : Empty := (p.graphs[i]?.getD ([], .done)).2

def valid (c : FairContext) (f : FairRefined) (p : FairProof) : Bool :=
  f.goals.fairness.clauses.zipIdx.all fun (k, i) => (order p i).check (condsOf c k.strong) []

/-- A station already records the legal steps. Extra ways may have no
    station, in which case keep the original computation. -/
def way (c : FairContext) (paths : Map Way) (stations : Map Station) (x : V × Way) : Bool :=
  leads c.temporal paths x.1 x.2 (match stations.find x.1 with
    | some s => s.next
    | none => legal.steps c.program x.1)

theorem ways {c : FairContext} {f : FairRefined} {p : FairProof}
    (stations : p.stations.toList.all (stationOk c f) = true)
    (h : p.ways.toList.all (way c p.ways p.stations) = true) :
    p.ways.toList.all (fun x => leads c.temporal p.ways x.1 x.2) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have ok := List.all_eq_true.mp h x hx
  unfold way at ok
  split at ok
  · rename_i s found
    have good := List.all_eq_true.mp stations _ (Map.mem_of_find found)
    simp only [stationOk, Bool.and_eq_true] at good
    rw [← alike_eq good.1.2] at ok
    exact ok
  · exact ok

def edges (c : FairContext) (f : FairRefined) (p : FairProof) (x : V × Station) : Bool :=
  f.goals.fairness.clauses.zipIdx.all fun (k, i) =>
    (x.1 :: x.2.next).all fun w =>
      (p.arcTo c i k.strong x.2 w).any ((order p i).check (condsOf c k.strong))

private theorem assemble {c : FairContext} {f : FairRefined} {p : FairProof}
    (v : valid c f p = true) (h : p.stations.toList.all (edges c f p) = true) :
    ∀ (ks : List Clause) (i : Nat), (∀ j, ks[j]? = f.goals.fairness.clauses[i+j]?) →
      ∃ gs, p.dead c i ks gs = true := by
  intro ks
  induction ks with
  | nil => exact fun _ _ => ⟨[], rfl⟩
  | cons k ks ih =>
    intro i atIndex
    have mem : (k, i) ∈ f.goals.fairness.clauses.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using (atIndex 0).symm)
    have zero : (order p i).check (condsOf c k.strong) [] = true := List.all_eq_true.mp v _ mem
    have piece : ∃ es, p.arcs c i k.strong = some es ∧ (order p i).check (condsOf c k.strong) es = true := by
      refine collect zero _ ?_
      intro x hx
      obtain ⟨s, hs, hxs⟩ := List.mem_flatMap.mp hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hxs
      have one := List.all_eq_true.mp h _ hs
      unfold edges at one
      exact List.all_eq_true.mp (List.all_eq_true.mp one _ mem) _ hw
    obtain ⟨es, a, e⟩ := piece
    obtain ⟨gs, rest⟩ := ih (i+1) fun j => by
      rw [show i+1+j = i+(j+1) by omega, ← atIndex]
      rfl
    exact ⟨(es, order p i) :: gs, by simp only [FairProof.dead, a, decide_true, e, rest, Bool.and_self]⟩

theorem proves {c : FairContext} {k all p f} (here : c.at_ k = some f)
    (closed : closes c.temporal all p.ways = true) (covers : p.covers all = true)
    (stations : p.stations.toList.all (stationOk c f) = true) (images : p.images.toList.all (imageOk f) = true)
    (v : valid c f p = true) (h : p.stations.toList.all (edges c f p) = true) :
    ∃ proof, provesF c k all proof = true := by
  obtain ⟨gs, dead⟩ := assemble v h f.goals.fairness.clauses 0 (fun j => by simp)
  let q := { p with graphs := gs }
  have same : ∀ i ks xs, p.dead c i ks xs = q.dead c i ks xs := by
    intro i ks
    induction ks generalizing i with
    | nil => intro xs; rfl
    | cons k ks ih =>
      intro xs
      cases xs with
      | nil => rfl
      | cons x xs => simp only [FairProof.dead, ih]; rfl
  rw [same] at dead
  exact ⟨q, provesF_of here closed covers stations images dead⟩

end F0.V11.FairPieces
