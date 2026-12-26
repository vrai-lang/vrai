import RenameSource

/-!
# What keeping one state per key preserves

Spock explores an actual state, which need not be the least renaming
it uses as the key. We use no particular ordering of the queue. The
premises about key selection and completion of the search are explicit.
-/

namespace F0.V11.Rename

variable {q : Program} {fs : List Factor} {x y z : V}

def Image (fs : List Factor) (x y : V) : Prop := ∃ f, Product fs f ∧ f x = y

theorem Product.thenProduct {f g} (p : Product fs f) (r : Product fs g) :
    Product fs (g ∘ f) := by
  induction r with
  | identity => exact p
  | @apply h j _ move ih => exact Product.apply (f := h ∘ f) (g := j) ih move

theorem Image.trans (a : Image fs x y) (b : Image fs y z) : Image fs x z := by
  obtain ⟨f, p, rfl⟩ := a
  obtain ⟨g, r, rfl⟩ := b
  exact ⟨_, p.thenProduct r, rfl⟩

theorem reverseAt {f} (laws : Laws q fs) (p : Product fs f) (rx : Reached q x) :
    Image fs (f x) x := by
  induction p with
  | identity => exact ⟨_, .identity, rfl⟩
  | @apply g _ prev move ih =>
    obtain ⟨a, m, σ, h, rfl⟩ := move
    have fit := (laws a m).fits _ ((product laws prev).reached x rx)
    have back : Move fs (a.2.2.ren (act (undo σ))) := ⟨a, m, _, undo_perm h, rfl⟩
    exact Image.trans ⟨_, .apply .identity back, (act_undoes h).ren fit⟩ ih

theorem Image.symm (a : Image fs x y) (laws : Laws q fs) (rx : Reached q x) :
    Image fs y x := by
  obtain ⟨f, p, rfl⟩ := a
  exact reverseAt laws p rx

/-- The only key property needed for coverage. A collision must be
explainable by renaming. A hash collision alone is insufficient. -/
def Separates (q : Program) (fs : List Factor) (key : V → V) : Prop :=
  ∀ x, Reached q x → ∀ y, Reached q y → key x = key y → Image fs x y

theorem imageKey {key} (laws : Laws q fs)
    (chosen : ∀ x, Reached q x → Image fs x (key x)) : Separates q fs key := by
  intro x rx y ry same
  have fromX := chosen x rx
  rw [same] at fromX
  exact fromX.trans ((chosen y ry).symm laws ry)

/-- Taking the least renaming also gives the converse. Order is a
parameter, so this does not assert that the Rust and Lean orders agree. -/
theorem leastKey {key : V → V} {le : V → V → Prop} (laws : Laws q fs)
    (antisymm : ∀ u v, le u v → le v u → u = v)
    (least : ∀ u, Reached q u → Image fs u (key u) ∧ ∀ v, Image fs u v → le (key u) v)
    (rx : Reached q x) (ry : Reached q y) : key x = key y ↔ Image fs x y := by
  refine ⟨imageKey laws (fun u r => (least u r).1) x rx y ry, fun e => ?_⟩
  exact antisymm _ _ ((least x rx).2 _ (e.trans (least y ry).1))
    ((least y ry).2 _ ((e.symm laws rx).trans (least x rx).1))

/-- A completed exploration of real representatives. A retained
successor need only have the generated state's key. -/
structure Complete (q : Program) (key : V → V) (kept : V → Prop) : Prop where
  real : ∀ v, kept v → Reached q v
  starts : ∀ v ∈ q.starts, ∃ w, kept w ∧ key v = key w
  next : ∀ v, kept v → ∀ u ∈ q.edges v, ∃ w, kept w ∧ key u = key w

variable {key : V → V} {kept : V → Prop}

theorem represented (laws : Laws q fs) (sound : Separates q fs key)
    (done : Complete q key kept) (rx : Reached q x) : ∃ y, kept y ∧ Image fs x y := by
  induction rx with
  | start m =>
    obtain ⟨w, k, e⟩ := done.starts _ m
    exact ⟨w, k, sound _ (.start m) w (done.real w k) e⟩
  | @step v u reach m ih =>
    obtain ⟨_, k, f, p, rfl⟩ := ih
    have rv := done.real _ k
    have edge : f u ∈ q.edges (f v) :=
      ((product laws p).edges v reach _).mpr ⟨u, m, rfl⟩
    obtain ⟨w, kw, eq⟩ := done.next _ k _ edge
    exact ⟨w, kw, Image.trans ⟨f, p, rfl⟩ (sound _ (.step rv edge) w (done.real w kw) eq)⟩

/-- The complete set of possible diagnostic results is unchanged.
This lemma does not assume safety. -/
theorem observations (laws : Laws q fs) (sound : Separates q fs key)
    (done : Complete q key kept) (d) :
    (∃ x, Reached q x ∧ q.diagnostic x = d) ↔ ∃ y, kept y ∧ q.diagnostic y = d := by
  constructor
  · rintro ⟨v, r, e⟩
    obtain ⟨_, k, f, p, rfl⟩ := represented laws sound done r
    exact ⟨_, k, ((product laws p).failure v r).trans e⟩
  · rintro ⟨v, k, e⟩
    exact ⟨v, done.real v k, e⟩

end F0.V11.Rename
