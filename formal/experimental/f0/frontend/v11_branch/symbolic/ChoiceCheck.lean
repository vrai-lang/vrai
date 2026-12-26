import LocalChoices

/-! Bind a batch of local witnesses to all properties in the model. -/
namespace F0.V11.LocalChoices
open Sym BranchInduct BranchRegion

def testAtom (j : JudgedW) (s : Sv) (i : Nat) (c : Cube) : Sx Bool :=
  (isValue j i true c s).bind fun _ => .ok true

def everywhere (p : Program) (j : JudgedW) (f : Fam) (a : Branch Nat) : Bool :=
  BranchInduct.check p.prog (fun c => supports p j c a f.term) deep ⟨f.cube, []⟩

def total (p : Program) (f : Fam) (j : JudgedW) : Bool :=
  j.form.atoms.all fun i =>
    BranchInduct.check p.prog (testAtom j f.term i) deep ⟨f.cube, []⟩

theorem total_sound {p f j} (cover : BranchInduct.covers p f = true)
    (atoms : total p f j = true) : ∀ v, Reached p v → j.Answers v := by
  intro v r i mem
  obtain ⟨ρ, cube, rfl, sat, good⟩ := on_shape (List.all_eq_true.mp atoms i mem)
    ((BranchInduct.covers_sound cover).2 v r)
  unfold testAtom Sx.bind at good
  split at good <;> try contradiction
  rename_i b eq
  obtain ⟨a, truth, _⟩ := isValue_sound sat eq
  exact ⟨a, truth⟩

def holds (p : Program) (f : Fam) (j : JudgedW) : Bool :=
  total p f j &&
  match j.form with
  | .alwaysBranch a | .alwaysWithin _ a => everywhere p j f a
  | a => p.starts.all fun v => isTrue (supports p j nothing.cube a (.val v))

theorem holds_sound {c : BranchContext} {f j} (cover : BranchInduct.covers c.base f = true)
    (ok : holds c.base f j = true) : c.Holds j := by
  obtain ⟨safe, shape⟩ := BranchInduct.covers_sound cover
  unfold holds at ok
  obtain ⟨atoms, h⟩ := (Bool.and_eq_true _ _).mp ok
  constructor
  · exact total_sound cover atoms
  · intro v start
    have all {a : Branch Nat} (yes : everywhere c.base j f a = true)
        (σ : Nat → V) (go : c.base.Onward v σ) (n : Nat) : a.At c.base j.Says (σ n) := by
      have bh : c.base.Behaves σ := ⟨go.from_.symm ▸ start, go.runs⟩
      have r := bh.reached n
      obtain ⟨ρ, cube, eq, sat, good⟩ := on_shape yes (shape _ r)
      rw [← eq] at r ⊢
      exact supports_sound sat safe a r good
    unfold JudgedW.At
    split at h
    · rename_i a eq
      rw [eq]
      exact all h
    · rename_i k a eq
      rw [eq]
      exact fun σ go n _ => all h σ go n
    · have yes := isTrue_iff.mp (List.all_eq_true.mp h v start)
      exact supports_sound (ρ := fun _ => default) (s := .val v)
        (nothing_valid (T := fun _ => c.base.prog)).sat safe _ (.start start) yes

def checkSource (g : Surface.Graph) (m : String) : Option (List Occurrence) :=
  match readW g m with
  | .ok c => match c.base.starts with
    | [] => none
    | v :: _ =>
      let f := shape g m v
      if BranchRegion.plain c && !c.judged.isEmpty && Nat.beq c.judged.length c.older.older.standings.length &&
        BranchInduct.covers c.base f && c.judged.all (holds c.base f)
      then some (c.judged.map (·.at_))
      else none
  | _ => none

theorem certified {g m ks} (ok : checkSource g m = some ks) :
    ∃ scope, SafeW g m scope [] [] ks := by
  unfold checkSource at ok
  split at ok <;> try contradiction
  rename_i c read
  split at ok <;> try contradiction
  rename_i v rest _
  dsimp only at ok
  split at ok <;> cases ok
  rename_i good
  simp only [Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨empty, _⟩, _⟩, cover⟩, checks⟩ := good
  have bound : BoundW g m c.base.scope c := ⟨read, rfl⟩
  have safe := older bound empty (BranchInduct.covers_sound cover).1
  refine ⟨_, c, bound, safe, fun k mem => ?_⟩
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
  exact ⟨j, hj, eq, holds_sound cover (List.all_eq_true.mp checks j hj)⟩

end F0.V11.LocalChoices
