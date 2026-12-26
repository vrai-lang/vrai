import RenameCollect
import V11OrbitTransport

/-!
# Rebuilding tables

A comprehension can change the order of its entries after renaming.
Use the actual successful `buildMap` results on both sides. In particular
a duplicate key faults even when it is paired with the same value twice.
-/

namespace F0.V11.Rename
open SourceSem (Res)

theorem table_eq {xs m} (pairs : ∀ x ∈ xs, ∃ k v, x = pairOf k v) (ok : buildMap xs = .ok m) :
    m = toSet xs ∧ Table m := by
  induction xs generalizing m with
  | nil =>
    cases ok
    exact ⟨rfl, by constructor <;> simp⟩
  | cons x xs ih =>
    obtain ⟨k, v, rfl⟩ := pairs x List.mem_cons_self
    have rest := (List.forall_mem_cons.mp pairs).2
    simp only [pairOf, buildMap, bind] at ok
    obtain ⟨ts, e, ok⟩ := success ok
    obtain ⟨rfl, tab⟩ := ih rest e
    split at ok <;> try contradiction
    rename_i absent
    cases ok
    have fresh : k ∉ keysOf (toSet xs) := by
      intro m
      obtain ⟨b, h⟩ := (mem_keysOf tab.pairs).mp m
      rw [(find_iff tab).mpr h] at absent
      contradiction
    have asc := (keys_ascending tab.pairs).mpr ⟨toSet_ascending _, tab⟩
    exact ⟨put_insert tab.pairs fresh,
      ((keys_ascending (put_pairs tab.pairs)).mp (put_ascending asc tab.pairs)).2⟩

abbrev entry (k v : Shape) := Shape.con [[k, v]]

variable {n : Nat} {σ : List Nat} {k v : Shape}

theorem partsOfEntry {x} (fit : (entry k v).fits n x = true) :
    ∃ a b, x = pairOf a b ∧ k.fits n a = true ∧ v.fits n b = true := by
  obtain ⟨i, vs, rfl, f⟩ := fits_con.mp fit
  cases i with
  | succ _ => cases f
  | zero =>
    cases vs with
    | nil => cases f
    | cons a vs =>
      cases vs with
      | nil => simp [fitsRow, fitsArgs] at f
      | cons b vs =>
        cases vs <;> simp [fitsRow, fitsArgs] at f
        exact ⟨a, b, rfl, f⟩

theorem mapped {xs ys l r} (rel : MatchList (Pair n σ (entry k v)) xs ys)
    (a : buildMap xs = .ok l) (b : buildMap ys = .ok r) :
    Pair n σ (.map k v) (.list l) (.list r) := by
  have fits : ∀ x ∈ xs, ∃ c d, x = pairOf c d ∧ k.fits n c = true ∧ v.fits n d = true := by
    intro x m
    obtain ⟨_, _, h⟩ := rel.left x m
    exact partsOfEntry h.fits
  have source : ∀ x ∈ xs, ∃ c d, x = pairOf c d := by
    intro x m
    obtain ⟨c, d, e, _⟩ := fits x m
    exact ⟨_, _, e⟩
  have target : ∀ y ∈ ys, ∃ c d, y = pairOf c d := by
    intro y m
    obtain ⟨x, mx, _, rfl⟩ := rel.right y m
    obtain ⟨c, d, rfl⟩ := source x mx
    exact ⟨k.ren (act σ) c, v.ren (act σ) d, rfl⟩
  obtain ⟨rfl, tab⟩ := table_eq source a
  obtain ⟨rfl, _⟩ := table_eq target b
  refine ⟨fits_map.mpr ⟨_, rfl, toSet_ascending _, tab, fun c d m => ?_⟩, ?_⟩
  · obtain ⟨_, _, e, ok⟩ := fits _ (mem_toSet.mp m)
    cases e; exact ok
  · have same : (toSet xs).map ((entry k v).ren (act σ)) =
        (toSet xs).map (entryWith (k.ren (act σ)) (v.ren (act σ))) := by
      apply List.map_congr_left
      intro x m
      obtain ⟨_, _, rfl⟩ := source x (mem_toSet.mp m)
      rfl
    exact (fromDomain rel).image.trans (congrArg (fun ps => V.list (toSet ps)) same)

theorem table_ok {p k env d value} (e : eval p (k+1) env (.op .toMap [d]) = .ok value) :
    ∃ xs m, elements (eval p k env d) = .ok xs ∧ buildMap xs = .ok m ∧ value = .list m := by
  change (evals (eval p k env) [d]).bind (apply .toMap) = .ok value at e
  rw [evals] at e
  cases h : eval p k env d with
  | ok a =>
    rw [h] at e
    cases a <;> try contradiction
    change (buildMap _).bind (fun m => .ok (V.list m)) = .ok value at e
    obtain ⟨_, done, e⟩ := success e
    cases e
    exact ⟨_, _, rfl, done, rfl⟩
  | _ => rw [h] at e; cases e

theorem builtMap {p Γ d} (domain : Domain n p Γ d (entry k v)) :
    Expr n p Γ (.op .toMap [d]) (.map k v) := by
  rintro (_ | fuel) σ xs ys i h _ _ l r
  · cases l
  · obtain ⟨_, _, a, left, rfl⟩ := table_ok l
    obtain ⟨_, _, b, right, rfl⟩ := table_ok r
    exact mapped (domain fuel i h a b) left right

theorem plainTable {p Γ d} (e : Expr n p Γ d (.map .plain .plain)) : Expr n p Γ d .plain := by
  intro fuel σ xs ys i h x y l r
  obtain ⟨fit, rfl⟩ := e fuel i h l r
  obtain ⟨ps, rfl, asc, tab, _⟩ := fits_map.mp fit
  have noChange : ps.map (entryWith (Shape.plain.ren (act σ)) (Shape.plain.ren (act σ))) = ps := by
    conv => rhs; rw [← List.map_id ps]
    apply List.map_congr_left
    intro x m
    obtain ⟨a, b, rfl⟩ := tab.pairs x m
    rfl
  rw [Shape.ren, noChange, ascending_ext (toSet_ascending _) asc (fun _ => mem_toSet)]
  exact plain _

end F0.V11.Rename
