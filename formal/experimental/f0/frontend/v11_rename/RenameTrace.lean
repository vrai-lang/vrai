import RenameFiltered
import V11ConstrainCert

/-!
# Counterexamples under state constraints

Replay the original trace and every combination of the declared permutations.
The failure, starts, raw steps, earlier diagnostics and decisions to admit
each state come from v1.1, even when a different implementation proposed
the trace. No hypothesis of safety or symmetry is used for the replays.
-/

namespace F0.V11.Rename
open SourceSem (Failure)

inductive TraceImage : List Factor → List V → List V → Prop where
  | nil : TraceImage [] tr tr
  | cons {a : Factor} {σ : List Nat} (perm : σ.Perm (List.range a.2.1))
      (tail : TraceImage fs (tr.map (a.2.2.ren (act σ))) us) : TraceImage (a :: fs) tr us

def images : List Factor → List V → List (List V)
  | [], tr => [tr]
  | a :: fs, tr => (perms a.2.1).flatMap fun σ =>
    images fs (tr.map (a.2.2.ren (act σ)))

theorem listedImage {fs tr us} (i : TraceImage fs tr us) : us ∈ images fs tr := by
  induction i with
  | nil => simp [images]
  | cons perm _ ih =>
    rw [images]
    exact List.mem_flatMap.mpr ⟨_, mem_perms.mpr perm, ih⟩

def allFail (c : Context) (fs : List Factor) (tr : List V) (f : Failure) : Bool :=
  fs.all (fun a => tr.all (a.2.2.fits a.2.1)) &&
    (tr :: images fs tr).all (fun vs => brokenC c vs f)

/-- Compile one image at a time to bound peak kernel memory. The final
proof must show that the remainder is empty, even if the proposer lied
about the number of images. -/
def Piece (c : Context) (ts : List (List V)) (f : Failure) (i : Nat) : Prop :=
  ((ts.drop i).take 1).all (fun vs => brokenC c vs f) = true

def Rest (c : Context) (ts : List (List V)) (f : Failure) (i : Nat) : Prop :=
  (ts.drop i).all (fun vs => brokenC c vs f) = true

theorem combine {c ts f i} (one : Piece c ts f i) (tail : Rest c ts f (i+1)) :
    Rest c ts f i := by
  unfold Piece at one
  unfold Rest at tail ⊢
  rw [← List.take_append_drop 1 (ts.drop i), List.all_append, List.drop_drop, one, tail]
  rfl

theorem finished {c f i} {ts : List (List V)} (done : ts.drop i = ([] : List (List V))) : Rest c ts f i := by
  simp [Rest, done]

theorem complete {c f} {fs : List Factor} {tr : List V} (fit : fs.all (fun a : Factor => tr.all (a.2.2.fits a.2.1)) = true)
    (checked : Rest c (tr :: images fs tr) f 0) : allFail c fs tr f = true := by
  simp only [allFail, Bool.and_eq_true]
  exact ⟨fit, checked⟩

theorem failed {c fs tr f} (h : allFail c fs tr f = true) :
    c.Violation tr f ∧ ∀ vs, TraceImage fs tr vs → c.Violation vs f := by
  simp only [allFail, Bool.and_eq_true] at h
  have each : ∀ vs ∈ tr :: images fs tr, c.Violation vs f := by
    intro vs m
    have broken := List.all_eq_true.mp h.2 vs m
    simp only [brokenC, Bool.and_eq_true] at broken
    exact ⟨broken_sound broken.2, broken.1⟩
  exact ⟨each _ List.mem_cons_self, fun _ i => each _ (List.mem_cons_of_mem _ (listedImage i))⟩

def TraceResult (g : Surface.Graph) (m : String) (names : List Grouping)
    (scope : F0.Canonical.Coverage) (tr : List V) (f : Failure) : Prop :=
  ViolationC g m scope tr f ∧ FilteredSupplement g m names ∧
    ∃ c fs, BoundC g m scope c ∧ readFiltered g m = .ok (c, fs) ∧ fs.map Prod.fst = names ∧
      c.Violation tr f ∧ ∀ vs, TraceImage fs tr vs → c.Violation vs f

theorem replay {g m names c fs scope tr f}
    (ok : FilteredSupplement g m names) (bound : BoundC g m scope c)
    (setting : readFiltered g m = .ok (c, fs)) (labels : fs.map Prod.fst = names)
    (h : allFail c fs tr f = true) : TraceResult g m names scope tr f := by
  have both := failed h
  exact ⟨⟨c, bound, both.1⟩, ok, c, fs, bound, setting, labels, both⟩

open Lean Elab Term

elab "filteredFactors% " path:str model:str : term => do
  match readFiltered (← graphFile path.getString) model.getString with
  | .ok (_, fs) => return toExpr fs
  | .error e => throwError "{e}"

end F0.V11.Rename
