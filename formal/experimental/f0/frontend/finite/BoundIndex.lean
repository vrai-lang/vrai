import BoundData

namespace Frontend.BoundFinite
open F0.Canonical SourceSem

-- Slots are untrusted hints. Match both lists exactly, including duplicates.
def aligned {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::as, b::bs => p a b && aligned p as bs
  | _, _ => false

private theorem forget {α β : Type} {p : α → β → Bool} {q : α → Bool}
    (h : ∀ a b, p a b = true → q a = true) :
    ∀ {as bs}, aligned p as bs = true → as.all q = true
  | [], _, _ => rfl
  | _::_, [], e => by cases e
  | a::as, b::bs, e => by
    simp only [aligned, Bool.and_eq_true] at e
    exact Bool.and_eq_true_iff.mpr ⟨h a b e.1, forget h e.2⟩

def covers (vs : List Val) := aligned (fun v (i : Nat) => decide (vs[i]? = some v))

private theorem members {vs xs slots} (h : covers vs xs slots = true) :
    xs.all (fun v => decide (v ∈ vs)) = true := by
  apply forget (p := fun v (i : Nat) => decide (vs[i]? = some v)) _ h
  intro a i e
  exact decide_eq_true (List.mem_of_getElem? (of_decide_eq_true e))

def indexed (vs : List Val) (slots : List (List Nat)) (c : Context) : Bool :=
  match slots with
  | [] => false
  | first::rest => covers vs c.starts first &&
    aligned (fun v ids => covers vs (c.edges v) ids && decide (c.diagnostic v = .ok none)) vs rest

theorem unindex {vs slots c} (ok : indexed vs slots c = true) : closure vs c = true := by
  cases slots with
  | nil => contradiction
  | cons first rest =>
    simp only [indexed, Bool.and_eq_true] at ok
    unfold closure
    apply Bool.and_eq_true_iff.mpr
    refine ⟨members ok.1, forget ?_ ok.2⟩
    intro v ids h
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨members h.1, h.2⟩

def fast (g : Surface.Graph) (m : String) (scope : Coverage) (w : Finite.Witness)
    (slots : List (List Nat)) : Bool :=
  check g m scope fun c =>
    w.policy == policy && w.omitted == Expanded.omitted c.plan &&
    w.failure.isNone && indexed w.states slots c

theorem checkedFast {g m scope w slots} (ok : fast g m scope w slots = true) :
    verify g m scope w = true := by
  obtain ⟨c,b,h⟩ := checked ok
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  simp [verify,check,b.1,b.2,h.1.1.1,h.1.1.2,standard,h.1.2,unindex h.2]

-- An extra or omitted successor must fail even if all supplied indices are valid.
example : covers [.int 1] [.int 1] [0] = true ∧
    covers [.int 1] [.int 1] [1] = false ∧
    covers [.int 1] [.int 2] [0] = false ∧
    covers [.int 1] [.int 1] [0, 0] = false ∧
    covers [.int 1] [.int 1, .int 1] [0] = false := by decide +kernel

elab "slots%" : term => do
  let data ← IO.FS.readFile "slots.json"
  match Lean.Json.parse data >>= Lean.fromJson? (α := List (List Nat)) with
  | .ok slots => return Lean.toExpr slots
  | .error why => throwError "{why}"

end Frontend.BoundFinite
