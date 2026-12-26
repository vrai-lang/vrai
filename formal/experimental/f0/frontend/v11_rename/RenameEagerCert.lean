import RenameEager
import V11TemporalCert

namespace F0.V11.Rename.Eager

/-- Only equal successful answers count. Even matching failures are refused. -/
def agrees (p : Program) (v : V) : Bool :=
  match (program p).look v, p.look v with
  | .ok (xs, none), .ok (ys, none) => (V.list xs).same (.list ys)
  | _, _ => false

variable {p : Program} {t : Tree}

theorem node {l r v} (a : Tree.every (agrees p) l = true) (b : agrees p v = true)
    (c : Tree.every (agrees p) r = true) : Tree.every (agrees p) (.node l v r) = true := by
  simp only [Tree.every, a, b, c, Bool.and_self]

/-- The same complete finite witness as the safety proof. -/
theorem ofTree (starts : p.starts.all t.has = true) (body : Clean p t t)
    (checked : t.every (agrees p) = true) : Agreement p := by
  intro v r
  have h := Tree.every_mem checked (reached_mem starts body v r)
  unfold agrees at h
  split at h <;> try contradiction
  rename_i xs ys a b
  have eq := same_iff.mp h
  cases eq
  rw [a, b]

theorem byTree {g m} (e : (read g m).toOption.map Prod.fst = some p)
    (starts : p.starts.all t.has = true) (body : Clean p t t)
    (result : t.every (agrees p) = true) :
    ∀ q gs, read g m = .ok (q, gs) → Agreement q := by
  intro q gs e'
  rw [e'] at e
  change some q = some p at e
  cases e
  exact ofTree starts body result

end F0.V11.Rename.Eager
