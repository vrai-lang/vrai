import ScalarCall
import SemSystem

namespace B1.V1.Strict

private theorem underMax {a : Size} {xs} (mem : a ∈ xs) (f : Size → Nat) :
    f a ≤ maxOf xs f := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change f a ≤ max (f x) (maxOf xs f)
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

-- At a root, the two source charges fit the actual fixed reader and
-- interpreter budgets. The call rule below consumes one unit from each.
theorem root_room {fields ranges xs a} (ok : Within (total fields ranges xs))
    (mem : a ∈ xs) :
    a.height ≤ 256 ∧ 2 * a.expanded + 12 ≤ SourceSem.budget := by
  have h : max 2 (maxOf xs Size.height) ≤ 240 := ok.2.2.1
  have e : 2 * maxOf xs Size.expanded + 12 ≤ 512 := ok.2.2.2.2.1
  have := underMax mem Size.height
  have := underMax mem Size.expanded
  unfold SourceSem.budget
  omega

theorem call_room {callee args visits fuel}
    (read : (callSize callee args).height ≤ visits + 1)
    (run : 2 * (callSize callee args).expanded + 12 ≤ fuel + 1) :
    2 * callee.expanded + 12 ≤ fuel ∧
    ∀ a ∈ args, a.height ≤ visits ∧ 2 * a.expanded + 12 ≤ fuel := by
  change 1 + maxOf (leaf :: args) Size.height ≤ visits + 1 at read
  change 2 * max (1 + maxOf (leaf :: args) Size.expanded) (callee.expanded + 1) + 12 ≤
    fuel + 1 at run
  refine ⟨by omega,?_⟩
  intro a mem
  have inside := List.mem_cons_of_mem leaf mem
  have := underMax inside Size.height
  have := underMax inside Size.expanded
  omega

-- No shortage of reader or evaluator fuel is evidence of an overflow.
theorem exhausted (p : At) (r : ReaderAt) (want) (e : Surface.Expr) :
    SourceSem.eval 0 p.ctx p.env e = .gap .fuel ∧
    F0029.Machine.visit 0 r.layout r.receiver r.locals want e = none := ⟨rfl,rfl⟩

-- Even a successful prefix creates no obligation on later children or
-- the body once the next source child faults and its translation errs.
theorem prefix_fault {p : At} {ρ : TypedTLA.ValEnv} {pre : List Child} {us vs}
    (prefixOK : children p ρ pre = some (.values us vs)) (a : Child)
    (left : p.source a = .fault) (right : p.machine (stage ρ (saved vs)) a = .err)
    (tail : List Child) :
    children p ρ (pre ++ a :: tail) = some .fault := by
  induction pre generalizing ρ us vs with
  | nil =>
    cases prefixOK
    rw [List.nil_append,children,left,show p.machine ρ a = .err from right]
  | cons x xs ih =>
    rw [children] at prefixOK
    split at prefixOK <;> try contradiction
    next u v l m =>
      obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp prefixOK
      obtain ⟨o,step,last⟩ := Option.bind_eq_some_iff.mp rest
      cases o <;> cases last
      rw [List.cons_append,children,l,m]
      simp [guard,guard_ok.mp ok,ih step right]
    · cases prefixOK

end B1.V1.Strict
