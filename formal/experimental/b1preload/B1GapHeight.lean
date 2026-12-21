import B1PreInit

namespace B1.V1.PreLoad
open Surface F0029 Receiver SetupProof Assembly

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {f : FnItem} {env : Lex.Env}
open SourceSem (recordGap children blockExprs stmtExprs)

variable {t : Table} {m fuel : Nat} {z : Size} {e : Expr} {st : StructItem}
  {act flat outer : Bool} {ss : List Stmt} {sp : Span}

theorem noHit {xs : List α} {fn : α → Option β}
    (all : ∀ x ∈ xs, fn x = none) : xs.findSome? fn = none := by
  exact List.findSome?_eq_none_iff.mpr all

theorem below {xs : List Size} {u : Size} (mem : u ∈ xs) :
    u.height ≤ maxOf xs Size.height := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change _ ≤ max a.height (maxOf xs Size.height)
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

theorem blockParts {tail : Expr}
    (cost : block (measure t m) act flat outer (.mk ss tail sp) = some z) :
    (∀ a ∈ ss.flatMap stmtExprs,
      ∃ u, measure t m false flat a = some u ∧ u.height < z.height) ∧
    (∃ u, measure t m act flat tail = some u ∧ u.height < z.height) := by
  simp only [block,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cost
  obtain ⟨_,_,xs,meas,v,last,rfl⟩ := cost
  refine ⟨?_,v,last,?_⟩
  · intro a mem
    obtain ⟨stmt,inside,child⟩ := List.mem_flatMap.mp mem
    obtain ⟨u,here,hit⟩ := mapped meas inside
    have room := below (List.mem_append_left [v] here)
    split at hit <;> try contradiction
    case' h_2 => obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    all_goals
      simp only [stmtExprs,List.mem_singleton] at child
      subst a
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
      obtain ⟨b,h,rfl⟩ := hit
      refine ⟨_,h,?_⟩
      change b.height < 1 + maxOf (xs ++ [v]) Size.height
      have step : b.height ≤ (node [b]).height := by simp [node,maxOf]
      omega
  · have := below (List.mem_append_right xs (List.mem_singleton_self v))
    change v.height < 1 + maxOf (xs ++ [v]) Size.height
    omega

theorem wrapped {tail} (cost : block (measure t m) act flat outer (.mk ss tail sp) = some z)
    (paid : z.height ≤ fuel)
    (args : ∀ a u, measure t m false flat a = some u → ∀ n, u.height ≤ n → recordGap st n a = none)
    (last : ∀ u, measure t m act flat tail = some u → ∀ n, u.height ≤ n →
      recordGap st n tail = none) (pos : Span) :
    recordGap st fuel (.mk (.block (.mk ss tail sp)) pos) = none := by
  obtain ⟨all,u,hit,smaller⟩ := blockParts cost
  cases fuel with
  | zero => omega
  | succ n =>
    change (ss.flatMap stmtExprs ++ [tail]).findSome? (recordGap st n) = none
    apply noHit
    intro a mem
    rcases List.mem_append.mp mem with inside | final
    · obtain ⟨v,read,lt⟩ := all a inside
      exact args a v read _ (by omega)
    · cases List.mem_singleton.mp final
      exact last u hit _ (by omega)

end B1.V1.PreLoad
