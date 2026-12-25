import SpecializationChainChecker

/-! Source typing for arbitrary groups of immediate guards. The condition
and the scoped body each get the same budget at every index. The context
probe separately follows the raw syntax of the first then-expression. -/
namespace Independence.Chain
open Surface Check Body

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

/-- Depth needed for the read-only first-arm probe. It descends through
both alternatives of a conditional, skipping the guard. -/
inductive Probe : Nat → Expr → Prop where
  | path {x : Ident} : Probe (n+1) (.mk (.path ⟨[x],p⟩) sp)
  | flag : Probe (n+1) (.mk (.bool b) sp)
  | block : Probe n e → Probe (n+1) (.mk (.block (.mk [] e bs)) sp)
  | branch : Probe n a → Probe n b →
      Probe (n+1) (.mk (.if_ g (.mk [] a bs) (some b)) sp)

theorem Probe.read (h : Probe n e) (s : St) :
    ∃ b, (needsContextAt n e).run s = .ok (b,s) := by
  induction h with
  | path | flag => exact ⟨_,rfl⟩
  | block _ ih => rw [needsContextAt]; exact ih
  | branch _ _ left right =>
    obtain ⟨l,hl⟩ := left
    obtain ⟨r,hr⟩ := right
    refine ⟨l && r,?_⟩
    rw [needsContextAt]
    exact afterRun hl (afterRun hr rfl)

mutual
  inductive Types : Scopes → Nat → Expr → Ty → Ty → List Event → Prop where
    | base : Derives Γ d e w u xs → Types Γ d e w u xs
    | block {Γ d} (bs sp : Span) (ok : Accept t w t none)
        (child : Types ([] :: Γ) d e w t xs) :
        Types Γ (d+4) (.mk (.block (.mk [] e bs)) sp) w t (xs ++ [.value sp t none])
    | group {a : Arm} {rest : List Arm} {d : Nat}
        (term : End last e) (room : rest.length + 2 ≤ checkDepth)
        (probe : Probe checkDepth a.body)
        (arms : Branches Γ d t (a :: rest) (first :: more) xs)
        (fin : Types Γ (d+1) e t final ys)
        (ground : Ground t) (join : joined first more final = t) :
        Types Γ (d+5) (chain (a :: rest) last) t t
          (xs ++ ys ++ suffixes (rest.map Arm.span) t ++ [.value a.span t none])

  inductive Branches : Scopes → Nat → Ty → List Arm → List Ty → List Event → Prop where
    | nil : Branches Γ d t [] [] []
    | cons {a : Arm} {d : Nat}
        (guard : Types Γ (d+1) a.guard .bool .bool cs)
        (body : Types ([] :: Γ) d a.body t u bs)
        (tail : Branches Γ d t arms ts xs) :
        Branches Γ d t (a :: arms) (u :: ts) (cs ++ bs ++ xs)
end

theorem runAppend (k : String) (s : St) (xs ys : List Event) :
    run k s (xs ++ ys) = run k (run k s xs) ys := List.foldl_append

/-- The source rules determine every production write from an arbitrary
active recording state. No checker run occurs in either inductive rule. -/
theorem Types.check (h : Types Γ d e w u xs) (k : String) (room : d ≤ checkDepth) (s : St) :
    (exprAt d e (some w)).run (live k Γ s) =
      .ok (value u,live k Γ (run k s xs)) := by
  induction h using Types.rec (motive_2 := fun Γ d t arms ts xs _ =>
    d+1 ≤ checkDepth → ∀ s : St,
      Runs (d+1) t arms (ts.map value) (live k Γ s) (live k Γ (run k s xs))) generalizing s with
  | base h => exact h.check room k s
  | block bs sp ok _ ih =>
    rw [runAppend]
    apply expected .block ok
    rw [Cases.blockRule]
    exact inBlock (ih (by omega) s) bs
  | group term limit probe arms fin ground join ia ib =>
    rw [runAppend,runAppend,runAppend]
    apply expected .ite (.same ground)
    rw [Cases.branchRule]
    obtain ⟨b,hb⟩ := probe.read (live k _ s)
    exact flattened term limit b hb (ia (by omega) s) (ib (by omega) _) join
  | nil => exact .nil
  | @cons Γ cs t u bs arms ts xs a d guard body tail ig ib it room s =>
    rw [runAppend,runAppend]
    exact .cons (ig room s) (inBlock (ib (by omega) _) a.blockSpan) (it room _)

end Independence.Chain
