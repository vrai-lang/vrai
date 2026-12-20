import SpecializationGeneral

namespace Independence.Body
open Surface Cases F0029.Raw.Provider.Controls

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option pp.maxSteps 240
set_option cbv.warning false

private theorem chainRule (r : Row) {a b}
    (n : Accept r.n r.ret a r.wn) (x : Accept r.x r.ret b r.wx) (join : Join a b a r.ret) :
    Good r deep r.profile.sites := by
  refine ⟨r.ret,_,Derives.chain (d := checkDepth - 6) _ _ _ _ .path join
    (.path _ _ _ rfl (.same .flag)) (.path _ _ _ rfl n)
    (.path _ _ _ rfl (.same .flag)) (.path _ _ _ rfl x) (.path _ _ _ rfl n),?_⟩
  rcases r with ⟨_,_,_,_,_,_,_,_|_,_|_,_⟩ <;> cbv <;> simp only [eq_self,and_self]

theorem deepWell (f : Family) : Well f deep := by
  intro a
  have eq : infer f deep a = some (f.row a).profile.sites := by
    cases f <;> cases a <;> rfl
  rw [eq]
  change Good (f.row a) deep (f.row a).profile.sites
  cases f <;> cases a
  · exact chainRule _ .wider (.same .signed) .nin
  · exact chainRule _ (.same .natural) .number (.same .natural)
  · exact chainRule _ (.same .signed) (.same .signed) (.same .signed)
  · exact chainRule _ (.same .flag) (.same .flag) (.same .flag)
  · exact chainRule _ (.same .seqInt) (.same .seqInt) (.same .seqInt)
  · exact chainRule _ (.same .seqNat) (.same .seqNat) (.same .seqNat)
  · exact chainRule _ (.same .setInt) (.same .setInt) (.same .setInt)
  · exact chainRule _ .elements .elements (.same .setNat)

/-- The original production batches, discharged by structural induction
without importing their closed reduction tables. -/
theorem originals (f : Family) {xs ys : List Bool} {a : Bool}
    (left : a ∈ xs) (right : a ∈ ys) (fuel : Nat) (ρ : TypedTLA.ValEnv)
    (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug (f.batch.code xs (f.row a).key fuel) =
    observeCode ρ plug (f.batch.code ys (f.row a).key fuel) :=
  (deepWell f).observations left right fuel ρ plug

/-- A selector with a Boolean literal, a
real scoped block in the first arm, an erased block around the final arm and
a nested branch ending directly in a path. Both literal values are allowed. -/
def extra (flag : Bool) (s : Span) :=
  let next := F0029.Raw.branch (refAt "q" 7) (refAt "n" 8) (refAt "x" 9) s (atPos 6)
  F0029.Raw.branch (.mk (.bool flag) (atPos 2))
    (.mk (.block (.mk [] (refAt "x" 4) s)) (atPos 3))
    (.mk (.block (.mk [] next s)) (atPos 5)) s (atPos 1)

theorem extraWell (flag : Bool) (s : Span) : Well .numbers (extra flag s) := by
  intro a
  cases a
  · refine ⟨_,_,Derives.branch (d := checkDepth-6) _ _ .block (.same .signed)
      (.flag _ _) (.block _ _ (.same .signed) (.path _ _ _ rfl (.same .signed)))
      (.branch _ _ .path .nii (.path _ _ _ rfl (.same .flag))
        (.path _ _ _ rfl .wider) (.path _ _ _ rfl (.same .signed))),?_⟩
    cbv <;> simp only [eq_self,and_self]
  · refine ⟨_,_,Derives.branch (d := checkDepth-6) _ _ .block (.same .natural)
      (.flag _ _) (.block _ _ (.same .natural) (.path _ _ _ rfl .number))
      (.branch _ _ .path (.same .natural) (.path _ _ _ rfl (.same .flag))
        (.path _ _ _ rfl (.same .natural)) (.path _ _ _ rfl .number)),?_⟩
    cbv <;> simp only [eq_self,and_self]

end Independence.Body
