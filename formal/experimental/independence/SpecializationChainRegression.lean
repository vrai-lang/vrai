import SpecializationChainIndependence

/-! Three immediate guards with distinct spans. In the numeric family
the only Int operand is in the first arm. Neither suffix contains it. -/
namespace Independence.Chain
open Surface Body Cases
open F0029.Raw.Provider.Controls (atPos refAt intKey natKey)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option pp.maxSteps 300
set_option cbv.warning false

def firstArm : Arm := ⟨refAt "p" 2,refAt "x" 3,atPos 12,atPos 1⟩
def secondArm : Arm := ⟨refAt "q" 5,refAt "n" 6,atPos 15,atPos 4⟩
def thirdArm (flag : Bool) : Arm := ⟨.mk (.bool flag) (atPos 8),refAt "n" 9,atPos 18,atPos 7⟩

def triple (flag : Bool) :=
  chain [firstArm,secondArm,thirdArm flag] (refAt "n" 10)

def tripleTree (flag : Bool) (r : Row) : Sites (triple flag) :=
  .branch r.ret r.gr (.path "p" .bool none .keep) (.path "x" r.x r.wx r.cx)
    (.branch r.ret r.gr (.path "q" .bool none .keep) (.path "n" r.n r.wn r.cn)
      (.branch r.ret r.gr .flag (.path "n" r.n r.wn r.cn) (.path "n" r.n r.wn r.cn)))

private theorem tripleRule (flag : Bool) (r : Row) {a b}
    (n : Accept r.n r.ret a r.wn) (x : Accept r.x r.ret b r.wx)
    (join : joined b [a,a] a = r.ret) :
    Typed r (triple flag) (tripleTree flag r) := by
  refine ⟨r.ret,_,Types.group (a := firstArm) (rest := [secondArm,thirdArm flag])
    (last := refAt "n" 10) (d := checkDepth-6) .path (show 4 ≤ checkDepth by decide) .path
    (.cons (.base (.path _ _ _ rfl (.same .flag))) (.base (.path _ _ _ rfl x))
      (.cons (.base (.path _ _ _ rfl (.same .flag))) (.base (.path _ _ _ rfl n))
        (.cons (.base (.flag _ _)) (.base (.path _ _ _ rfl n)) .nil)))
    (.base (.path _ _ _ rfl n)) r.gr join,?_⟩
  rcases r with ⟨_,_,_,_,_,_,_,_|_,_|_,_⟩ <;> cbv <;> simp only [eq_self,and_self]

theorem tripleWell (f : Family) (flag : Bool) : Well f (triple flag) := by
  refine ⟨fun a => tripleTree flag (f.row a),?_,?_⟩
  · intro a
    cases f <;> cases a <;> rfl
  intro a
  cases f <;> cases a
  · exact tripleRule _ _ .wider (.same .signed) rfl
  · exact tripleRule _ _ (.same .natural) .number rfl
  · exact tripleRule _ _ (.same .signed) (.same .signed) rfl
  · exact tripleRule _ _ (.same .flag) (.same .flag) rfl
  · exact tripleRule _ _ (.same .seqInt) (.same .seqInt) rfl
  · exact tripleRule _ _ (.same .seqNat) (.same .seqNat) rfl
  · exact tripleRule _ _ (.same .setInt) (.same .setInt) rfl
  · exact tripleRule _ _ .elements .elements rfl

theorem tripleObservations (f : Family) (flag : Bool) {xs ys : List Bool} {a : Bool}
    (l : a ∈ xs) (r : a ∈ ys) (fuel : Nat)
    (ρ : TypedTLA.ValEnv) (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug ((batch f (triple flag)).code xs (f.row a).key fuel) =
    observeCode ρ plug ((batch f (triple flag)).code ys (f.row a).key fuel) :=
  (tripleWell f flag).observations l r fuel ρ plug

/-- Inspect the actual specialization tables, since Nat and Int translate
to the same layout. The first arm narrows only for the Nat request. -/
theorem mixedRecords (flag : Bool) (xs : List Bool) :
    ∃ s, (batch .numbers (triple flag)).check xs = .ok s ∧
      ∀ a ∈ xs, let key := if a then natKey else intKey
                let t : Check.Ty := if a then .nat else .int
                s.monoTy.get? (key,1,4,5) = some t ∧
                s.monoTy.get? (key,1,7,8) = some t ∧
                s.monoWant.get? (key,1,3,4) = (if a then some .nat else none) := by
  obtain ⟨trees,eq,typed⟩ := tripleWell .numbers flag
  obtain ⟨s,run,recorded⟩ := (rows typed).recorded (inDomain xs) (fits xs)
  refine ⟨s,run,fun a m => ?_⟩
  have h := (recorded a m).writes
  have tree : trees a = tripleTree flag (Family.numbers.row a) := by
    apply Option.some.inj
    rw [← eq]
    cases a <;> rfl
  simp only [profile,tree,tripleTree] at h
  have second := h.2.2.2.2
  have third := second.2.2.2.2
  cases a <;> exact ⟨second.1,third.1,h.2.2.2.1.2.2.1⟩

/-- A checker joining either suffix in isolation would record Nat there.
Both answers contradict production, even for a singleton Int schedule. -/
theorem rejectLocalJoins (flag : Bool) {xs : List Bool} (requested : false ∈ xs) :
    ∃ s, (batch .numbers (triple flag)).check xs = .ok s ∧
      s.monoTy.get? (intKey,1,4,5) ≠ some (joined .nat [.nat] .nat) ∧
      s.monoTy.get? (intKey,1,7,8) ≠ some (joined .nat [] .nat) := by
  obtain ⟨s,run,records⟩ := mixedRecords flag xs
  obtain ⟨second,third,_⟩ := records false requested
  refine ⟨s,run,?_,?_⟩
  · change s.monoTy.get? (intKey,1,4,5) = some .int at second
    rw [second]
    exact fun h => Check.Ty.noConfusion (Option.some.inj h)
  · change s.monoTy.get? (intKey,1,7,8) = some .int at third
    rw [third]
    exact fun h => Check.Ty.noConfusion (Option.some.inj h)

end Independence.Chain
