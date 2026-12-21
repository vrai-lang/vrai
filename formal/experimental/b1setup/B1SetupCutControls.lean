import B1SetupProduction
import B1SetupControls

namespace B1.V1.SetupProof.Controls
open Surface F0029

structure Tested (fs : List FieldDecl) (d : Inputs) : Prop where
  selection : Frame.selectInput (graph fs) invocation.model = some d.u
  cut : Cut (graph fs) invocation d.h d.q d.ctx d.u
  rows : ∀ row : Receiver.State (columns (state fs)), Receiver.Matches row →
    Linked d.ctx.frame d.q.reading.layout (state fs) row

-- These setup fixtures have no global helpers. Recover that fact from
-- the original declaration list, then apply the same cut in each case.
private theorem test {fs d} (ok : inputs fs = some d)
    (stateEq : d.h.state = state fs) (loaded : d.ctx.frame.state = d.h.state)
    (aligned : Aligned d.h d.u) (empty : globals d.h.items = [])
    (frame : B1.Matches d.ctx.frame d.q.reading.layout) : Tested fs d := by
  simp only [inputs,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨h,head,q,classified,u,sel,ok⟩ := ok
  split at ok <;> try contradiction
  next ctx starts ready =>
    cases ok
    obtain ⟨⟨other,s⟩,room⟩ := classify_iff.mp classified
    cases Option.some.inj (s.original.symm.trans head)
    have cut := production s room ready loaded aligned (by
      intro xs src pre a rest prior eq
      have nil := src.original.trans empty
      simp [eq] at nil)
    refine ⟨sel,cut,?_⟩
    rw [← stateEq]
    exact fun _ same => link s cut.prepared frame same

theorem zeroCut : Tested noRange zeroData := by
  exact test (by rfl') rfl rfl ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ rfl (by decide +kernel)

theorem oneCut : Tested one oneData := by
  exact test (by rfl') rfl rfl ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ rfl (by decide +kernel)

theorem orderedCut : Tested orderedFields bothData := by
  exact test (by rfl') rfl rfl ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ rfl (by decide +kernel)

theorem permutedCut : Tested permuted permutedData := by
  exact test (by rfl') rfl rfl ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ rfl (by decide +kernel)

-- Exercise the actual source reading and emitted term together. Use
-- rows with an unbounded count outside both intervals to expose misprojection.
def Observed {fs : List FieldDecl} (d : Inputs)
    (σ : Receiver.State (columns (state fs))) (expected : Option Bool) : Prop :=
  d.ctx.frame.bounded = .ok expected.isSome ∧
  d.q.reading.layout.delta = expected.toList.length ∧
  SourceSem.generated d.ctx.frame (Receiver.record d.ctx.frame.state.name.text σ) =
    .ok (expected.map verdict) ∧
  ∀ depth δ, (Machine.stateBounds (base (state fs)) fs).map
    (fun ts => ts.map fun t => t.evalIn depth δ (Receiver.ambient σ)) =
    some (expected.map fun b => .ok (.bool b))

private theorem observe {fs d} (t : Tested fs d) {σ : Receiver.State (columns (state fs))}
    (m : Receiver.Matches σ) {expected} (eq : result σ = expected) : Observed d σ expected := by
  have r := t.rows σ m
  subst expected
  exact ⟨r.bounded,r.offset,r.source,r.machine⟩

private def number (z : Int) : SourceSem.Val × TypedTLA.Val := (.int z,.int z)
private def live : SourceSem.Val × TypedTLA.Val := (.bool true,.bool true)

def freeRow : Receiver.State (columns (state noRange)) :=
  fun i => if i.val = 0 then live else number 99
def singleRow (z : Int) : Receiver.State (columns (state one)) :=
  fun i => if i.val = 0 then number 99 else number z

private theorem two {P : Fin 2 → Prop} (a : P 0) (b : P 1) : ∀ i, P i :=
  Fin.cases a (Fin.cases b (fun i => Fin.elim0 i))

theorem noSlot : Observed zeroData freeRow none := by
  exact observe zeroCut (σ := freeRow) (two (.flag true) (.int 99)) rfl

private theorem scalarRow (z : Int) : Receiver.Matches (singleRow z) :=
  two (.int 99) (.int z)

theorem endpoints :
    Observed oneData (singleRow (-1)) (some false) ∧
    Observed oneData (singleRow 0) (some true) ∧
    Observed oneData (singleRow 2) (some true) ∧
    Observed oneData (singleRow 3) (some false) :=
  ⟨observe oneCut (scalarRow (-1)) rfl,observe oneCut (scalarRow 0) rfl,
   observe oneCut (scalarRow 2) rfl,observe oneCut (scalarRow 3) rfl⟩

private def values (a b : Int) (j : Nat) :=
  if j = 0 then number a else if j = 1 then live else if j = 2 then number 99 else number b

def before (a b : Int) : Receiver.State (columns (state orderedFields)) := fun i => values a b i
def after (a b : Int) : Receiver.State (columns (state permuted)) := fun i => values a b i

private theorem four {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => Fin.elim0 i))))

private theorem first (a b : Int) : Receiver.Matches (before a b) :=
  four (.int a) (.flag true) (.int 99) (.int b)

private theorem second (a b : Int) : Receiver.Matches (after a b) :=
  four (.int a) (.flag true) (.int 99) (.int b)

-- The same logical update x = 2 → 3, y = 4 changes position 0 before
-- permutation and only the later bound at position 3 afterwards.
theorem laterFailure :
    Observed bothData (before 2 4) (some true) ∧
    Observed bothData (before 3 4) (some false) ∧
    Observed permutedData (after 4 2) (some true) ∧
    Observed permutedData (after 4 3) (some false) :=
  ⟨observe orderedCut (first 2 4) rfl,observe orderedCut (first 3 4) rfl,
   observe permutedCut (second 4 2) rfl,observe permutedCut (second 4 3) rfl⟩

#print axioms zeroCut
#print axioms oneCut
#print axioms orderedCut
#print axioms permutedCut
#print axioms noSlot
#print axioms endpoints
#print axioms laterFailure
end B1.V1.SetupProof.Controls
