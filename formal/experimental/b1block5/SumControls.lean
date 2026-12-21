import ReceiverOutcome
import FieldControls

namespace B1.V1.Receiver.Tests
open Surface F0029 Strict

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option pp.maxSteps 80

local instance : NeZero mixed.cs.length := ⟨by decide +kernel⟩

def values (x y : Int) : State mixed.cs := fun i =>
  if i.val = 0 then int x else if i.val = 1 then flag true else int y

def lhs := field ⟨"x",default⟩ default default
def rhs := field ⟨"y",default⟩ default default
def plus : Expr := .mk (.binary .add lhs rhs) default
def price := node [fieldSize,fieldSize]
def code := Machine.Term.add (path (cs := mixed.cs) 0) (path (cs := mixed.cs) 2)

theorem matchesValues (x y) : Matches (values x y) := by
  have three {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i :=
    Fin.cases a (Fin.cases b (Fin.cases c (fun i => Fin.elim0 i)))
  exact three (P := fun i => Same (mixed.cs.get i).kind ((values x y) i).1 ((values x y) i).2)
    (.int x) (.flag true) (.int y)

theorem arbitrary (x y : Int) :
    Result mixed.cs [] mixed.ctx mixed.l (initial mixed.ctx (values x y))
      (ambient (values x y)) plus .int price code := by
  have a := mixedOrder.schema.start mixedOrder.tags mixedOrder.constants (matchesValues x y)
  exact (a.derive 0 (x := ⟨"x",default⟩) rfl default default).add
    (a.derive 2 (x := ⟨"y",default⟩) rfl default default) default

theorem reached (x y : Int) (xs depth δ) :
    SourceSem.eval 6 mixed.ctx (initial mixed.ctx (values x y)) plus = SourceSem.checked (x+y) ∧
    code.evalIn depth δ (stage (ambient (values x y)) xs) = outcome (x+y) ∧
    ∀ p, Saves p plus code (x+y) (stage (ambient (values x y)) xs) depth δ := by
  have a := mixedOrder.schema.start mixedOrder.tags mixedOrder.constants (matchesValues x y)
  have pair : PairAt (cs := mixed.cs) 0 2 plus :=
    ⟨⟨"x",default⟩,⟨"y",default⟩,default,default,default,default,default,rfl,rfl,rfl⟩
  obtain ⟨src,mach⟩ := (arbitrary x y).outcome a pair (x := x) (y := y)
    rfl rfl (n := 3) (by decide) xs depth δ
  exact ⟨src,mach,fun p => saves mach p plus⟩

-- The middle Bool prevents an all-integer layout from hiding a path
-- error. y=1 satisfies the actual 0..=9 column in both examples.
theorem boundary (xs depth δ) :
    let σ := values 9223372036854775806 1
    SourceSem.eval 6 mixed.ctx (initial mixed.ctx σ) plus = .ok (.int 9223372036854775807) ∧
    code.evalIn depth δ (stage (ambient σ) xs) = .ok (.int 9223372036854775807) := by
  obtain ⟨src,mach,_⟩ := reached 9223372036854775806 1 xs depth δ
  exact ⟨src,mach⟩

theorem overflow (xs depth δ) :
    let σ := values 9223372036854775807 1
    SourceSem.eval 6 mixed.ctx (initial mixed.ctx σ) plus = .fault ∧
    code.evalIn depth δ (stage (ambient σ) xs) = .err ∧
    ∀ p : Input, ∀ body,
      (hide [(p.child plus code).binding] body).evalIn depth δ (stage (ambient σ) xs) = .err := by
  obtain ⟨src,mach,save⟩ := reached 9223372036854775807 1 xs depth δ
  exact ⟨src,mach,fun p body => save p body⟩

theorem short (xs depth δ) :
    let σ := values 9223372036854775807 1
    let s := initial mixed.ctx σ
    Machine.visit 1 mixed.l true [] (some .int) plus = none ∧
    Machine.visit 3 mixed.l true [] (some .int) plus = some code ∧
    SourceSem.eval 1 mixed.ctx s plus = .gap .fuel ∧
    SourceSem.eval 2 mixed.ctx s plus = .gap (.construct "field read" default) ∧
    ¬Related .int (SourceSem.eval 1 mixed.ctx s plus)
      (code.evalIn depth δ (stage (ambient σ) xs)) ∧
    ¬Related .int (SourceSem.eval 2 mixed.ctx s plus)
      (code.evalIn depth δ (stage (ambient σ) xs)) := by
  exact ⟨rfl,(arbitrary 9223372036854775807 1).read 3 (by decide) (some .int) (by decide),
    rfl,rfl,no_gap,no_gap⟩

end B1.V1.Receiver.Tests
