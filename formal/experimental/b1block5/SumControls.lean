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

private theorem fields : Derives plus :=
  Derives.add (Derives.project _ _ _) (Derives.project _ _ _)

private def uses (env : Lex.Env) (e : Expr) :=
  ((Lex.resolve 3 env false e).map Lex.Value.uses).getD []

theorem arbitrary (x y : Int) :
    Machine.visit 3 mixed.l true [] (some .int) plus = some code ∧
    Result (.method mixed.cs) [] mixed.ctx mixed.l (initial mixed.ctx (values x y))
      (ambient (values x y)) plus .int price code := by
  have a := mixedOrder.schema.start mixedOrder.tags mixedOrder.constants (matchesValues x y)
  let env := reading mixed.cs mixed.ctx
  obtain ⟨actual,hit,r⟩ := (fields (env := env) (v := ⟨.int,uses env plus⟩)
    (q := price) (m := 3) (n := 3) (table := []) (flat := true)
    (by rfl) (by rfl') rfl a.runtime).2 3 (by decide) (some .int) (by decide)
  have eq : code = actual := Option.some.inj hit
  subst actual
  exact ⟨hit,r⟩

-- A commutative sum alone would miss an exchange of the two operands.
-- Require the precise ordered projections as well as staged agreement.
theorem permuted {σ : State perm.cs} (valid : Matches σ) :
    let t := Machine.Term.add (.left (.right (.name "self"))) (.left (.name "self"))
    Machine.visit 3 perm.l true [] none plus = some t ∧
    Result (.method perm.cs) [] perm.ctx perm.l (initial perm.ctx σ) (ambient σ) plus .int price t := by
  have a := permutedOrder.schema.start permutedOrder.tags permutedOrder.constants valid
  let env := reading perm.cs perm.ctx
  obtain ⟨actual,hit,r⟩ := (fields (env := env) (v := ⟨.int,uses env plus⟩)
    (q := price) (m := 3) (n := 3) (table := []) (flat := true)
    (by rfl) (by rfl') rfl a.runtime).2 3 (by decide) none (by decide)
  let t := Machine.Term.add (.left (.right (.name "self"))) (.left (.name "self"))
  have eq : t = actual := Option.some.inj hit
  subst actual
  exact ⟨hit,r⟩

-- The receiver-free subtree uses the original subtraction and path cases.
def localSum : Expr :=
  let x := Raw.path ⟨"x",default⟩ default default
  .mk (.binary .add (.mk (.binary .sub x (.mk (.int 2) default)) default) lhs) default

theorem shadowSum (xs depth δ) :
    let s := (initial mixed.ctx row).bind "x" (.int 42) (some .int)
    let ρ := stage ((ambient row).extend "x" (.int 42)) xs
    ∃ t, Machine.visit 3 (push mixed.l "x" none) true ["x"] none localSum = some t ∧
      SourceSem.eval 6 mixed.ctx s localSum = .ok (.int 47) ∧
      t.evalIn depth δ ρ = .ok (.int 47) := by
  have a := mixedOrder.schema.start mixedOrder.tags mixedOrder.constants real.2.1
  let b : Lex.Binder := ⟨"x",default,.int⟩
  obtain ⟨h,_⟩ := extend (b := b) a (Scope.initial _) (by rfl') (.int 42) .int (.inl rfl) rfl
  let env := {reading mixed.cs mixed.ctx with vars := [b]}
  have parts : Derives localSum := Derives.add
    (Derives.flat (.sub (.path _ _ _) (.int _ _))) (Derives.project _ _ _)
  obtain ⟨_,hit,r⟩ := (parts (env := env) (v := ⟨.int,uses env localSum⟩)
    (q := node [node [leaf,leaf],fieldSize]) (m := 3) (n := 3) (table := []) (flat := true)
    (by rfl) (by rfl') rfl h.runtime).2 3 (by decide) none (by decide)
  have run := r.run xs 6 (by decide) depth δ
  refine ⟨_,hit,rfl,?_⟩
  change Related .int (.ok (.int 47)) _ at run
  generalize Machine.Term.evalIn .. = z at run ⊢
  cases run with | ok same => cases same; rfl

theorem reached (x y : Int) (xs depth δ) :
    SourceSem.eval 6 mixed.ctx (initial mixed.ctx (values x y)) plus = SourceSem.checked (x+y) ∧
    code.evalIn depth δ (stage (ambient (values x y)) xs) = outcome (x+y) ∧
    ∀ p, Saves p plus code (x+y) (stage (ambient (values x y)) xs) depth δ := by
  have a := mixedOrder.schema.start mixedOrder.tags mixedOrder.constants (matchesValues x y)
  obtain ⟨src,mach⟩ := (arbitrary x y).2.outcome a (i := 0) (j := 2)
    rfl rfl rfl (x := x) (y := y)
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
  exact ⟨rfl,(arbitrary 9223372036854775807 1).1,
    rfl,rfl,no_gap,no_gap⟩

end B1.V1.Receiver.Tests
