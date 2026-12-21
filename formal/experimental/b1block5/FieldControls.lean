import FieldGraphs

namespace B1.V1.Receiver.Tests
open Surface F0029 Strict

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
set_option pp.maxSteps 80

local instance : NeZero single.cs.length := ⟨by decide +kernel⟩
local instance : NeZero mixed.cs.length := ⟨by decide +kernel⟩
local instance : NeZero perm.cs.length := ⟨by decide +kernel⟩

def int (n : Int) : SourceSem.Val × TypedTLA.Val := (.int n,.int n)
def flag (b : Bool) : SourceSem.Val × TypedTLA.Val := (.bool b,.bool b)

def one : State single.cs := fun _ => int 7
def row : State mixed.cs := fun i =>
  if i.val = 0 then int 7 else if i.val = 1 then flag true else int 2
def reordered : State perm.cs := fun i =>
  if i.val = 0 then int 2 else if i.val = 1 then int 7 else flag true

theorem real : Matches one ∧ Matches row ∧ Matches reordered := by
  have three {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i :=
    Fin.cases a (Fin.cases b (Fin.cases c (fun i => Fin.elim0 i)))
  refine ⟨Fin.cases (.int 7) (fun i => Fin.elim0 i),?_,?_⟩
  · exact three (P := fun i => Same (mixed.cs.get i).kind (row i).1 (row i).2)
      (.int 7) (.flag true) (.int 2)
  · exact three (P := fun i => Same (perm.cs.get i).kind (reordered i).1 (reordered i).2)
      (.int 2) (.int 7) (.flag true)

def Checked (d : Data) (σ : State d.cs) (x : String) (i : Fin d.cs.length)
    (t : Machine.Term) (k : Lex.Kind) (u : SourceSem.Val) (v : TypedTLA.Val) : Prop :=
  let e := field ⟨x,default⟩ default default
  let s := initial d.ctx σ
  let Γ := Machine.Context.receiver (packed d.cs)
  Machine.visit 2 d.l true [] none e = some t ∧
  SourceSem.eval 4 d.ctx s e = .ok u ∧
  (∀ n δ, t.evalIn n δ (ambient σ) = .ok v) ∧
  path i = t ∧
  ∀ Φ, ∃ shape, shapeOf k = some shape ∧ ∃ ev : Machine.ValueIn Φ Γ t shape,
    Machine.inferIn Φ Γ t = some ⟨shape,ev⟩

theorem exampleAt {d : Data} (dOK : Static d) {σ : State d.cs} (m : Matches σ)
    (i : Fin d.cs.length) :
    Checked d σ (d.cs.get i).key i (path i) (d.cs.get i).kind (σ i).1 (σ i).2 := by
  have a := dOK.schema.start dOK.tags dOK.constants m
  have r := a.derive i (x := ⟨_,default⟩) rfl default default
  exact ⟨a.readField i (x := ⟨_,default⟩) rfl default default 2 (by decide) none (by decide),
    a.sourceValue i rfl default default 2,Receiver.target a i,rfl,r.infer (Scope.initial _)⟩

theorem positions :
    Checked single one "x" 0 (.name "self") .int (.int 7) (.int 7) ∧
    Checked mixed row "x" 0 (.left (.name "self")) .int (.int 7) (.int 7) ∧
    Checked mixed row "ready" 1 (.left (.right (.name "self"))) .flag (.bool true) (.bool true) ∧
    Checked mixed row "y" 2 (.right (.right (.name "self"))) .int (.int 2) (.int 2) ∧
    Checked perm reordered "x" 1 (.left (.right (.name "self"))) .int (.int 7) (.int 7) ∧
    Checked perm reordered "y" 0 (.left (.name "self")) .int (.int 2) (.int 2) := by
  obtain ⟨a,b,c⟩ := real
  exact ⟨exampleAt singleton a 0,exampleAt mixedOrder b 0,exampleAt mixedOrder b 1,
    exampleAt mixedOrder b 2,exampleAt permutedOrder c 1,exampleAt permutedOrder c 0⟩

-- The two integer columns have identical shapes. Crossing just the
-- receiver payload preserves inference but breaks value correspondence.
def crossed : State mixed.cs := fun i =>
  ((row i).1,if i.val = 0 then .int 2 else if i.val = 1 then .bool true else .int 7)

theorem wrongValue (n δ) :
    ¬Matches crossed ∧
    ¬Related .int (SourceSem.eval 4 mixed.ctx (initial mixed.ctx crossed)
      (field ⟨"x",default⟩ default default))
      ((path (cs := mixed.cs) 0).evalIn n δ (ambient crossed)) := by
  constructor
  · intro ok
    have bad : Same .int (.int 7) (.int 2) := ok 0
    cases bad
  · change ¬Related .int (.ok (.int 7)) (.ok (.int 2))
    intro eq
    cases eq with | ok bad => cases bad

theorem missing :
    let e := field ⟨"x",default⟩ default default
    Machine.visit 2 mixed.l false [] none e = none ∧
    SourceSem.eval 4 mixed.ctx ⟨[],none,[]⟩ e = .gap (.name "self") ∧
    Machine.inferIn Machine.Signatures.empty (fun _ => none) (path (cs := mixed.cs) 0) = none := by
  exact ⟨rfl,rfl,rfl⟩

theorem shadow (xs : List (String × TypedTLA.Val)) (n δ) :
    let s := (initial mixed.ctx row).bind "x" (.int 42) (some .int)
    let ρ := stage ((ambient row).extend "x" (.int 42)) xs
    let Γ := Machine.Context.extend (Machine.Context.receiver (packed mixed.cs)) "x" .int
    let l := push mixed.l "x" none
    Result (.method mixed.cs) [⟨"x",default,.int⟩] mixed.ctx l s ρ
      (field ⟨"x",default⟩ default default) .int fieldSize (.left (.name "self")) ∧
    Scope mixed.cs [⟨"x",default,.int⟩] Γ ∧
    (Machine.Term.name "x").evalIn n δ ρ = .ok (.int 42) ∧
    (Machine.Term.left (.name "self")).evalIn n δ ρ = .ok (.int 7) := by
  have h := mixedOrder.schema.start mixedOrder.tags mixedOrder.constants real.2.1
  obtain ⟨next,a⟩ := extend (b := ⟨"x",default,.int⟩) h (Scope.initial _) (by rfl')
    (.int 42) .int (.inl rfl) rfl
  have done := next.staged xs
  exact ⟨done.derive 0 (x := ⟨"x",default⟩) rfl default default,a,machine_name
    ((untouched (x := "x") (by rfl') xs).trans rfl) n δ,Receiver.target done 0 n δ⟩

end B1.V1.Receiver.Tests
