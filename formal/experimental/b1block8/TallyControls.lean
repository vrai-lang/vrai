import TallyExport

namespace B1.V1.Receiver.Tally
open Surface F0029 Strict Tests

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 80

-- A formal, its first replacement and its second replacement have
-- distinct declaration sites. The nested copy sees the first replacement.
def refs : List Lex.Use :=
  [⟨.lexical,⟨382,388⟩,⟨"amount",⟨331,337⟩,.int⟩⟩,
   ⟨.lexical,⟨423,429⟩,⟨"amount",⟨373,379⟩,.int⟩⟩,
   ⟨.lexical,⟨431,435⟩,⟨"copy",⟨416,420⟩,.int⟩⟩,
   ⟨.lexical,⟨438,444⟩,⟨"amount",⟨373,379⟩,.int⟩⟩,
   ⟨.lexical,⟨488,492⟩,⟨"trip",⟨344,348⟩,.flag⟩⟩,
   ⟨.lexical,⟨517,523⟩,⟨"amount",⟨456,462⟩,.int⟩⟩,
   ⟨.lexical,⟨542,547⟩,⟨"saved",⟨402,407⟩,.int⟩⟩,
   ⟨.lexical,⟨550,556⟩,⟨"amount",⟨456,462⟩,.int⟩⟩]

theorem identity :
    ¬ Leaf.Covered adjust.body ∧ q.reading.uses.take 8 = refs ∧
    q.reading.uses[11]? = some ⟨.helper,⟨198,204⟩,⟨"adjust",⟨324,330⟩,.int⟩⟩ := by
  refine ⟨?_,by rfl',by rfl'⟩
  intro old
  cases old

def actuals (b : Bool) : Values :=
  [(⟨"amount",⟨331,337⟩,.int⟩,.int 7),(⟨"trip",⟨344,348⟩,.flag⟩,.bool b)]

theorem params (b) : Parameters adjust.params [.int 7,.bool b] (actuals b) :=
  .cons rfl rfl (.int 7) (.cons rfl rfl (.flag b) .nil)

def run (fuel : Nat) (b : Bool) := do
  let s ← SourceSem.bindParams d.ctx ⟨[],none,[]⟩ adjust.params [.int 7,.bool b]
  SourceSem.evalBlock fuel d.ctx s adjust.body

def ordered : Machine.Term → Bool
  | .bind "amount" _ (.bind "saved" _ (.bind "amount" _ (.bind "unused" _ _))) => true
  | _ => false

-- Observe the actual scopedValue output. Only the independent source
-- result is reduced on the samples. The target results follow from run.
theorem outcomes :
    run 512 false = .ok (.int 13) ∧ run 512 true = .fault ∧
    ∃ code, Machine.scopedValue d.l false adjust = some ⟨"adjust",formalHints ps,.int,code⟩ ∧
      ordered code = true ∧ ∀ ρ depth δ,
        code.evalIn depth δ (enter ρ (actuals false)) = .ok (.int 13) ∧
        code.evalIn depth δ (enter ρ (actuals true)) = .err := by
  have mask : run 512 false = .ok (.int 13) := by rfl'
  have fault : run 512 true = .fault := by rfl'
  obtain ⟨code,hit,_,all⟩ := compiled
  have order : (Machine.scopedValue d.l false adjust).map (fun fn => ordered fn.body) =
      some true := by rfl'
  rw [hit] at order
  refine ⟨mask,fault,code,hit,Option.some.inj order,?_⟩
  intro ρ depth δ
  have both (b) : Related .int (run 512 b) (code.evalIn depth δ (enter ρ (actuals b))) := by
    obtain ⟨s,ok,_,go⟩ := all (params b) ρ
    unfold run
    rw [ok]
    exact go depth δ
  have off := both false
  have on := both true
  rw [mask] at off
  rw [fault] at on
  constructor
  · generalize code.evalIn depth δ (enter ρ (actuals false)) = v at off ⊢
    cases off with | ok same => cases same; rfl
  · generalize code.evalIn depth δ (enter ρ (actuals true)) = v at on ⊢
    cases on; rfl

theorem exhausted :
    run 1 true = .gap .fuel ∧ ¬ Related .int (run 1 true) .err :=
  ⟨by rfl',no_gap⟩

def illicit := receiverGraph% "illicit"
def badHeader := (header illicit cmd).get (by decide +kernel)
def bad := (globals badHeader.items).head (by decide +kernel)
def caller : Lex.Env := ⟨"Tally",d.cs.map Column.binder,[],ps,true⟩

-- Only the final read varies. Use the same layout and names after the
-- four successful initializers, even when the caller has a receiver.
def lastRead (recv : Bool) : Option Machine.Term := do
  let .mk ss e _ := bad.body
  let l := d.l.scope bad.params (formalHints ps)
  let (after,xs,_) ← Machine.localBindings Machine.expression l false (Flat.names ps) ss
  Machine.expression after recv xs (some .int) e

def visible : TypedTLA.ValEnv :=
  let ρ := TypedTLA.ValEnv.extend (fun _ => none) "self" (.pair (.int 7) (.bool false))
  TypedTLA.ValEnv.extend ρ "amount" (.int 3)

theorem isolated :
    badHeader.state = d.h.state ∧ bad.params = adjust.params ∧
    (Lex.block (Lex.resolve 127) caller false bad.body).isSome = true ∧
    Lex.helper caller bad = none ∧ classify illicit cmd = none ∧
    (lastRead true).map (fun t => t.evalIn 0 (fun _ => none) visible) = some (.ok (.int 4)) ∧
    lastRead false = none ∧
    Machine.scopedValue d.l false bad = none :=
  ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl'⟩

end B1.V1.Receiver.Tally
