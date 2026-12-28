import Models

/- The rules on a program made for them, and four refusals. -/
namespace B1.V1.Actions.Rules.Controls
open Surface F0029 Receiver SetupProof Models

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def calls : Graph := graph% "calls"
def ctx : SourceSem.Ctx := ((ready calls "calls").get (by decide +kernel)).1
def core := (Machine.produce calls "calls").get (by decide +kernel)
theorem admitted : accepted calls "calls" = true := by decide +kernel
theorem agrees (σ : State (columns ctx.frame.state)) (ok : Receiver.Matches σ) :
    Agrees (columns ctx.frame.state) ctx
      (SourceSem.step ctx (record ctx.frame.state.name.text σ))
      (core.model.evA (Pipeline.Model.env (value σ)) core.model.next) :=
  emitted admitted (loads (by decide +kernel)) core σ ok
theorem translates : Translates calls "calls" :=
  Rules.translates admitted (loads (by decide +kernel)) (c := core) (by rfl')

def state (a b : Int) (on : Bool) : State (columns ctx.frame.state) := fun i =>
  match i.val with
  | 0 => (.int a,.int a)
  | 1 => (.int b,.int b)
  | _ => (.bool on,.bool on)

theorem related (a b on) : Receiver.Matches (state a b on) := by
  intro i
  match i with
  | ⟨0,_⟩ => exact .int a
  | ⟨1,_⟩ => exact .int b
  | ⟨2,_⟩ => exact .flag on

-- At a = 0 the remainder faults. The four other candidates stay, in source
-- order, with the repeated one, and the caller's local does not reach bump.
def row (a b : Int) (on : Bool) := record ctx.frame.state.name.text (state a b on)
theorem beside : SourceSem.step ctx (row 0 0 true) =
    .done [row 1 0 true,row 1 0 true,row 0 0 false,row 1 0 true] true := by rfl'

def out (k : Pipeline.Model) := k.evA (Pipeline.Model.env (value (state 0 0 true))) k.next

theorem translated_fault : ∃ rows, (out core.model) = (rows,true) ∧ rows.length = 4 := by
  obtain ⟨_,eq,len⟩ := faults (agrees _ (related 0 0 true))
  have := beside.symm.trans eq
  injection this with a b
  exact ⟨_,Prod.ext rfl b.symm,len.symm.trans (congrArg List.length a.symm)⟩

def Refused (k : Pipeline.Model) : Prop :=
  ¬ Agrees (columns ctx.frame.state) ctx (SourceSem.step ctx (row 0 0 true)) (out k)
theorem no (k : Pipeline.Model) (h : out core.model ≠ out k) : Refused k :=
  refused (agrees _ (related 0 0 true)) h

-- Another order, a missing repetition and a removed fault are all refused.
def order := (Machine.produce (graph% "calls_order") "calls").get (by decide +kernel)
def once := (Machine.produce (graph% "calls_once") "calls").get (by decide +kernel)
def calm := (Machine.produce (graph% "calls_fault") "calls").get (by decide +kernel)
theorem order_refused : Refused order.model := no _ (by decide +kernel)
theorem once_refused : Refused once.model := no _ (by decide +kernel)
theorem calm_refused : Refused calm.model := no _ (by decide +kernel)

-- A call may enter only an earlier method, like in the producer.
def frame (g : Graph) : Option SourceSem.Ctx := (ready g "calls").map Prod.fst
def none (c : SourceSem.Ctx) := (admit c).isNone && (compiled (base c.frame.state) c).isNone
theorem forward_refused : (frame (graph% "calls_forward")).any none = true := by decide +kernel
theorem recursive_refused : (frame (graph% "calls_recursive")).any none = true := by decide +kernel

-- A false left operand masks division by zero. A negative divisor tests
-- truncation toward zero, which enables the fourth candidate.
def division : Graph := graph% "division"
def divisionCtx := ((ready division "calls").get (by decide +kernel)).1

theorem division_admitted : accepted division "calls" = true := by decide +kernel
theorem division_translates : Translates division "calls" :=
  Rules.translates division_admitted (loads (by decide +kernel))
    (c := (Machine.produce division "calls").get (by decide +kernel)) (by rfl')

theorem division_fault : SourceSem.step divisionCtx (row 0 0 true) =
    .done [row 1 0 true,row 1 0 true,row 0 0 false,row 1 0 true] true := by rfl'
theorem division_masked : SourceSem.step divisionCtx (row 0 2 true) =
    .done [row 1 2 true,row 1 2 true,row 0 2 false,row 1 2 true] false := by rfl'
theorem division_truncates : SourceSem.step divisionCtx (row (-8) 0 true) =
    .done [row (-7) 0 true,row (-7) 0 true,row (-8) 0 false,row (-8) 1 true,
      row (-7) 0 true] false := by rfl'

-- Compare two computed integers. Equality disables the branch. A fault
-- in the right operand must still be reported beside the other choices.
def comparison : Graph := graph% "comparison"
def comparisonCtx := ((ready comparison "calls").get (by decide +kernel)).1

theorem comparison_admitted : accepted comparison "calls" = true := by decide +kernel
theorem comparison_translates : Translates comparison "calls" :=
  Rules.translates comparison_admitted (loads (by decide +kernel))
    (c := (Machine.produce comparison "calls").get (by decide +kernel)) (by rfl')

theorem comparison_equal : SourceSem.step comparisonCtx (row 7 3 true) =
    .done [row 8 3 true,row 8 3 true,row 7 3 false,row 8 3 true] false := by rfl'
theorem comparison_less : SourceSem.step comparisonCtx (row 4 4 true) =
    .done [row 5 4 true,row 5 4 true,row 4 4 false,row 4 1 true,row 5 4 true] false := by rfl'
theorem comparison_fault : SourceSem.step comparisonCtx (row 1 0 true) =
    .done [row 2 0 true,row 2 0 true,row 1 0 false,row 2 0 true] true := by rfl'

-- The left comparison alone can enable the branch without dividing.
def disjunction : Graph := graph% "disjunction"
def disjunctionCtx := ((ready disjunction "calls").get (by decide +kernel)).1

theorem disjunction_admitted : accepted disjunction "calls" = true := by decide +kernel
theorem disjunction_translates : Translates disjunction "calls" :=
  Rules.translates disjunction_admitted (loads (by decide +kernel))
    (c := (Machine.produce disjunction "calls").get (by decide +kernel)) (by rfl')

theorem disjunction_masked : SourceSem.step disjunctionCtx (row 0 0 true) =
    .done [row 1 0 true,row 1 0 true,row 0 0 false,row 0 1 true,row 1 0 true] false := by rfl'
theorem disjunction_fault : SourceSem.step disjunctionCtx (row 0 1 true) =
    .done [row 1 1 true,row 1 1 true,row 0 1 false,row 1 1 true] true := by rfl'
theorem disjunction_right : SourceSem.step disjunctionCtx (row 8 2 true) =
    .done [row 9 2 true,row 9 2 true,row 8 2 false,row 8 1 true,row 9 2 true] false := by rfl'
theorem disjunction_disabled : SourceSem.step disjunctionCtx (row 7 2 true) =
    .done [row 8 2 true,row 8 2 true,row 7 2 false,row 8 2 true] false := by rfl'

-- Only Boolean state. The same guard masks a fault in one state and
-- exposes it in the other, without losing the duplicate successor.
def toggle : Graph := graph% "toggle"
def toggleCtx := ((ready toggle "toggle").get (by decide +kernel)).1
def toggleState (on : Bool) : State (columns toggleCtx.frame.state) :=
  fun _ => (.bool on,.bool on)
def bit (on : Bool) := record toggleCtx.frame.state.name.text (toggleState on)

theorem toggle_translates : Translates toggle "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce toggle "toggle").get (by decide +kernel)) (by rfl')
theorem toggle_masked : SourceSem.step toggleCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem toggle_fault : SourceSem.step toggleCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

-- The producer reverses the operands of >. A left fault must survive the swap.
def greater : Graph := graph% "greater"
def greaterCtx := ((ready greater "calls").get (by decide +kernel)).1

theorem greater_translates : Translates greater "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce greater "calls").get (by decide +kernel)) (by rfl')
theorem greater_enabled : SourceSem.step greaterCtx (row 2 3 true) =
    .done [row 3 3 true,row 3 3 true,row 2 3 false,row 2 1 true,row 3 3 true] false := by rfl'
theorem greater_equal : SourceSem.step greaterCtx (row 7 3 true) =
    .done [row 8 3 true,row 8 3 true,row 7 3 false,row 8 3 true] false := by rfl'
theorem greater_fault : SourceSem.step greaterCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 1 3 true] true := by rfl'

-- Negating a comparison must preserve faults and include equality.
def atLeastGuard : Graph := graph% "atLeastGuard"
def atLeastGuardCtx := ((ready atLeastGuard "calls").get (by decide +kernel)).1

theorem atLeastGuard_translates : Translates atLeastGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce atLeastGuard "calls").get (by decide +kernel)) (by rfl')
theorem atLeastGuard_equal : SourceSem.step atLeastGuardCtx (row 7 3 true) =
    .done [row 8 3 true,row 8 3 true,row 7 3 false,row 7 1 true,row 8 3 true] false := by rfl'
theorem atLeastGuard_below : SourceSem.step atLeastGuardCtx (row 8 3 true) =
    .done [row 9 3 true,row 9 3 true,row 8 3 false,row 9 3 true] false := by rfl'
theorem atLeastGuard_fault : SourceSem.step atLeastGuardCtx (row 2 0 true) =
    .done [row 3 0 true,row 3 0 true,row 2 0 false,row 3 0 true] true := by rfl'

-- The integer comparison must not take the set-inclusion branch.
def atMostGuard : Graph := graph% "atMostGuard"
def atMostGuardCtx := ((ready atMostGuard "calls").get (by decide +kernel)).1

theorem atMostGuard_translates : Translates atMostGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce atMostGuard "calls").get (by decide +kernel)) (by rfl')
theorem atMostGuard_equal : SourceSem.step atMostGuardCtx (row 7 3 true) =
    .done [row 8 3 true,row 8 3 true,row 7 3 false,row 7 1 true,row 8 3 true] false := by rfl'
theorem atMostGuard_above : SourceSem.step atMostGuardCtx (row 2 3 true) =
    .done [row 3 3 true,row 3 3 true,row 2 3 false,row 3 3 true] false := by rfl'
theorem atMostGuard_fault : SourceSem.step atMostGuardCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 1 3 true] true := by rfl'

-- Equality tests the computed integers, including the faulting case.
def equalGuard : Graph := graph% "equalGuard"
def equalGuardCtx := ((ready equalGuard "calls").get (by decide +kernel)).1

theorem equalGuard_translates : Translates equalGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce equalGuard "calls").get (by decide +kernel)) (by rfl')
theorem equalGuard_equal : SourceSem.step equalGuardCtx (row 7 3 true) =
    .done [row 8 3 true,row 8 3 true,row 7 3 false,row 7 1 true,row 8 3 true] false := by rfl'
theorem equalGuard_different : SourceSem.step equalGuardCtx (row 2 3 true) =
    .done [row 3 3 true,row 3 3 true,row 2 3 false,row 3 3 true] false := by rfl'
theorem equalGuard_fault : SourceSem.step equalGuardCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 1 3 true] true := by rfl'

-- Integer inequality must not turn a remainder fault into a true guard.
def unequalGuard : Graph := graph% "unequalGuard"
def unequalGuardCtx := ((ready unequalGuard "calls").get (by decide +kernel)).1

theorem unequalGuard_translates : Translates unequalGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce unequalGuard "calls").get (by decide +kernel)) (by rfl')
theorem unequalGuard_equal : SourceSem.step unequalGuardCtx (row 7 3 true) =
    .done [row 8 3 true,row 8 3 true,row 7 3 false,row 8 3 true] false := by rfl'
theorem unequalGuard_different : SourceSem.step unequalGuardCtx (row 2 3 true) =
    .done [row 3 3 true,row 3 3 true,row 2 3 false,row 2 1 true,row 3 3 true] false := by rfl'
theorem unequalGuard_fault : SourceSem.step unequalGuardCtx (row 2 0 true) =
    .done [row 3 0 true,row 3 0 true,row 2 0 false,row 3 0 true] true := by rfl'

-- Negation flips the comparison result but leaves a division fault intact.
def negatedGuard : Graph := graph% "negatedGuard"
def negatedGuardCtx := ((ready negatedGuard "calls").get (by decide +kernel)).1

theorem negatedGuard_translates : Translates negatedGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce negatedGuard "calls").get (by decide +kernel)) (by rfl')
theorem negatedGuard_enabled : SourceSem.step negatedGuardCtx (row 7 3 true) =
    .done [row 8 3 true,row 8 3 true,row 7 3 false,row 7 1 true,row 8 3 true] false := by rfl'
theorem negatedGuard_disabled : SourceSem.step negatedGuardCtx (row 8 3 true) =
    .done [row 9 3 true,row 9 3 true,row 8 3 false,row 9 3 true] false := by rfl'
theorem negatedGuard_fault : SourceSem.step negatedGuardCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 1 3 true] true := by rfl'

-- Only a true premise evaluates the division. A false premise enables the branch.
def implication : Graph := graph% "implication"
def implicationCtx := ((ready implication "calls").get (by decide +kernel)).1

theorem implication_translates : Translates implication "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce implication "calls").get (by decide +kernel)) (by rfl')
theorem implication_masked : SourceSem.step implicationCtx (row 0 2 true) =
    .done [row 1 2 true,row 1 2 true,row 0 2 false,row 0 1 true,row 1 2 true] false := by rfl'
theorem implication_fault : SourceSem.step implicationCtx (row 0 0 true) =
    .done [row 1 0 true,row 1 0 true,row 0 0 false,row 1 0 true] true := by rfl'
theorem implication_disabled : SourceSem.step implicationCtx (row 7 0 true) =
    .done [row 8 0 true,row 8 0 true,row 7 0 false,row 8 0 true] false := by rfl'
theorem implication_enabled : SourceSem.step implicationCtx (row 8 0 true) =
    .done [row 9 0 true,row 9 0 true,row 8 0 false,row 8 1 true,row 9 0 true] false := by rfl'

-- One times the maximum signed integer fits. Two times it must fault.
def productGuard : Graph := graph% "productGuard"
def productGuardCtx := ((ready productGuard "calls").get (by decide +kernel)).1

theorem productGuard_translates : Translates productGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce productGuard "calls").get (by decide +kernel)) (by rfl')
theorem productGuard_positive : SourceSem.step productGuardCtx (row 1 3 true) =
    .done [row 2 3 true,row 2 3 true,row 1 3 false,row 1 1 true,row 2 3 true] false := by rfl'
theorem productGuard_negative : SourceSem.step productGuardCtx (row (-1) 3 true) =
    .done [row 0 3 true,row 0 3 true,row (-1) 3 false,row 0 3 true] false := by rfl'
theorem productGuard_overflow : SourceSem.step productGuardCtx (row 2 3 true) =
    .done [row 3 3 true,row 3 3 true,row 2 3 false,row 3 3 true] true := by rfl'

-- A negative quotient fits in the sum. Positive one overflows and zero as a divisor faults.
def sumGuard : Graph := graph% "sumGuard"
def sumGuardCtx := ((ready sumGuard "calls").get (by decide +kernel)).1

theorem sumGuard_translates : Translates sumGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce sumGuard "calls").get (by decide +kernel)) (by rfl')
theorem sumGuard_enabled : SourceSem.step sumGuardCtx (row (-1) 3 true) =
    .done [row 0 3 true,row 0 3 true,row (-1) 3 false,row (-1) 1 true,row 0 3 true] false := by rfl'
theorem sumGuard_overflow : SourceSem.step sumGuardCtx (row 1 3 true) =
    .done [row 2 3 true,row 2 3 true,row 1 3 false,row 2 3 true] true := by rfl'
theorem sumGuard_fault : SourceSem.step sumGuardCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 1 3 true] true := by rfl'

-- Subtracting a negative quotient can overflow. A failed divisor still faults.
def differenceGuard : Graph := graph% "differenceGuard"
def differenceGuardCtx := ((ready differenceGuard "calls").get (by decide +kernel)).1

theorem differenceGuard_translates : Translates differenceGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce differenceGuard "calls").get (by decide +kernel)) (by rfl')
theorem differenceGuard_enabled : SourceSem.step differenceGuardCtx (row 1 3 true) =
    .done [row 2 3 true,row 2 3 true,row 1 3 false,row 1 1 true,row 2 3 true] false := by rfl'
theorem differenceGuard_overflow : SourceSem.step differenceGuardCtx (row (-1) 3 true) =
    .done [row 0 3 true,row 0 3 true,row (-1) 3 false,row 0 3 true] true := by rfl'
theorem differenceGuard_fault : SourceSem.step differenceGuardCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 1 3 true] true := by rfl'

-- Read the caller's binding inside a partial guard without changing the sibling choices.
def localGuard : Graph := graph% "localGuard"
def localGuardCtx := ((ready localGuard "calls").get (by decide +kernel)).1

theorem localGuard_translates : Translates localGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce localGuard "calls").get (by decide +kernel)) (by rfl')
theorem localGuard_enabled : SourceSem.step localGuardCtx (row 2 3 true) =
    .done [row 3 3 true,row 3 3 true,row 2 3 false,row 2 1 true,row 3 3 true] false := by rfl'
theorem localGuard_disabled : SourceSem.step localGuardCtx (row 7 3 true) =
    .done [row 8 3 true,row 8 3 true,row 7 3 false,row 8 3 true] false := by rfl'
theorem localGuard_fault : SourceSem.step localGuardCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 1 3 true] true := by rfl'

-- False masks a constant fault. True still evaluates the divisor from the state.
def literalGuard : Graph := graph% "literalGuard"
def literalGuardCtx := ((ready literalGuard "calls").get (by decide +kernel)).1

theorem literalGuard_translates : Translates literalGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce literalGuard "calls").get (by decide +kernel)) (by rfl')
theorem literalGuard_enabled : SourceSem.step literalGuardCtx (row 8 3 true) =
    .done [row 9 3 true,row 9 3 true,row 8 3 false,row 8 1 true,row 9 3 true] false := by rfl'
theorem literalGuard_disabled : SourceSem.step literalGuardCtx (row 7 3 true) =
    .done [row 8 3 true,row 8 3 true,row 7 3 false,row 8 3 true] false := by rfl'
theorem literalGuard_fault : SourceSem.step literalGuardCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 1 3 true] true := by rfl'

-- Only the chosen arm may fault. An unchosen zero divisor does not suppress the branch.
def branchGuard : Graph := graph% "branchGuard"
def branchGuardCtx := ((ready branchGuard "calls").get (by decide +kernel)).1

theorem branchGuard_translates : Translates branchGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce branchGuard "calls").get (by decide +kernel)) (by rfl')
theorem branchGuard_then : SourceSem.step branchGuardCtx (row 2 0 true) =
    .done [row 3 0 true,row 3 0 true,row 2 0 false,row 2 1 true,row 3 0 true] false := by rfl'
theorem branchGuard_else : SourceSem.step branchGuardCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 0 1 true,row 1 3 true] false := by rfl'
theorem branchGuard_disabled : SourceSem.step branchGuardCtx (row 0 4 true) =
    .done [row 1 4 true,row 1 4 true,row 0 4 false,row 1 4 true] false := by rfl'
theorem branchGuard_fault : SourceSem.step branchGuardCtx (row 0 0 true) =
    .done [row 1 0 true,row 1 0 true,row 0 0 false,row 1 0 true] true := by rfl'

-- Comparing a partial Boolean with the state flag must evaluate both operands.
def flagEq : Graph := graph% "flagEq"
def flagEqCtx := ((ready flagEq "calls").get (by decide +kernel)).1

theorem flagEq_translates : Translates flagEq "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce flagEq "calls").get (by decide +kernel)) (by rfl')
theorem flagEq_enabled : SourceSem.step flagEqCtx (row 2 3 true) =
    .done [row 3 3 true,row 3 3 true,row 2 3 false,row 2 1 true,row 3 3 true] false := by rfl'
theorem flagEq_disabled : SourceSem.step flagEqCtx (row 7 3 true) =
    .done [row 8 3 true,row 8 3 true,row 7 3 false,row 8 3 true] false := by rfl'
theorem flagEq_fault : SourceSem.step flagEqCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 1 3 true] true := by rfl'

-- Negated equality on Boolean operands still propagates the left fault.
def flagNe : Graph := graph% "flagNe"
def flagNeCtx := ((ready flagNe "calls").get (by decide +kernel)).1

theorem flagNe_translates : Translates flagNe "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce flagNe "calls").get (by decide +kernel)) (by rfl')
theorem flagNe_enabled : SourceSem.step flagNeCtx (row 7 3 true) =
    .done [row 8 3 true,row 8 3 true,row 7 3 false,row 7 1 true,row 8 3 true] false := by rfl'
theorem flagNe_disabled : SourceSem.step flagNeCtx (row 2 3 true) =
    .done [row 3 3 true,row 3 3 true,row 2 3 false,row 3 3 true] false := by rfl'
theorem flagNe_fault : SourceSem.step flagNeCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 1 3 true] true := by rfl'

-- A conditional action may produce two, one or no candidates. A fault
-- in its test must survive beside the two other alternatives in next.
def actionIf : Graph := graph% "actionIf"
def actionIfCtx := ((ready actionIf "calls").get (by decide +kernel)).1

theorem actionIf_translates : Translates actionIf "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce actionIf "calls").get (by decide +kernel)) (by rfl')
theorem actionIf_then : SourceSem.step actionIfCtx (row 2 3 true) =
    .done [row 3 3 true,row 3 3 true,row 2 1 true,row 3 3 true] false := by rfl'
theorem actionIf_else : SourceSem.step actionIfCtx (row 2 4 true) =
    .done [row 2 4 false,row 2 1 true,row 3 4 true] false := by rfl'
theorem actionIf_disabled : SourceSem.step actionIfCtx (row 2 2 true) =
    .done [row 2 1 true,row 3 2 true] false := by rfl'
theorem actionIf_fault : SourceSem.step actionIfCtx (row 2 0 true) =
    .done [row 2 1 true,row 3 0 true] true := by rfl'

-- Dividing the minimum signed integer by negative one must report overflow.
def negativeGuard : Graph := graph% "negativeGuard"
def negativeGuardCtx := ((ready negativeGuard "calls").get (by decide +kernel)).1

theorem negativeGuard_translates : Translates negativeGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce negativeGuard "calls").get (by decide +kernel)) (by rfl')
theorem negativeGuard_enabled : SourceSem.step negativeGuardCtx (row 2 3 true) =
    .done [row 3 3 true,row 3 3 true,row 2 3 false,row 2 1 true,row 3 3 true] false := by rfl'
theorem negativeGuard_equal : SourceSem.step negativeGuardCtx (row 3 3 true) =
    .done [row 4 3 true,row 4 3 true,row 3 3 false,row 4 3 true] false := by rfl'
theorem negativeGuard_overflow : SourceSem.step negativeGuardCtx (row (-9223372036854775808) 3 true) =
    .done [row (-9223372036854775807) 3 true,row (-9223372036854775807) 3 true,row (-9223372036854775808) 3 false,row (-9223372036854775807) 3 true] true := by rfl'

-- Singleton membership preserves a fault in the left operand.
def singletonGuard : Graph := graph% "singletonGuard"
def singletonGuardCtx := ((ready singletonGuard "calls").get (by decide +kernel)).1

theorem singletonGuard_translates : Translates singletonGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce singletonGuard "calls").get (by decide +kernel)) (by rfl')
theorem singletonGuard_hit : SourceSem.step singletonGuardCtx (row 2 3 true) =
    .done [row 3 3 true,row 3 3 true,row 2 3 false,row 2 1 true,row 3 3 true] false := by rfl'
theorem singletonGuard_miss : SourceSem.step singletonGuardCtx (row 4 3 true) =
    .done [row 5 3 true,row 5 3 true,row 4 3 false,row 5 3 true] false := by rfl'
theorem singletonGuard_fault : SourceSem.step singletonGuardCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 1 3 true] true := by rfl'

-- Membership evaluates the singleton element after the left operand.
def computedSetGuard : Graph := graph% "computedSetGuard"
def computedSetGuardCtx := ((ready computedSetGuard "calls").get (by decide +kernel)).1

theorem computedSetGuard_translates : Translates computedSetGuard "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce computedSetGuard "calls").get (by decide +kernel)) (by rfl')
theorem computedSetGuard_hit : SourceSem.step computedSetGuardCtx (row 3 3 true) =
    .done [row 4 3 true,row 4 3 true,row 3 3 false,row 3 1 true,row 4 3 true] false := by rfl'
theorem computedSetGuard_miss : SourceSem.step computedSetGuardCtx (row 4 3 true) =
    .done [row 5 3 true,row 5 3 true,row 4 3 false,row 5 3 true] false := by rfl'
theorem computedSetGuard_leftFault : SourceSem.step computedSetGuardCtx (row 0 3 true) =
    .done [row 1 3 true,row 1 3 true,row 0 3 false,row 1 3 true] true := by rfl'
theorem computedSetGuard_rightFault : SourceSem.step computedSetGuardCtx (row 2 0 true) =
    .done [row 3 0 true,row 3 0 true,row 2 0 false,row 3 0 true] true := by rfl'

def flagSet : Graph := graph% "flagSet"
def flagSetCtx := ((ready flagSet "toggle").get (by decide +kernel)).1

theorem flagSet_translates : Translates flagSet "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce flagSet "toggle").get (by decide +kernel)) (by rfl')
theorem flagSet_masked : SourceSem.step flagSetCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem flagSet_fault : SourceSem.step flagSetCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def stutter : Graph := graph% "stutter"
def stutterCtx := ((ready stutter "toggle").get (by decide +kernel)).1

theorem stutter_translates : Translates stutter "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce stutter "toggle").get (by decide +kernel)) (by rfl')
theorem stutter_masked : SourceSem.step stutterCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem stutter_fault : SourceSem.step stutterCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

-- Repeated action arms produce two states, but repeated elements of a draw set produce only one.
def flagMiss : Graph := graph% "flagMiss"
def flagMissCtx := ((ready flagMiss "toggle").get (by decide +kernel)).1

theorem flagMiss_translates : Translates flagMiss "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce flagMiss "toggle").get (by decide +kernel)) (by rfl')
theorem flagMiss_nonmember : SourceSem.step flagMissCtx (bit true) =
    .done [bit false,bit false] false := by rfl'

def repeatedStutter : Graph := graph% "repeatedStutter"
def repeatedStutterCtx := ((ready repeatedStutter "toggle").get (by decide +kernel)).1

theorem repeatedStutter_translates : Translates repeatedStutter "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce repeatedStutter "toggle").get (by decide +kernel)) (by rfl')
theorem repeatedStutter_twice : SourceSem.step repeatedStutterCtx (bit true) =
    .done [bit false,bit true,bit true,bit false] false := by rfl'

def drawFalse : Graph := graph% "drawFalse"
def drawFalseCtx := ((ready drawFalse "toggle").get (by decide +kernel)).1

theorem drawFalse_translates : Translates drawFalse "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce drawFalse "toggle").get (by decide +kernel)) (by rfl')
theorem drawFalse_singleton : SourceSem.step drawFalseCtx (bit true) =
    .done [bit false,bit false,bit false] false := by rfl'

def sameInt : Graph := graph% "sameInt"
def sameIntCtx := ((ready sameInt "toggle").get (by decide +kernel)).1

theorem sameInt_translates : Translates sameInt "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce sameInt "toggle").get (by decide +kernel)) (by rfl')
theorem sameInt_once : SourceSem.step sameIntCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'

-- Unlike division, taking the remainder of the least signed integer by -1 succeeds.
def leastRem : Graph := graph% "leastRem"
def leastRemCtx := ((ready leastRem "calls").get (by decide +kernel)).1

theorem leastRem_translates : Translates leastRem "calls" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce leastRem "calls").get (by decide +kernel)) (by rfl')
theorem leastRem_zero : SourceSem.step leastRemCtx (row (-9223372036854775808) 3 true) =
    .done [row (-9223372036854775807) 3 true,row (-9223372036854775807) 3 true,
      row (-9223372036854775808) 3 false,row (-9223372036854775808) 1 true,row (-9223372036854775807) 3 true] false := by rfl'

def flagChoice : Graph := graph% "flagChoice"
def flagChoiceCtx := ((ready flagChoice "toggle").get (by decide +kernel)).1

theorem flagChoice_translates : Translates flagChoice "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce flagChoice "toggle").get (by decide +kernel)) (by rfl')
theorem flagChoice_masked : SourceSem.step flagChoiceCtx (bit true) =
    .done [bit false,bit false,bit true,bit false] false := by rfl'
theorem flagChoice_fault : SourceSem.step flagChoiceCtx (bit false) =
    .done [bit true,bit false,bit true] true := by rfl'

def sameFlag : Graph := graph% "sameFlag"
def sameFlagCtx := ((ready sameFlag "toggle").get (by decide +kernel)).1

theorem sameFlag_translates : Translates sameFlag "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce sameFlag "toggle").get (by decide +kernel)) (by rfl')
theorem sameFlag_once : SourceSem.step sameFlagCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'

def intDraw : Graph := graph% "intDraw"
def intDrawCtx := ((ready intDraw "toggle").get (by decide +kernel)).1

theorem intDraw_translates : Translates intDraw "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce intDraw "toggle").get (by decide +kernel)) (by rfl')
theorem intDraw_masked : SourceSem.step intDrawCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem intDraw_fault : SourceSem.step intDrawCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def conditionalPair : Graph := graph% "conditionalPair"
def conditionalPairCtx := ((ready conditionalPair "toggle").get (by decide +kernel)).1

theorem conditionalPair_translates : Translates conditionalPair "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce conditionalPair "toggle").get (by decide +kernel)) (by rfl')
theorem conditionalPair_masked : SourceSem.step conditionalPairCtx (bit true) =
    .done [bit false,bit true,bit false,bit false] false := by rfl'
theorem conditionalPair_fault : SourceSem.step conditionalPairCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantChoicePair : Graph := graph% "quantChoicePair"
def quantChoicePairCtx := ((ready quantChoicePair "toggle").get (by decide +kernel)).1

theorem quantChoicePair_translates : Translates quantChoicePair "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantChoicePair "toggle").get (by decide +kernel)) (by rfl')
theorem quantChoicePair_masked : SourceSem.step quantChoicePairCtx (bit true) =
    .done [bit false,bit false,bit true,bit false] false := by rfl'
theorem quantChoicePair_fault : SourceSem.step quantChoicePairCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantChoiceOne : Graph := graph% "quantChoiceOne"
def quantChoiceOneCtx := ((ready quantChoiceOne "toggle").get (by decide +kernel)).1

theorem quantChoiceOne_translates : Translates quantChoiceOne "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantChoiceOne "toggle").get (by decide +kernel)) (by rfl')
theorem quantChoiceOne_masked : SourceSem.step quantChoiceOneCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantChoiceOne_fault : SourceSem.step quantChoiceOneCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantChoiceRange : Graph := graph% "quantChoiceRange"
def quantChoiceRangeCtx := ((ready quantChoiceRange "toggle").get (by decide +kernel)).1

theorem quantChoiceRange_translates : Translates quantChoiceRange "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantChoiceRange "toggle").get (by decide +kernel)) (by rfl')
theorem quantChoiceRange_masked : SourceSem.step quantChoiceRangeCtx (bit true) =
    .done [bit false,bit true,bit false,bit false] false := by rfl'
theorem quantChoiceRange_fault : SourceSem.step quantChoiceRangeCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantDomainRange : Graph := graph% "quantDomainRange"
def quantDomainRangeCtx := ((ready quantDomainRange "toggle").get (by decide +kernel)).1

theorem quantDomainRange_translates : Translates quantDomainRange "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantDomainRange "toggle").get (by decide +kernel)) (by rfl')
theorem quantDomainRange_masked : SourceSem.step quantDomainRangeCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantDomainRange_fault : SourceSem.step quantDomainRangeCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantDomainPair : Graph := graph% "quantDomainPair"
def quantDomainPairCtx := ((ready quantDomainPair "toggle").get (by decide +kernel)).1

theorem quantDomainPair_translates : Translates quantDomainPair "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantDomainPair "toggle").get (by decide +kernel)) (by rfl')
theorem quantDomainPair_masked : SourceSem.step quantDomainPairCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantDomainPair_fault : SourceSem.step quantDomainPairCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantDomainOne : Graph := graph% "quantDomainOne"
def quantDomainOneCtx := ((ready quantDomainOne "toggle").get (by decide +kernel)).1

theorem quantDomainOne_translates : Translates quantDomainOne "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantDomainOne "toggle").get (by decide +kernel)) (by rfl')
theorem quantDomainOne_masked : SourceSem.step quantDomainOneCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantDomainOne_fault : SourceSem.step quantDomainOneCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantBody : Graph := graph% "quantBody"
def quantBodyCtx := ((ready quantBody "toggle").get (by decide +kernel)).1

theorem quantBody_translates : Translates quantBody "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantBody "toggle").get (by decide +kernel)) (by rfl')
theorem quantBody_masked : SourceSem.step quantBodyCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantBody_fault : SourceSem.step quantBodyCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantIntNe : Graph := graph% "quantIntNe"
def quantIntNeCtx := ((ready quantIntNe "toggle").get (by decide +kernel)).1

theorem quantIntNe_translates : Translates quantIntNe "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantIntNe "toggle").get (by decide +kernel)) (by rfl')
theorem quantIntNe_masked : SourceSem.step quantIntNeCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantIntNe_fault : SourceSem.step quantIntNeCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantIntEq : Graph := graph% "quantIntEq"
def quantIntEqCtx := ((ready quantIntEq "toggle").get (by decide +kernel)).1

theorem quantIntEq_translates : Translates quantIntEq "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantIntEq "toggle").get (by decide +kernel)) (by rfl')
theorem quantIntEq_masked : SourceSem.step quantIntEqCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantIntEq_fault : SourceSem.step quantIntEqCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantSub : Graph := graph% "quantSub"
def quantSubCtx := ((ready quantSub "toggle").get (by decide +kernel)).1

theorem quantSub_translates : Translates quantSub "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantSub "toggle").get (by decide +kernel)) (by rfl')
theorem quantSub_masked : SourceSem.step quantSubCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantSub_fault : SourceSem.step quantSubCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantAdd : Graph := graph% "quantAdd"
def quantAddCtx := ((ready quantAdd "toggle").get (by decide +kernel)).1

theorem quantAdd_translates : Translates quantAdd "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantAdd "toggle").get (by decide +kernel)) (by rfl')
theorem quantAdd_masked : SourceSem.step quantAddCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantAdd_fault : SourceSem.step quantAddCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantMul : Graph := graph% "quantMul"
def quantMulCtx := ((ready quantMul "toggle").get (by decide +kernel)).1

theorem quantMul_translates : Translates quantMul "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantMul "toggle").get (by decide +kernel)) (by rfl')
theorem quantMul_masked : SourceSem.step quantMulCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantMul_fault : SourceSem.step quantMulCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantRem : Graph := graph% "quantRem"
def quantRemCtx := ((ready quantRem "toggle").get (by decide +kernel)).1

theorem quantRem_translates : Translates quantRem "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantRem "toggle").get (by decide +kernel)) (by rfl')
theorem quantRem_masked : SourceSem.step quantRemCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantRem_fault : SourceSem.step quantRemCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantDiv : Graph := graph% "quantDiv"
def quantDivCtx := ((ready quantDiv "toggle").get (by decide +kernel)).1

theorem quantDiv_translates : Translates quantDiv "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantDiv "toggle").get (by decide +kernel)) (by rfl')
theorem quantDiv_masked : SourceSem.step quantDivCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantDiv_fault : SourceSem.step quantDivCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantLe : Graph := graph% "quantLe"
def quantLeCtx := ((ready quantLe "toggle").get (by decide +kernel)).1

theorem quantLe_translates : Translates quantLe "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantLe "toggle").get (by decide +kernel)) (by rfl')
theorem quantLe_masked : SourceSem.step quantLeCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantLe_fault : SourceSem.step quantLeCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantGe : Graph := graph% "quantGe"
def quantGeCtx := ((ready quantGe "toggle").get (by decide +kernel)).1

theorem quantGe_translates : Translates quantGe "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantGe "toggle").get (by decide +kernel)) (by rfl')
theorem quantGe_masked : SourceSem.step quantGeCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantGe_fault : SourceSem.step quantGeCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantGt : Graph := graph% "quantGt"
def quantGtCtx := ((ready quantGt "toggle").get (by decide +kernel)).1

theorem quantGt_translates : Translates quantGt "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantGt "toggle").get (by decide +kernel)) (by rfl')
theorem quantGt_masked : SourceSem.step quantGtCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantGt_fault : SourceSem.step quantGtCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantLt : Graph := graph% "quantLt"
def quantLtCtx := ((ready quantLt "toggle").get (by decide +kernel)).1

theorem quantLt_translates : Translates quantLt "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantLt "toggle").get (by decide +kernel)) (by rfl')
theorem quantLt_masked : SourceSem.step quantLtCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantLt_fault : SourceSem.step quantLtCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantThen : Graph := graph% "quantThen"
def quantThenCtx := ((ready quantThen "toggle").get (by decide +kernel)).1

theorem quantThen_translates : Translates quantThen "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantThen "toggle").get (by decide +kernel)) (by rfl')
theorem quantThen_masked : SourceSem.step quantThenCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantThen_fault : SourceSem.step quantThenCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantElse : Graph := graph% "quantElse"
def quantElseCtx := ((ready quantElse "toggle").get (by decide +kernel)).1

theorem quantElse_translates : Translates quantElse "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantElse "toggle").get (by decide +kernel)) (by rfl')
theorem quantElse_masked : SourceSem.step quantElseCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantElse_fault : SourceSem.step quantElseCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantIf : Graph := graph% "quantIf"
def quantIfCtx := ((ready quantIf "toggle").get (by decide +kernel)).1

theorem quantIf_translates : Translates quantIf "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantIf "toggle").get (by decide +kernel)) (by rfl')
theorem quantIf_masked : SourceSem.step quantIfCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantIf_fault : SourceSem.step quantIfCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantPairItems : Graph := graph% "quantPairItems"
def quantPairItemsCtx := ((ready quantPairItems "toggle").get (by decide +kernel)).1

theorem quantPairItems_translates : Translates quantPairItems "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantPairItems "toggle").get (by decide +kernel)) (by rfl')
theorem quantPairItems_masked : SourceSem.step quantPairItemsCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantPairItems_fault : SourceSem.step quantPairItemsCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantSingleItem : Graph := graph% "quantSingleItem"
def quantSingleItemCtx := ((ready quantSingleItem "toggle").get (by decide +kernel)).1

theorem quantSingleItem_translates : Translates quantSingleItem "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantSingleItem "toggle").get (by decide +kernel)) (by rfl')
theorem quantSingleItem_masked : SourceSem.step quantSingleItemCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantSingleItem_fault : SourceSem.step quantSingleItemCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantPairMember : Graph := graph% "quantPairMember"
def quantPairMemberCtx := ((ready quantPairMember "toggle").get (by decide +kernel)).1

theorem quantPairMember_translates : Translates quantPairMember "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantPairMember "toggle").get (by decide +kernel)) (by rfl')
theorem quantPairMember_masked : SourceSem.step quantPairMemberCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantPairMember_fault : SourceSem.step quantPairMemberCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantSingleMember : Graph := graph% "quantSingleMember"
def quantSingleMemberCtx := ((ready quantSingleMember "toggle").get (by decide +kernel)).1

theorem quantSingleMember_translates : Translates quantSingleMember "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantSingleMember "toggle").get (by decide +kernel)) (by rfl')
theorem quantSingleMember_masked : SourceSem.step quantSingleMemberCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantSingleMember_fault : SourceSem.step quantSingleMemberCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantNested : Graph := graph% "quantNested"
def quantNestedCtx := ((ready quantNested "toggle").get (by decide +kernel)).1

theorem quantNested_translates : Translates quantNested "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantNested "toggle").get (by decide +kernel)) (by rfl')
theorem quantNested_masked : SourceSem.step quantNestedCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantNested_fault : SourceSem.step quantNestedCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantNe : Graph := graph% "quantNe"
def quantNeCtx := ((ready quantNe "toggle").get (by decide +kernel)).1

theorem quantNe_translates : Translates quantNe "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantNe "toggle").get (by decide +kernel)) (by rfl')
theorem quantNe_masked : SourceSem.step quantNeCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantNe_fault : SourceSem.step quantNeCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantEq : Graph := graph% "quantEq"
def quantEqCtx := ((ready quantEq "toggle").get (by decide +kernel)).1

theorem quantEq_translates : Translates quantEq "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantEq "toggle").get (by decide +kernel)) (by rfl')
theorem quantEq_masked : SourceSem.step quantEqCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantEq_fault : SourceSem.step quantEqCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantImplies : Graph := graph% "quantImplies"
def quantImpliesCtx := ((ready quantImplies "toggle").get (by decide +kernel)).1

theorem quantImplies_translates : Translates quantImplies "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantImplies "toggle").get (by decide +kernel)) (by rfl')
theorem quantImplies_masked : SourceSem.step quantImpliesCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantImplies_fault : SourceSem.step quantImpliesCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantAnd : Graph := graph% "quantAnd"
def quantAndCtx := ((ready quantAnd "toggle").get (by decide +kernel)).1

theorem quantAnd_translates : Translates quantAnd "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantAnd "toggle").get (by decide +kernel)) (by rfl')
theorem quantAnd_masked : SourceSem.step quantAndCtx (bit true) =
    .done [bit false,bit false] false := by rfl'
theorem quantAnd_fault : SourceSem.step quantAndCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantOr : Graph := graph% "quantOr"
def quantOrCtx := ((ready quantOr "toggle").get (by decide +kernel)).1

theorem quantOr_translates : Translates quantOr "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantOr "toggle").get (by decide +kernel)) (by rfl')
theorem quantOr_masked : SourceSem.step quantOrCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantOr_fault : SourceSem.step quantOrCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantNot : Graph := graph% "quantNot"
def quantNotCtx := ((ready quantNot "toggle").get (by decide +kernel)).1

theorem quantNot_translates : Translates quantNot "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantNot "toggle").get (by decide +kernel)) (by rfl')
theorem quantNot_masked : SourceSem.step quantNotCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantNot_fault : SourceSem.step quantNotCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantEndpoints : Graph := graph% "quantEndpoints"
def quantEndpointsCtx := ((ready quantEndpoints "toggle").get (by decide +kernel)).1

theorem quantEndpoints_translates : Translates quantEndpoints "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantEndpoints "toggle").get (by decide +kernel)) (by rfl')
theorem quantEndpoints_masked : SourceSem.step quantEndpointsCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantEndpoints_fault : SourceSem.step quantEndpointsCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantComputedInts : Graph := graph% "quantComputedInts"
def quantComputedIntsCtx := ((ready quantComputedInts "toggle").get (by decide +kernel)).1

theorem quantComputedInts_translates : Translates quantComputedInts "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantComputedInts "toggle").get (by decide +kernel)) (by rfl')
theorem quantComputedInts_masked : SourceSem.step quantComputedIntsCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantComputedInts_fault : SourceSem.step quantComputedIntsCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantComputedFlags : Graph := graph% "quantComputedFlags"
def quantComputedFlagsCtx := ((ready quantComputedFlags "toggle").get (by decide +kernel)).1

theorem quantComputedFlags_translates : Translates quantComputedFlags "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantComputedFlags "toggle").get (by decide +kernel)) (by rfl')
theorem quantComputedFlags_masked : SourceSem.step quantComputedFlagsCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantComputedFlags_fault : SourceSem.step quantComputedFlagsCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def computedIntMember : Graph := graph% "computedIntMember"
def computedIntMemberCtx := ((ready computedIntMember "toggle").get (by decide +kernel)).1

theorem computedIntMember_translates : Translates computedIntMember "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce computedIntMember "toggle").get (by decide +kernel)) (by rfl')
theorem computedIntMember_masked : SourceSem.step computedIntMemberCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem computedIntMember_fault : SourceSem.step computedIntMemberCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def computedFlagMember : Graph := graph% "computedFlagMember"
def computedFlagMemberCtx := ((ready computedFlagMember "toggle").get (by decide +kernel)).1

theorem computedFlagMember_translates : Translates computedFlagMember "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce computedFlagMember "toggle").get (by decide +kernel)) (by rfl')
theorem computedFlagMember_masked : SourceSem.step computedFlagMemberCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem computedFlagMember_fault : SourceSem.step computedFlagMemberCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantTyped : Graph := graph% "quantTyped"
def quantTypedCtx := ((ready quantTyped "toggle").get (by decide +kernel)).1

theorem quantTyped_translates : Translates quantTyped "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantTyped "toggle").get (by decide +kernel)) (by rfl')
theorem quantTyped_masked : SourceSem.step quantTypedCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantTyped_fault : SourceSem.step quantTypedCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantRanges : Graph := graph% "quantRanges"
def quantRangesCtx := ((ready quantRanges "toggle").get (by decide +kernel)).1

theorem quantRanges_translates : Translates quantRanges "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantRanges "toggle").get (by decide +kernel)) (by rfl')
theorem quantRanges_masked : SourceSem.step quantRangesCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantRanges_fault : SourceSem.step quantRangesCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantIntegers : Graph := graph% "quantIntegers"
def quantIntegersCtx := ((ready quantIntegers "toggle").get (by decide +kernel)).1

theorem quantIntegers_translates : Translates quantIntegers "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantIntegers "toggle").get (by decide +kernel)) (by rfl')
theorem quantIntegers_masked : SourceSem.step quantIntegersCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantIntegers_fault : SourceSem.step quantIntegersCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def quantSingleton : Graph := graph% "quantSingleton"
def quantSingletonCtx := ((ready quantSingleton "toggle").get (by decide +kernel)).1

theorem quantSingleton_translates : Translates quantSingleton "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce quantSingleton "toggle").get (by decide +kernel)) (by rfl')
theorem quantSingleton_masked : SourceSem.step quantSingletonCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem quantSingleton_fault : SourceSem.step quantSingletonCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def existsFlags : Graph := graph% "existsFlags"
def existsFlagsCtx := ((ready existsFlags "toggle").get (by decide +kernel)).1

theorem existsFlags_translates : Translates existsFlags "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce existsFlags "toggle").get (by decide +kernel)) (by rfl')
theorem existsFlags_masked : SourceSem.step existsFlagsCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem existsFlags_fault : SourceSem.step existsFlagsCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def allFlags : Graph := graph% "allFlags"
def allFlagsCtx := ((ready allFlags "toggle").get (by decide +kernel)).1

theorem allFlags_translates : Translates allFlags "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce allFlags "toggle").get (by decide +kernel)) (by rfl')
theorem allFlags_masked : SourceSem.step allFlagsCtx (bit true) =
    .done [bit false,bit false] false := by rfl'
theorem allFlags_fault : SourceSem.step allFlagsCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def flagMembership : Graph := graph% "flagMembership"
def flagMembershipCtx := ((ready flagMembership "toggle").get (by decide +kernel)).1

theorem flagMembership_translates : Translates flagMembership "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce flagMembership "toggle").get (by decide +kernel)) (by rfl')
theorem flagMembership_masked : SourceSem.step flagMembershipCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem flagMembership_fault : SourceSem.step flagMembershipCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def computedFlags : Graph := graph% "computedFlags"
def computedFlagsCtx := ((ready computedFlags "toggle").get (by decide +kernel)).1

theorem computedFlags_translates : Translates computedFlags "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce computedFlags "toggle").get (by decide +kernel)) (by rfl')
theorem computedFlags_masked : SourceSem.step computedFlagsCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem computedFlags_fault : SourceSem.step computedFlagsCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def computedPair : Graph := graph% "computedPair"
def computedPairCtx := ((ready computedPair "toggle").get (by decide +kernel)).1

theorem computedPair_translates : Translates computedPair "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce computedPair "toggle").get (by decide +kernel)) (by rfl')
theorem computedPair_masked : SourceSem.step computedPairCtx (bit true) =
    .done [bit false,bit false,bit true,bit false] false := by rfl'
theorem computedPair_fault : SourceSem.step computedPairCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def computedRange : Graph := graph% "computedRange"
def computedRangeCtx := ((ready computedRange "toggle").get (by decide +kernel)).1

theorem computedRange_translates : Translates computedRange "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce computedRange "toggle").get (by decide +kernel)) (by rfl')
theorem computedRange_masked : SourceSem.step computedRangeCtx (bit true) =
    .done [bit false,bit false,bit true,bit false] false := by rfl'
theorem computedRange_fault : SourceSem.step computedRangeCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def computedDraw : Graph := graph% "computedDraw"
def computedDrawCtx := ((ready computedDraw "toggle").get (by decide +kernel)).1

theorem computedDraw_translates : Translates computedDraw "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce computedDraw "toggle").get (by decide +kernel)) (by rfl')
theorem computedDraw_masked : SourceSem.step computedDrawCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem computedDraw_fault : SourceSem.step computedDrawCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def rangeArms : Graph := graph% "rangeArms"
def rangeArmsCtx := ((ready rangeArms "toggle").get (by decide +kernel)).1

theorem rangeArms_translates : Translates rangeArms "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce rangeArms "toggle").get (by decide +kernel)) (by rfl')
theorem rangeArms_masked : SourceSem.step rangeArmsCtx (bit true) =
    .done [bit false,bit false,bit true,bit true,bit true,bit false] false := by rfl'
theorem rangeArms_fault : SourceSem.step rangeArmsCtx (bit false) =
    .done [bit true,bit false,bit true,bit false,bit true] true := by rfl'

def boundArms : Graph := graph% "boundArms"
def boundArmsCtx := ((ready boundArms "toggle").get (by decide +kernel)).1

theorem boundArms_translates : Translates boundArms "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce boundArms "toggle").get (by decide +kernel)) (by rfl')
theorem boundArms_masked : SourceSem.step boundArmsCtx (bit true) =
    .done [bit false,bit true,bit false,bit true,bit true,bit false] false := by rfl'
theorem boundArms_fault : SourceSem.step boundArmsCtx (bit false) =
    .done [bit true,bit false,bit false,bit true,bit true] true := by rfl'

def exclusiveDraw : Graph := graph% "exclusiveDraw"
def exclusiveDrawCtx := ((ready exclusiveDraw "toggle").get (by decide +kernel)).1

theorem exclusiveDraw_translates : Translates exclusiveDraw "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce exclusiveDraw "toggle").get (by decide +kernel)) (by rfl')
theorem exclusiveDraw_masked : SourceSem.step exclusiveDrawCtx (bit true) =
    .done [bit false,bit false,bit true,bit false] false := by rfl'
theorem exclusiveDraw_fault : SourceSem.step exclusiveDrawCtx (bit false) =
    .done [bit true,bit true,bit true] true := by rfl'

def exclusiveType : Graph := graph% "exclusiveType"
def exclusiveTypeCtx := ((ready exclusiveType "toggle").get (by decide +kernel)).1

theorem exclusiveType_translates : Translates exclusiveType "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce exclusiveType "toggle").get (by decide +kernel)) (by rfl')
theorem exclusiveType_masked : SourceSem.step exclusiveTypeCtx (bit true) =
    .done [bit false,bit false,bit true,bit false] false := by rfl'
theorem exclusiveType_fault : SourceSem.step exclusiveTypeCtx (bit false) =
    .done [bit true,bit true,bit true] true := by rfl'

def typedDraw : Graph := graph% "typedDraw"
def typedDrawCtx := ((ready typedDraw "toggle").get (by decide +kernel)).1

theorem typedDraw_translates : Translates typedDraw "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce typedDraw "toggle").get (by decide +kernel)) (by rfl')
theorem typedDraw_masked : SourceSem.step typedDrawCtx (bit true) =
    .done [bit false,bit false,bit true,bit false] false := by rfl'
theorem typedDraw_fault : SourceSem.step typedDrawCtx (bit false) =
    .done [bit true,bit true,bit true] true := by rfl'

def flagDraw : Graph := graph% "flagDraw"
def flagDrawCtx := ((ready flagDraw "toggle").get (by decide +kernel)).1

theorem flagDraw_translates : Translates flagDraw "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce flagDraw "toggle").get (by decide +kernel)) (by rfl')
theorem flagDraw_masked : SourceSem.step flagDrawCtx (bit true) =
    .done [bit false,bit true,bit false] false := by rfl'
theorem flagDraw_fault : SourceSem.step flagDrawCtx (bit false) =
    .done [bit true,bit true] true := by rfl'

def inclusiveDraw : Graph := graph% "inclusiveDraw"
def inclusiveDrawCtx := ((ready inclusiveDraw "toggle").get (by decide +kernel)).1

theorem inclusiveDraw_translates : Translates inclusiveDraw "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce inclusiveDraw "toggle").get (by decide +kernel)) (by rfl')
theorem inclusiveDraw_masked : SourceSem.step inclusiveDrawCtx (bit true) =
    .done [bit false,bit false,bit true,bit true,bit false] false := by rfl'
theorem inclusiveDraw_fault : SourceSem.step inclusiveDrawCtx (bit false) =
    .done [bit true,bit true,bit true,bit true] true := by rfl'

def intChoice : Graph := graph% "intChoice"
def intChoiceCtx := ((ready intChoice "toggle").get (by decide +kernel)).1

theorem intChoice_translates : Translates intChoice "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce intChoice "toggle").get (by decide +kernel)) (by rfl')
theorem intChoice_ordered : SourceSem.step intChoiceCtx (bit true) =
    .done [bit false,bit false,bit true,bit false] false := by rfl'
theorem intChoice_fault : SourceSem.step intChoiceCtx (bit false) =
    .done [bit true,bit true,bit true] true := by rfl'

theorem exclusiveMin_refused : accepted (graph% "exclusiveMin") "toggle" = false := by
  decide +kernel

def emptyDraw : Graph := graph% "emptyDraw"
def emptyDrawCtx := ((ready emptyDraw "toggle").get (by decide +kernel)).1

theorem emptyDraw_translates : Translates emptyDraw "toggle" :=
  Rules.translates (by decide +kernel) (loads (by decide +kernel))
    (c := (Machine.produce emptyDraw "toggle").get (by decide +kernel)) (by rfl')
theorem emptyDraw_skipped : SourceSem.step emptyDrawCtx (bit true) =
    .done [bit false,bit false] false := by rfl'

end B1.V1.Actions.Rules.Controls
