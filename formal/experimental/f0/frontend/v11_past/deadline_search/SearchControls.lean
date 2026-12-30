import DeadlineSearch
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Internal evaluator fixtures. The equations concern existing predicates.
The untrusted searches are exercised separately as executable controls. -/

namespace F0.V11.Search.Deadline.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def a : V := .int 0
def b : V := .int 1
def t : V := .int 2

def fromTo (v w : V) : Act :=
  .require (.op .eq [.var 0, .lit v]) (.ret (.lit w))

def model (starts : List V) (next : Act) (f : Fairness) : TemporalContext :=
  let p : Program := ⟨.full, ⟨[], [next], []⟩, 0, [], .int, false, false, none, starts⟩
  ⟨⟨⟨⟨p, []⟩, p, none, []⟩, [], []⟩, f, [], []⟩

def duty (strong : Bool) (act : Act) : Fairness := ⟨⟨[], [act], []⟩, [⟨strong, 0⟩]⟩

def question : JudgedP :=
  ⟨⟨0, 0⟩, ⟨[.lit (.bool true), .lit (.bool false)], [], []⟩, .within 1 (.atom 0) (.atom 1)⟩

-- The raw action B → T is enabled only at B and is never a program step.
def ring : Act := .arms [fromTo a b, fromTo b a]
def weakCase := model [a] ring (duty false (fromTo b t))
def strongCase := model [a] ring (duty true (fromTo b t))
def idle : Loop V := ⟨[], a, []⟩
def moving : Loop V := ⟨[], a, [b]⟩

theorem discriminator :
    strongCase.base.goes a b = true ∧ strongCase.fairly idle = true ∧
    goesOn strongCase.base idle = false ∧ strongCase.fairly moving = false ∧
    weakCase.fairly moving = true ∧ goesOn weakCase.base moving = true :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

-- With both exits available, only closing B → A takes the strong duty.
-- Changing the closing pair to B → T leaves a legal, progressing cycle.
def exits : Act := .arms [ring, fromTo b t, fromTo t a]
def closing := model [a] exits (duty true (fromTo b a))
def diverted : Loop V := ⟨[], t, [a, b]⟩

theorem changed_closing_pair :
    closing.fairly moving = true ∧ (model [a] exits .none).fairly diverted = true ∧
    goesOn closing.base diverted = true ∧ closing.fairly diverted = false :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

def terminal := model [t] ring (duty true (fromTo b t))
def stopped : Loop V := ⟨[], t, []⟩

theorem disabled_terminal :
    legal.steps terminal.base t = [] ∧ terminal.fairly stopped = true ∧
    goesOn terminal.base stopped = true :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩

open Lean in
run_cmd do
  for root in [``discriminator, ``changed_closing_pair, ``disabled_terminal] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

/-- The old search really picks the implicit stutter first. Its map closes
even though the loop at A cannot witness progress. -/
def oldIdle (c : TemporalContext) : Bool :=
  match waysOf c [a, b] with
  | .error _ => false
  | .ok ways =>
    let all := build [a, b]
    closes c all ways && !replay c all ways &&
      match ways.find a with
      | some (.loop l) => l.tail.isEmpty && !goesOn c.base l
      | _ => false

/-- Check the returned evidence independently of the search's success flag. -/
def accepts (c : TemporalContext) (states : List V) (inspect : Map Way → Bool) : Bool :=
  match propose c question states states.length with
  | none => false
  | some ways =>
    closes c (build states) ways && inspect ways &&
      ways.toList.all fun (_, y) => match y with
        | .loop l => c.fairly l && goesOn c.base l
        | .step .. => true

def changes (ways : Map Way) : Bool :=
  ways.toList.any fun (_, y) => match y with
    | .loop l => l.steps.cycle.any fun (v, w) => !w.same v
    | .step .. => false

def ranked (ways : Map Way) : Bool :=
  match ways.find a, ways.find b, ways.find t with
  | some (.step i v), some (.step k w), some (.loop l) =>
    v.same b && w.same t && decide (i > k) && l.head.same t && l.tail.isEmpty
  | _, _, _ => false

def badClosing : Map Way :=
  treeOf [(a, .step 2 b), (b, .step 1 t), (t, .loop diverted)]

def fault : Core := .op .head [.list []]
def faulty : JudgedP :=
  { question with table := ⟨[.lit (.bool true), .ite (.op .eq [.var 0, .lit b]) fault (.lit (.bool false))], [], []⟩ }

def checks : List (String × Bool) :=
  let ab := [a, b]
  let both := model [t, a] ring strongCase.fairness
  let fork := Act.arms [ring, fromTo a t, fromTo t a]
  let mixed := model [a] fork ⟨⟨[], [.ret (.lit b), .ret (.lit t)], []⟩, [⟨true, 0⟩, ⟨false, 1⟩]⟩
  let chain := model [a] (.arms [fromTo a b, fromTo b t]) .none
  let plain := model [a] ring .none
  let badDuty := model [a] ring (duty false (.require (.op .eq [.var 0, .lit b]) (.ret fault)))
  [("ordinary idle first", oldIdle plain),
   ("progress without duties", accepts plain ab changes),
   ("weak idle first", oldIdle weakCase),
   ("weak changing cycle", accepts weakCase ab changes),
   ("strong idle still fair", oldIdle strongCase),
   ("strong pruning cannot create a terminal", (propose strongCase question ab 2).isNone),
   ("A and T survive pruning B", accepts (model [a] fork strongCase.fairness) [a, b, t] changes),
   ("both duties on one tour", accepts mixed [a, b, t] changes),
   ("disabled terminal", accepts terminal [t] fun ways => (ways.find t).any fun y => y.left == 0),
   ("ranked path to terminal", accepts chain [a, b, t] ranked),
   ("two starts, one trap", (propose both question [a, b, t] 3).isNone),
   ("missing start", (propose (model [t, a] ring .none) question ab 3).isNone),
   ("missing successor", (propose weakCase question [a] 2).isNone),
   ("state limit", (propose weakCase question ab 1).isNone),
   ("closing duty taken", accepts closing [a, b, t] changes),
   ("changed closing pair", !replay closing (build [a, b, t]) badClosing),
   ("predicate fault at B", (propose weakCase faulty ab 2).isNone),
   ("weak duty faults at B", (propose badDuty question ab 2).isNone),
   ("faulting next", (propose (model [a] (.ret fault) .none) question [a] 1).isNone)]

open Lean in
run_cmd do
  for (label, ok) in checks do
    unless ok do throwError "failed: {label}"
    logInfo m!"PASS {label}"

end F0.V11.Search.Deadline.Controls
