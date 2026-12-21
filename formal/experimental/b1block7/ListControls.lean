import ListExamples

namespace B1.V1.Receiver.Nested.Lets
open Surface F0029 Strict Routes

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 80

def sites (a : Expr) := (refs [x] 126 (expr (sequence a))).map
  (fun u => (u.space,u.target.name,u.target.declared.lo))

-- A source fault does not entitle the reader to skip a suffix.
def malformed := [letAt 5 "unused" burn,letAt 10 "answer" (ref "missing")]
def names (ss : List Stmt) :=
  (Machine.localBindings (Machine.visit 4) caller true ["x"] ss).map
    (fun (_,_,defs) => defs.map Prod.fst)

theorem order :
    sites localX = [(.lexical,"x",272),(.lexical,"x",10),(.helper,"second",706),
      (.lexical,"saved",20),(.lexical,"x",30),(.lexical,"answer",40),(.field,"x",15)] ∧
    (sites receiverX)[4]? = some (.field,"x",15) ∧
    names (unused burn) = some ["unused","x","saved","x","answer"] ∧
    (measure table 240 false true (expr malformed)).isSome = true ∧
    Lex.resolve 126 env false (expr malformed) = none ∧
    Machine.visit 256 caller true ["x"] none (expr malformed) = none ∧
    SourceSem.eval 10 d.ctx (boundState false) (expr malformed) = .fault :=
  ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl'⟩

def plain := expr (sequence localX)
def fails := expr (unused burn)
def run (n : Nat) (e : Expr) := SourceSem.eval n d.ctx (boundState false) e

-- The charge is sufficient rather than minimal. Below it the evaluator
-- can also lack type information for the first subtraction.
theorem budget :
    (charge plain).height = 5 ∧ 2*(charge plain).expanded = 10 ∧
    Lex.resolve 3 env false plain = none ∧ measure table 3 false true plain = none ∧
    Machine.visit 3 caller true ["x"] none plain = none ∧
    (Machine.visit 4 caller true ["x"] none plain).isSome = true ∧
    run 3 plain = .gap (.construct "set difference" default) ∧
    run 4 plain = .gap .fuel ∧ run 5 plain = .ok (.int 6) ∧
    run 3 fails = .gap .fuel ∧ run 4 fails = .fault ∧
    ¬ Related .int (run 3 plain) .err ∧ ¬ Related .int (run 3 fails) .err :=
  ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',
    by rfl',by rfl',no_gap,no_gap⟩

end B1.V1.Receiver.Nested.Lets
