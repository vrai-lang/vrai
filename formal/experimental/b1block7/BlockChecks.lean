import BlockExport
import ScalarCoverage

namespace B1.V1.Receiver.Batch.Meter
open Surface F0029 Strict

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 80

-- Compare the exact use slice with the independent reading. Include the
-- first and second level binders and distinguish the field of the same name.
def uses : List Lex.Use :=
  [⟨.helper,⟨233,236⟩,⟨"cap",⟨771,774⟩,.int⟩⟩,
   ⟨.field,⟨242,247⟩,⟨"level",⟨19,24⟩,.int⟩⟩,
   ⟨.field,⟨288,295⟩,⟨"reserve",⟨37,44⟩,.int⟩⟩,
   ⟨.lexical,⟨342,347⟩,⟨"level",⟨275,280⟩,.int⟩⟩,
   ⟨.lexical,⟨349,353⟩,⟨"copy",⟨335,339⟩,.int⟩⟩,
   ⟨.field,⟨433,438⟩,⟨"level",⟨19,24⟩,.int⟩⟩,
   ⟨.lexical,⟨468,473⟩,⟨"level",⟨381,386⟩,.int⟩⟩,
   ⟨.lexical,⟨508,513⟩,⟨"saved",⟨321,326⟩,.int⟩⟩,
   ⟨.lexical,⟨516,521⟩,⟨"level",⟨381,386⟩,.int⟩⟩]

def actuals : Expr → List Span
  | .mk (.call _ args) _ => args.map (fun a => SourceSem.exprSpan (SourceSem.argValue a))
  | _ => []

theorem identity :
    SourceSem.exprSpan site.init = ⟨233,540⟩ ∧
    actuals site.init = [⟨237,247⟩,⟨249,539⟩] ∧
    site.first.refs d [] = uses ∧ (q.reading.uses.drop 6).take 9 = uses ∧
    (q.reading.uses.drop 18).take 2 = site.last.refs d [site.localVar] ∧
    (predicates d).map (·.1.name.text) = ["below_limit"] ∧
    site.first.cost d = ⟨7,0,7,39⟩ ∧ root d d.ctx.frame.next = ⟨11,3,11,55⟩ ∧
    site.first.cost d ∉ roots d ∧ accepts graph cmd q.reading.layout = false := by
  exact ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by decide +kernel,by rfl'⟩

-- Historical coverage is evaluated only as a negative control.
theorem oldRefusal :
    supported 125 site.init = false ∧
    (predicates d).map (fun a => supported a.2.lexical a.2.e) = [false] :=
  ⟨by rfl',by rfl'⟩

def state (i : Int) : State d.cs := fun j =>
  if j.val = 0 then (.int i,.int i) else (.int 3,.int 3)

theorem valid (i) : Matches (state i) :=
  Fin.cases (.int i) (Fin.cases (.int 3) (fun j => Fin.elim0 j))

def run (n : Nat) (i : Int) := SourceSem.eval n d.ctx (initial d.ctx (state i)) site.init

-- Observe order and both producer paths in the actual result of visit.
def routes : Machine.Term → Bool
  | .bind "#actual.level" _ (.bind "#actual.limit" (.ascribe .int
      (.bind "level" _ (.bind "saved" (.piece (.inline _))
        (.bind "level" _ (.bind "unused" (.select ..) _))))) _) => true
  | _ => false

def read (n : Nat) := match Pass.first d.l (globals d.h.items) with
  | .ok (l,[]) => Machine.visit n (actionLayout l []) true [] none site.init
  | _ => none

-- The unused initializer is strict. Its first branch is taken at 0.
-- Both observations are projections of the same inferred term.
theorem outcomes :
    run 509 8 = .ok (.int 5) ∧ run 509 0 = .fault ∧
    ∃ t, read 256 = some t ∧ routes t = true ∧ ∀ xs depth δ,
      t.evalIn depth δ (stage (ambient (state 8)) xs) = .ok (.int 5) ∧
      t.evalIn depth δ (stage (ambient (state 0)) xs) = .err := by
  have mask : run 509 8 = .ok (.int 5) := by rfl'
  have fault : run 509 0 = .fault := by rfl'
  obtain ⟨_,last,done,all⟩ := call
  obtain ⟨t,hit,_,both⟩ := all []
  have emitted : read 256 = some t := by unfold read; rw [done]; exact hit
  have path : (read 256).map routes = some true := by rfl'
  rw [emitted] at path
  refine ⟨mask,fault,t,emitted,Option.some.inj path,?_⟩
  intro xs depth δ
  have yes := both _ (valid 8) xs depth δ
  have no := both _ (valid 0) xs depth δ
  unfold run at mask fault
  rw [mask] at yes
  rw [fault] at no
  constructor
  · generalize t.evalIn depth δ (stage (ambient (state 8)) xs) = v at yes ⊢
    cases yes with | ok same => cases same; rfl
  · generalize t.evalIn depth δ (stage (ambient (state 0)) xs) = v at no ⊢
    cases no; rfl

theorem budget :
    read 4 = none ∧ (read 5).isSome = true ∧
    run 5 0 = .gap .fuel ∧ ¬ Related .int (run 5 0) .err ∧
    run 14 0 = .fault ∧ run 14 8 = .ok (.int 5) :=
  ⟨by rfl',by rfl',by rfl',no_gap,by rfl',by rfl'⟩

end B1.V1.Receiver.Batch.Meter
