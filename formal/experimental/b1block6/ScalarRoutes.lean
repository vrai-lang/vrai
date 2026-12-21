import NestedControls
import ScalarResidual

namespace B1.V1.Receiver.Nested.Routes
open Surface F0029 Strict

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option pp.maxSteps 80

-- Development expressions in the exported caller scope, after let x.
def num (v : Int) := Expr.mk (.int v) default
def bit (b : Bool) := Expr.mk (.bool b) default
def localX := Raw.path source.1 default default
def live := field ⟨"live",default⟩ default default
def double (e : Expr) := Flat.wrap (Flat.wrap e default default) default default
def choose (g a b) := Flat.branch g a b default default default default
def both := choose (bit true) localX localX
def literal := choose (bit false) localX (num 19)
def overflow := Expr.mk (.binary .add (num 9223372036854775807) localX) default
def complex :=
  let intTest := Expr.mk (.binary .eq (write 0).2 (num 5)) default
  let boolTest := Expr.mk (.binary .ne live intTest) default
  choose (.mk (.unary .not boolTest) default) (double overflow) (double (write 1).2)
def changed :=
  choose (.mk (.binary .eq live (bit false)) default) (double (write 2).2)
    (.mk (.binary .sub localX (num 2)) default)

def inlineTerm : Machine.Term → Option Bool
  | .piece (.inline _) => some true
  | .select .. => some false
  | _ => none

def route (e : Expr) (want : Option Machine.Shape) : Option Bool :=
  match Pass.first d.l (globals d.h.items) with
  | .ok (last,[]) =>
    (Machine.expression (inner (actionLayout last [])) true [x.name] want e).bind inlineTerm
  | _ => none

def target (b : Bool) := (ambient (state b)).extend x.name (.int 7)

def Seen (e : Expr) (w : Option Machine.Shape) (raw b : Bool) (ans : TypedTLA.EvalRes) : Prop :=
  ∃ last term, Pass.first d.l (globals d.h.items) = .ok (last,[]) ∧
    Emitted (.method d.cs) d.ctx (inner (actionLayout last [])) [x] e .int (charge e) 256 w term ∧
    inlineTerm term = some raw ∧ ∀ xs depth δ,
      term.evalIn depth δ (stage (target b) xs) = ans

private theorem see {e w raw b ans}
    (lex : Lex.resolve 126 env false e = some ⟨.int,refs [x] 126 e⟩)
    (fee : measure table 240 false true e = some (charge e))
    (room : (charge e).height ≤ 256 ∧ 2 * (charge e).expanded ≤ 509)
    (safe : w ≠ some Machine.Shape.nat)
    (path : route e w = some raw)
    (value : ∀ z, Related .int (SourceSem.eval 509 d.ctx (boundState b) e) z → z = ans) :
    Seen e w raw b ans := by
  obtain ⟨xs,last,src,done,all⟩ := automatic
  obtain ⟨_,bound,⟨_,ready⟩,_⟩ := original
  obtain ⟨_,g⟩ := all []
  have h := g.fields.start g.clean.tags g.clean.constants (valid b)
  have introTerm := g.introTerm.uniform h.runtime
  have rel := (extend h (Scope.initial _) initializer.2.2.2.2 (.int 7)
    (introTerm.known 511 (by decide +kernel)) introTerm.hint rfl).1
  have lib := Prefix.full src bound ready done.built (l := inner (actionLayout last []))
    rfl (Free.entries src bound ready d.l) d.cs [x]
  obtain ⟨t,r⟩ := Receiver.compile lib (by rfl) lex fee rel.runtime room.1 safe
  refine ⟨last,t,done.firstPass,r,?_,fun ys depth δ =>
    value _ ((r.uniform rel.runtime).run ys 509 room.2 depth δ)⟩
  unfold route at path
  rw [done.firstPass] at path
  change (Machine.visit 256 _ (Mode.method d.cs).recv (Flat.names (globalsEnv d.h d.cs [x]).vars) _ _).bind inlineTerm = some raw at path
  rw [r.read] at path
  exact path

theorem routes :
    Seen literal none true false (.ok (.int 19)) ∧
    Seen both none false false (.ok (.int 7)) ∧
    Seen both (some .int) true false (.ok (.int 7)) ∧
    Seen complex none false false (.ok (.int 6)) ∧
    Seen complex (some .int) false true .err ∧
    Seen changed (some .int) false false (.ok (.int 0)) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply see (by rfl') (by rfl') (by decide +kernel) (by decide) (by rfl')
    intro z h
    cases h <;> first | rfl | rename_i same; cases same; rfl

def hasStatement := Expr.mk (.block (.mk [localLet source.1 default default default (num 3)]
  localX default)) default
def missing := Expr.mk (.call (Raw.path ⟨"missing",default⟩ default default) []) default

theorem exclusions :
    (Lex.resolve 126 env false hasStatement).isSome = true ∧
    (measure table 240 false true hasStatement).isSome = true ∧
    supported 126 hasStatement = false ∧
    measure table 240 false false complex = none ∧
    measure table 240 false true (choose live both localX) = none ∧
    Lex.resolve 126 env false missing = none ∧
    SourceSem.eval 509 d.ctx (boundState false) missing = .gap (.construct "call" default) ∧
    SourceSem.eval 4 d.ctx (boundState false) (double localX) = .gap .fuel ∧
    SourceSem.eval 5 d.ctx (boundState false) (double localX) = .ok (.int 7) ∧
    ¬ Related .int (SourceSem.eval 4 d.ctx (boundState false) (double localX)) .err ∧
    ¬ Related .int (SourceSem.eval 509 d.ctx (boundState false) missing) .err :=
  ⟨by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',by rfl',no_gap,no_gap⟩

end B1.V1.Receiver.Nested.Routes
